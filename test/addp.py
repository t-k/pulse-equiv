#!/usr/bin/env python3
"""Tests for ARM64 NEON @llvm.aarch64.neon.addp.* pairwise addition lowering."""

import csv
import os
import platform
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PEQUIV = os.environ.get("PEQUIV", os.path.join(ROOT, "build", "pequiv"))
CHECK_SMT = os.path.join(ROOT, "scripts", "pequiv-check")
CHECK_PAIR = os.path.join(ROOT, "tools", "check-pair.sh")
PICT_TSV = os.path.join(ROOT, "verification", "pict", "addp.tsv")
PAIR_CHECKER = os.path.join(ROOT, "build", "pair-checker")
HAS_CHECKER = os.path.isfile(PAIR_CHECKER)
REQUIRE_CHECKER = os.environ.get("PEQUIV_REQUIRE_CHECKER") == "1"
CLANG = "/usr/bin/clang"
DL = 'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n\n'

VEC_SPECS = {
    "v8i8": (8, 8),
    "v16i8": (16, 8),
    "v4i16": (4, 16),
    "v8i16": (8, 16),
    "v2i32": (2, 32),
    "v4i32": (4, 32),
    "v2i64": (2, 64),
}


def run(cmd):
    env = dict(os.environ, PEQUIV=PEQUIV)
    return subprocess.run(cmd, capture_output=True, text=True, env=env)


def const_vec_literal(lanes, bits):
    elems = [f"i{bits} {(i * 17 + 3) & ((1 << bits) - 1)}" for i in range(lanes)]
    return "<" + ", ".join(elems) + ">"


def build_pict_pair(vec_name, arg_kind, noundef):
    lanes, bits = VEC_SPECS[vec_name]
    vec_bits = lanes * bits
    vec_bytes = vec_bits // 8
    vty = f"<{lanes} x i{bits}>"
    ity = f"i{bits}"
    wty = f"i{vec_bits}"
    total_bytes = vec_bytes * 2 if arg_kind == "both_param" else vec_bytes
    half = lanes // 2

    nd_a = "noundef " if noundef in ("a", "both") else ""
    nd_b = "noundef " if noundef in ("b", "both") else ""

    ret_ty = wty

    # LHS using @llvm.aarch64.neon.addp.<vec_name>
    lhs_lines = [
        f"declare {vty} @llvm.aarch64.neon.addp.{vec_name}({vty}, {vty})",
        f"define {ret_ty} @lhs(ptr %p) {{",
        f"  %a0 = load {vty}, ptr %p, align 1",
    ]
    if arg_kind == "poison_lane":
        # Make `a` conditionally poison (when lane 0 == all-ones -> shl by `bits` yields poison),
        # then discard %r via `select` when %is_p is true.
        # With `noundef` on `a`, calling addp with poison `a` is immediate UB even though %r is discarded.
        # Without `noundef` on `a`, poison propagates into %r and is discarded by `select` -> Equal.
        lhs_lines += [
            f"  %l0 = load {ity}, ptr %p, align 1",
            f"  %is_p = icmp eq {ity} %l0, {(1 << bits) - 1}",
            f"  %sh_amt = select i1 %is_p, {ity} {bits}, {ity} 0",
            f"  %p0 = shl {ity} %l0, %sh_amt",
            f"  %a = insertelement {vty} %a0, {ity} %p0, i32 0",
        ]
        a_ref = "%a"
    else:
        a_ref = "%a0"

    if arg_kind == "both_param":
        lhs_lines += [
            f"  %pb = getelementptr inbounds i8, ptr %p, i64 {vec_bytes}",
            f"  %b = load {vty}, ptr %pb, align 1",
        ]
        b_ref = "%b"
    elif arg_kind in ("same_vec", "poison_lane"):
        b_ref = "%a0"
    else:  # const_vec
        b_ref = const_vec_literal(lanes, bits)

    lhs_lines.append(
        f"  %r = call {vty} @llvm.aarch64.neon.addp.{vec_name}({vty} {nd_a}{a_ref}, {vty} {nd_b}{b_ref})"
    )

    if arg_kind == "poison_lane":
        lhs_lines += [
            f"  %rv = bitcast {vty} %r to {wty}",
            f"  %out = select i1 %is_p, {wty} 0, {wty} %rv",
            f"  ret {wty} %out",
            "}",
        ]
    else:
        # Return full bitcasted vector so every bit of every lane is checked exactly.
        lhs_lines += [
            f"  %out = bitcast {vty} %r to {wty}",
            f"  ret {wty} %out",
            "}",
        ]

    # Independent scalar reference RHS (no addp, no shufflevector)
    rhs_lines = [f"define {ret_ty} @rhs(ptr %p) {{"]
    elem_bytes = bits // 8

    def load_lane(prefix, base_byte_off, lane_idx):
        off = base_byte_off + lane_idx * elem_bytes
        reg = f"%{prefix}_{lane_idx}"
        if off == 0:
            rhs_lines.append(f"  {reg} = load {ity}, ptr %p, align 1")
        else:
            rhs_lines.append(f"  %{prefix}_p_{lane_idx} = getelementptr inbounds i8, ptr %p, i64 {off}")
            rhs_lines.append(f"  {reg} = load {ity}, ptr %{prefix}_p_{lane_idx}, align 1")
        return reg

    acc = None
    for i in range(lanes):
        if i < half:
            x = load_lane("ra", 0, 2 * i)
            y = load_lane("ra", 0, 2 * i + 1)
        else:
            j = i - half
            if arg_kind == "both_param":
                x = load_lane("rb", vec_bytes, 2 * j)
                y = load_lane("rb", vec_bytes, 2 * j + 1)
            elif arg_kind in ("same_vec", "poison_lane"):
                x = load_lane("rb", 0, 2 * j)
                y = load_lane("rb", 0, 2 * j + 1)
            else:  # const_vec
                c0 = ((2 * j) * 17 + 3) & ((1 << bits) - 1)
                c1 = ((2 * j + 1) * 17 + 3) & ((1 << bits) - 1)
                x, y = str(c0), str(c1)
        rhs_lines.append(f"  %sum{i} = add {ity} {x}, {y}")
        rhs_lines.append(f"  %z{i} = zext {ity} %sum{i} to {wty}")
        if i == 0:
            acc = f"%z{i}"
        else:
            rhs_lines.append(f"  %sh{i} = shl {wty} %z{i}, {i * bits}")
            rhs_lines.append(f"  %or{i} = or {wty} {acc}, %sh{i}")
            acc = f"%or{i}"
    if arg_kind == "poison_lane":
        rhs_lines += [
            f"  %is_p = icmp eq {ity} %ra_0, {(1 << bits) - 1}",
            f"  %out = select i1 %is_p, {wty} 0, {wty} {acc}",
            f"  ret {wty} %out",
            "}",
        ]
    else:
        rhs_lines += [f"  ret {wty} {acc}", "}"]

    expect_ub = arg_kind == "poison_lane" and noundef in ("a", "both")
    return DL + "\n".join(lhs_lines) + "\n\n" + "\n".join(rhs_lines) + "\n", total_bytes, expect_ub


def test_pict_rows(td):
    with open(PICT_TSV, encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    checked_count = 0
    for idx, row in enumerate(rows, 1):
        vec_name = row["VEC_TY"]
        arg_kind = row["ARG_KIND"]
        noundef = row["NOUNDEF"]
        path = row["PATH"]

        ir_text, nbytes, expect_ub = build_pict_pair(vec_name, arg_kind, noundef)
        ll = os.path.join(td, f"pict_{idx}.ll")
        with open(ll, "w", encoding="utf-8") as f:
            f.write(ir_text)

        if path == "smt":
            r = run([CHECK_SMT, "--a", ll, "lhs", "--b", ll, "rhs", "--bytes", str(nbytes)])
            if expect_ub:
                assert r.returncode == 1 and "verdict: UndefinedA" in r.stdout, (
                    f"pict[{idx}] {row} expected UndefinedA: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}"
                )
            else:
                assert r.returncode == 0 and "verdict: OracleEqual" in r.stdout, (
                    f"pict[{idx}] {row} expected OracleEqual: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}"
                )
        else:
            if not HAS_CHECKER:
                if REQUIRE_CHECKER:
                    raise AssertionError("PEQUIV_REQUIRE_CHECKER=1 but build/pair-checker is missing")
                continue
            r = run([CHECK_PAIR, ll, "lhs", ll, "rhs", str(nbytes), "8"])
            if expect_ub:
                assert r.returncode == 1 and "NotEqual (replayed)" in r.stdout, (
                    f"pict[{idx}] {row} expected NotEqual (replayed): rc={r.returncode} out={r.stdout!r} err={r.stderr!r}"
                )
            else:
                assert r.returncode == 0 and "Equal (checked)" in r.stdout, (
                    f"pict[{idx}] {row} expected Equal (checked): rc={r.returncode} out={r.stdout!r} err={r.stderr!r}"
                )
            checked_count += 1
    print(f"PASS pict_rows ({len(rows)} rows, {checked_count} checked)")


def test_real_clang_simdjson_to_bitmask(td):
    if platform.machine().lower() not in ("arm64", "aarch64"):
        print("SKIP real_clang_simdjson_to_bitmask (non-arm64 host)")
        return
    target = "arm64-apple-macos14" if os.uname().sysname == "Darwin" else "aarch64-unknown-linux-gnu"

    neon_c = os.path.join(td, "simdjson_bitmask_neon.c")
    ref_c = os.path.join(td, "simdjson_bitmask_ref.c")

    with open(neon_c, "w", encoding="utf-8") as f:
        f.write("""
#include <stdint.h>
#include <arm_neon.h>

/* simdjson arm64/simd.h simd8<bool>::to_bitmask() (16 bytes -> uint16_t) */
uint16_t to_bitmask16(const uint8_t *p) {
  static const uint8_t bit_mask_arr[16] = {
    0x01, 0x02, 0x4, 0x8, 0x10, 0x20, 0x40, 0x80,
    0x01, 0x02, 0x4, 0x8, 0x10, 0x20, 0x40, 0x80
  };
  uint8x16_t v = vld1q_u8(p);
  uint8x16_t mask = vcgtq_u8(v, vdupq_n_u8(0x7f));
  uint8x16_t bit_mask = vld1q_u8(bit_mask_arr);
  uint8x16_t minput = vandq_u8(mask, bit_mask);
  uint8x16_t tmp = vpaddq_u8(minput, minput);
  tmp = vpaddq_u8(tmp, tmp);
  tmp = vpaddq_u8(tmp, tmp);
  return vgetq_lane_u16(vreinterpretq_u16_u8(tmp), 0);
}

/* simdjson arm64/simd.h simd8x64<bool>::to_bitmask() (64 bytes -> uint64_t) */
uint64_t to_bitmask64(const uint8_t *p) {
  static const uint8_t bit_mask_arr[16] = {
    0x01, 0x02, 0x4, 0x8, 0x10, 0x20, 0x40, 0x80,
    0x01, 0x02, 0x4, 0x8, 0x10, 0x20, 0x40, 0x80
  };
  uint8x16_t bit_mask = vld1q_u8(bit_mask_arr);
  uint8x16_t m0 = vandq_u8(vcgtq_u8(vld1q_u8(p + 0), vdupq_n_u8(0x7f)), bit_mask);
  uint8x16_t m1 = vandq_u8(vcgtq_u8(vld1q_u8(p + 16), vdupq_n_u8(0x7f)), bit_mask);
  uint8x16_t m2 = vandq_u8(vcgtq_u8(vld1q_u8(p + 32), vdupq_n_u8(0x7f)), bit_mask);
  uint8x16_t m3 = vandq_u8(vcgtq_u8(vld1q_u8(p + 48), vdupq_n_u8(0x7f)), bit_mask);
  uint8x16_t sum0 = vpaddq_u8(m0, m1);
  uint8x16_t sum1 = vpaddq_u8(m2, m3);
  sum0 = vpaddq_u8(sum0, sum1);
  sum0 = vpaddq_u8(sum0, sum0);
  return vgetq_lane_u64(vreinterpretq_u64_u8(sum0), 0);
}
""")

    with open(ref_c, "w", encoding="utf-8") as f:
        f.write("""
#include <stdint.h>

uint16_t to_bitmask16(const uint8_t *p) {
  uint16_t out = 0;
  for (int i = 0; i < 16; i++) {
    if (p[i] > 0x7fu) {
      out |= (uint16_t)(1u << i);
    }
  }
  return out;
}

uint64_t to_bitmask64(const uint8_t *p) {
  uint64_t out = 0;
#pragma clang loop unroll(full)
  for (int i = 0; i < 64; i++) {
    if (p[i] > 0x7fu) {
      out |= (uint64_t)1u << i;
    }
  }
  return out;
}
""")

    neon_ll = os.path.join(td, "bitmask_neon.ll")
    ref_ll = os.path.join(td, "bitmask_ref.ll")
    r1 = run([CLANG, f"--target={target}", "-O2", "-fno-strict-aliasing", "-fno-vectorize", "-fno-slp-vectorize",
              "-S", "-emit-llvm", neon_c, "-o", neon_ll])
    assert r1.returncode == 0, f"clang neon failed: {r1.stderr}"
    r2 = run([CLANG, f"--target={target}", "-O2", "-fno-strict-aliasing", "-fno-vectorize", "-fno-slp-vectorize",
              "-S", "-emit-llvm", ref_c, "-o", ref_ll])
    assert r2.returncode == 0, f"clang ref failed: {r2.stderr}"

    ir_txt = open(neon_ll, encoding="utf-8").read()
    assert "@llvm.aarch64.neon.addp.v16i8" in ir_txt, "expected @llvm.aarch64.neon.addp.v16i8 in NEON IR"

    for fn, nbytes in [("to_bitmask16", 16), ("to_bitmask64", 64)]:
        r_smt = run([CHECK_SMT, "--a", neon_ll, fn, "--b", ref_ll, fn, "--bytes", str(nbytes)])
        assert r_smt.returncode == 0 and "verdict: OracleEqual" in r_smt.stdout, (
            f"simdjson {fn} smt fail: rc={r_smt.returncode} out={r_smt.stdout!r} err={r_smt.stderr!r}"
        )
        if HAS_CHECKER:
            r_chk = run([CHECK_PAIR, neon_ll, fn, ref_ll, fn, str(nbytes), "16"])
            assert r_chk.returncode == 0 and "Equal (checked)" in r_chk.stdout, (
                f"simdjson {fn} checked fail: rc={r_chk.returncode} out={r_chk.stdout!r} err={r_chk.stderr!r}"
            )
    print("PASS real_clang_simdjson_to_bitmask (16B + 64B)")


def test_noundef_return_and_arg1(td):
    """Verify return-value `noundef` and arg1-only `noundef` on addp (SMT + checked)."""
    # 1. call noundef with unused result on conditionally-poison input must be UB (not equal to const 7)
    ll_ret = os.path.join(td, "ret_noundef.ll")
    with open(ll_ret, "w", encoding="utf-8") as f:
        f.write(DL + """
declare <16 x i8> @llvm.aarch64.neon.addp.v16i8(<16 x i8>, <16 x i8>)
define i8 @lhs_ret_nd(ptr %p) {
  %a0 = load <16 x i8>, ptr %p, align 1
  %l0 = load i8, ptr %p, align 1
  %is_p = icmp eq i8 %l0, 255
  %sh = select i1 %is_p, i8 8, i8 0
  %p0 = shl i8 %l0, %sh
  %a = insertelement <16 x i8> %a0, i8 %p0, i32 0
  %_unused = call noundef <16 x i8> @llvm.aarch64.neon.addp.v16i8(<16 x i8> %a, <16 x i8> %a0)
  ret i8 7
}
define i8 @lhs_no_nd(ptr %p) {
  %a0 = load <16 x i8>, ptr %p, align 1
  %l0 = load i8, ptr %p, align 1
  %is_p = icmp eq i8 %l0, 255
  %sh = select i1 %is_p, i8 8, i8 0
  %p0 = shl i8 %l0, %sh
  %a = insertelement <16 x i8> %a0, i8 %p0, i32 0
  %_unused = call <16 x i8> @llvm.aarch64.neon.addp.v16i8(<16 x i8> %a, <16 x i8> %a0)
  ret i8 7
}
define i8 @rhs_const(ptr %p) {
  ret i8 7
}
define i8 @lhs_arg1_nd(ptr %p) {
  %a0 = load <16 x i8>, ptr %p, align 1
  %l0 = load i8, ptr %p, align 1
  %is_p = icmp eq i8 %l0, 255
  %sh = select i1 %is_p, i8 8, i8 0
  %p0 = shl i8 %l0, %sh
  %b = insertelement <16 x i8> %a0, i8 %p0, i32 0
  %_unused = call <16 x i8> @llvm.aarch64.neon.addp.v16i8(<16 x i8> %a0, <16 x i8> noundef %b)
  ret i8 7
}
""")
    r_smt_ub = run([CHECK_SMT, "--a", ll_ret, "lhs_ret_nd", "--b", ll_ret, "rhs_const", "--bytes", "16"])
    assert r_smt_ub.returncode == 1 and "verdict: UndefinedA" in r_smt_ub.stdout, r_smt_ub.stdout
    r_smt_eq = run([CHECK_SMT, "--a", ll_ret, "lhs_no_nd", "--b", ll_ret, "rhs_const", "--bytes", "16"])
    assert r_smt_eq.returncode == 0 and "verdict: OracleEqual" in r_smt_eq.stdout, r_smt_eq.stdout
    r_smt_b = run([CHECK_SMT, "--a", ll_ret, "lhs_arg1_nd", "--b", ll_ret, "rhs_const", "--bytes", "16"])
    assert r_smt_b.returncode == 1 and "verdict: UndefinedA" in r_smt_b.stdout, r_smt_b.stdout
    if HAS_CHECKER:
        r_chk_ub = run([CHECK_PAIR, ll_ret, "lhs_ret_nd", ll_ret, "rhs_const", "16", "8"])
        assert r_chk_ub.returncode == 1 and "NotEqual (replayed)" in r_chk_ub.stdout, r_chk_ub.stdout
        r_chk_eq = run([CHECK_PAIR, ll_ret, "lhs_no_nd", ll_ret, "rhs_const", "16", "8"])
        assert r_chk_eq.returncode == 0 and "Equal (checked)" in r_chk_eq.stdout, r_chk_eq.stdout
        r_chk_b = run([CHECK_PAIR, ll_ret, "lhs_arg1_nd", ll_ret, "rhs_const", "16", "8"])
        assert r_chk_b.returncode == 1 and "NotEqual (replayed)" in r_chk_b.stdout, r_chk_b.stdout
    print("PASS noundef_return_and_arg1")


def test_extractelement_positive(td):
    """Verify extractelement on first/mid/last lanes, 1-lane <1 x i128>, and 128-bit boundaries."""
    ll_ext = os.path.join(td, "extract_pos.ll")
    with open(ll_ext, "w", encoding="utf-8") as f:
        f.write(DL + """
define i16 @ext_v8i16_first(ptr %p) {
  %v = load <8 x i16>, ptr %p, align 1
  %r = extractelement <8 x i16> %v, i32 0
  ret i16 %r
}
define i16 @ref_v8i16_first(ptr %p) {
  %r = load i16, ptr %p, align 1
  ret i16 %r
}
define i16 @ext_v8i16_mid(ptr %p) {
  %v = load <8 x i16>, ptr %p, align 1
  %r = extractelement <8 x i16> %v, i32 3
  ret i16 %r
}
define i16 @ref_v8i16_mid(ptr %p) {
  %q = getelementptr inbounds i8, ptr %p, i64 6
  %r = load i16, ptr %q, align 1
  ret i16 %r
}
define i16 @ext_v8i16_last(ptr %p) {
  %v = load <8 x i16>, ptr %p, align 1
  %r = extractelement <8 x i16> %v, i32 7
  ret i16 %r
}
define i16 @ref_v8i16_last(ptr %p) {
  %q = getelementptr inbounds i8, ptr %p, i64 14
  %r = load i16, ptr %q, align 1
  ret i16 %r
}
define i64 @ext_v2i64_hi(ptr %p) {
  %v = load <2 x i64>, ptr %p, align 1
  %r = extractelement <2 x i64> %v, i64 1
  ret i64 %r
}
define i64 @ref_v2i64_hi(ptr %p) {
  %q = getelementptr inbounds i8, ptr %p, i64 8
  %r = load i64, ptr %q, align 1
  ret i64 %r
}
define i128 @ext_v1i128(ptr %p) {
  %v = load <1 x i128>, ptr %p, align 1
  %r = extractelement <1 x i128> %v, i32 0
  ret i128 %r
}
define i128 @ref_v1i128(ptr %p) {
  %r = load i128, ptr %p, align 1
  ret i128 %r
}
""")
    for lhs, rhs in [
        ("ext_v8i16_first", "ref_v8i16_first"),
        ("ext_v8i16_mid", "ref_v8i16_mid"),
        ("ext_v8i16_last", "ref_v8i16_last"),
        ("ext_v2i64_hi", "ref_v2i64_hi"),
        ("ext_v1i128", "ref_v1i128"),
    ]:
        r_smt = run([CHECK_SMT, "--a", ll_ext, lhs, "--b", ll_ext, rhs, "--bytes", "16"])
        assert r_smt.returncode == 0 and "verdict: OracleEqual" in r_smt.stdout, f"{lhs} smt: {r_smt.stdout}"
        if HAS_CHECKER:
            r_chk = run([CHECK_PAIR, ll_ext, lhs, ll_ext, rhs, "16", "8"])
            assert r_chk.returncode == 0 and "Equal (checked)" in r_chk.stdout, f"{lhs} chk: {r_chk.stdout}"
    print("PASS extractelement_positive (5 cases)")


def test_negative_types(td):
    cases = [
        ("bad_ret_ty", "must return <16 x i8>", """
declare <8 x i8> @llvm.aarch64.neon.addp.v16i8(<16 x i8>, <16 x i8>)
define i8 @f(ptr %p) {
  %a = load <16 x i8>, ptr %p, align 1
  %r = call <8 x i8> @llvm.aarch64.neon.addp.v16i8(<16 x i8> %a, <16 x i8> %a)
  ret i8 0
}
"""),
        ("bad_arg0_ty", "argument 0 of '@llvm.aarch64.neon.addp.v16i8' must have type <16 x i8>", """
declare <16 x i8> @llvm.aarch64.neon.addp.v16i8(<8 x i8>, <16 x i8>)
define i8 @f(ptr %p) {
  %a = load <8 x i8>, ptr %p, align 1
  %b = load <16 x i8>, ptr %p, align 1
  %r = call <16 x i8> @llvm.aarch64.neon.addp.v16i8(<8 x i8> %a, <16 x i8> %b)
  ret i8 0
}
"""),
        ("bad_arg1_ty", "argument 1 of '@llvm.aarch64.neon.addp.v16i8' must have type <16 x i8>", """
declare <16 x i8> @llvm.aarch64.neon.addp.v16i8(<16 x i8>, <8 x i8>)
define i8 @f(ptr %p) {
  %a = load <16 x i8>, ptr %p, align 1
  %b = load <8 x i8>, ptr %p, align 1
  %r = call <16 x i8> @llvm.aarch64.neon.addp.v16i8(<16 x i8> %a, <8 x i8> %b)
  ret i8 0
}
"""),
        ("unsupported_v4i8", "call to '@llvm.aarch64.neon.addp.v4i8' is not supported", """
declare <4 x i8> @llvm.aarch64.neon.addp.v4i8(<4 x i8>, <4 x i8>)
define i8 @f(ptr %p) {
  %a = load <4 x i8>, ptr %p, align 1
  %r = call <4 x i8> @llvm.aarch64.neon.addp.v4i8(<4 x i8> %a, <4 x i8> %a)
  ret i8 0
}
"""),
        ("unsupported_v32i8", "call to '@llvm.aarch64.neon.addp.v32i8' is not supported", """
declare <32 x i8> @llvm.aarch64.neon.addp.v32i8(<32 x i8>, <32 x i8>)
define i8 @f(ptr %p) {
  %a = load <32 x i8>, ptr %p, align 1
  %r = call <32 x i8> @llvm.aarch64.neon.addp.v32i8(<32 x i8> %a, <32 x i8> %a)
  ret i8 0
}
"""),
        ("extract_nonconst_idx", "extractelement with a non-constant index is not supported", """
define i16 @f(ptr %p, i32 %idx) {
  %v = load <8 x i16>, ptr %p, align 1
  %r = extractelement <8 x i16> %v, i32 %idx
  ret i16 %r
}
"""),
        ("extract_oob_idx", "extractelement index 8 is out of range for <8 x i16>", """
define i16 @f(ptr %p) {
  %v = load <8 x i16>, ptr %p, align 1
  %r = extractelement <8 x i16> %v, i32 8
  ret i16 %r
}
"""),
        ("extract_neg_idx", "is out of range for <8 x i16>", """
define i16 @f(ptr %p) {
  %v = load <8 x i16>, ptr %p, align 1
  %r = extractelement <8 x i16> %v, i32 -1
  ret i16 %r
}
"""),
        ("extract_over128", "extractelement on <32 x i8> exceeds 128 bits", """
define i8 @f(ptr %p) {
  %v = load <32 x i8>, ptr %p, align 1
  %r = extractelement <32 x i8> %v, i32 0
  ret i8 %r
}
"""),
        ("extract_129bit", "extractelement on <3 x i43> exceeds 128 bits", """
define i43 @f(ptr %p) {
  %r = extractelement <3 x i43> zeroinitializer, i32 0
  ret i43 %r
}
"""),
    ]
    for name, expected_err, body in cases:
        ll = os.path.join(td, f"neg_{name}.ll")
        with open(ll, "w", encoding="utf-8") as f:
            f.write(DL + body)
        r = run([PEQUIV, "tokens", "--fn", ll, "f"])
        assert r.returncode == 2, f"neg {name} expected rc=2, got {r.returncode}: {r.stderr!r}"
        assert expected_err in r.stderr, f"neg {name} expected {expected_err!r} in stderr, got {r.stderr!r}"
    print(f"PASS negative_types ({len(cases)} cases)")


def main():
    with tempfile.TemporaryDirectory(prefix="pequiv-addp-") as td:
        test_pict_rows(td)
        test_noundef_return_and_arg1(td)
        test_extractelement_positive(td)
        test_real_clang_simdjson_to_bitmask(td)
        test_negative_types(td)
    print("ALL addp tests passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
