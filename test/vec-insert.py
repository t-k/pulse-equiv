#!/usr/bin/env python3
"""Tests for insertelement and shufflevector splat / constant-lane lowering (SMT & checked paths)."""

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
PAIR_CHECKER = os.path.join(ROOT, "build", "pair-checker")
PICT_TSV = os.path.join(ROOT, "verification", "pict", "vec_insert_splat.tsv")
CLANG = os.environ.get("PEQUIV_CC", "/usr/bin/clang")
DL = 'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n\n'
HAS_CHECKER = os.path.isfile(PAIR_CHECKER) and os.access(PAIR_CHECKER, os.X_OK)

SHAPES = {
    "v16i8": (16, 8),
    "v8i16": (8, 16),
    "v4i32": (4, 32),
    "v2i64": (2, 64),
    "v3i8": (3, 8),
    "v1i8": (1, 8),
}


def run(cmd, **kwargs):
    env = os.environ.copy()
    env["PEQUIV"] = PEQUIV
    return subprocess.run(cmd, capture_output=True, text=True, env=env, **kwargs)


def write_ll(path, body):
    with open(path, "w", encoding="utf-8") as f:
        f.write(DL + body)


def lane_index(lanes, pos):
    if pos == "first":
        return 0
    if pos == "last":
        return lanes - 1
    return lanes // 2


def mask_text(lanes, idx, syntax):
    if syntax == "zeroinit":
        assert idx == 0
        return "zeroinitializer"
    if syntax == "splat_lit":
        return f"splat (i32 {idx})"
    if syntax == "vec_lit":
        elems = ", ".join(f"i32 {idx}" for _ in range(lanes))
        return f"<{elems}>"
    if syntax == "rhs_vec":
        elems = ", ".join(f"i32 {lanes + idx}" for _ in range(lanes))
        return f"<{elems}>"
    raise ValueError(syntax)


def build_pict_pair(row):
    kind = row["KIND"]
    shape = row["SHAPE"]
    lanes, bits = SHAPES[shape]
    total_bits = lanes * bits
    vty = f"<{lanes} x i{bits}>"
    ity = f"i{bits}"
    wty = f"i{total_bits}"
    idx = lane_index(lanes, row["LANE"])
    mutated = row["REL"] == "mutated"

    if kind in ("splat_poison", "splat_undef", "splat_reg"):
        mask_str = mask_text(lanes, idx, row["MASK_SYNTAX"])
        rhs = row["MASK_SYNTAX"] == "rhs_vec"
        if kind == "splat_poison":
            setup_a = f"  %ins = insertelement {vty} poison, {ity} %x, i64 {idx}\n"
            v1, v2 = ("poison", "%ins") if rhs else ("%ins", "poison")
        elif kind == "splat_undef":
            setup_a = f"  %ins = insertelement {vty} undef, {ity} %x, i32 {idx}\n"
            v1, v2 = ("undef", "%ins") if rhs else ("%ins", "undef")
        else:
            # splat_reg: splat lane `idx` of a non-poison vector built by loading/inserting.
            setup_a = f"  %ins = insertelement {vty} zeroinitializer, {ity} %x, i64 {idx}\n"
            # Force %ins to be used by a real vector op so we test splat_reg via a plain vector reg.
            setup_a += f"  %vreg = xor {vty} %ins, zeroinitializer\n"
            v1, v2 = ("poison", "%vreg") if rhs else ("%vreg", "poison")
        ll_a = (
            f"define {wty} @f(ptr %_p, {ity} %x) {{\n"
            f"{setup_a}"
            f"  %sp = shufflevector {vty} {v1}, {vty} {v2}, <{lanes} x i32> {mask_str}\n"
            f"  %r = bitcast {vty} %sp to {wty}\n"
            f"  ret {wty} %r\n"
            f"}}\n"
        )
        # Reference: build replicated scalar by explicit shifts/ors (mutated flips bit 0).
        if lanes == 1:
            ref_lines = [f"  %r0 = bitcast {ity} %x to {wty}"]
            cur = "%r0"
        else:
            ref_lines = [f"  %z = zext {ity} %x to {wty}"]
            cur = "%z"
            for lane_i in range(1, lanes):
                ref_lines.append(f"  %s{lane_i} = shl {wty} %z, {lane_i * bits}")
                ref_lines.append(f"  %o{lane_i} = or {wty} {cur}, %s{lane_i}")
                cur = f"%o{lane_i}"
        if mutated:
            ref_lines.append(f"  %rm = xor {wty} {cur}, 1")
            cur = "%rm"
        ll_b = (
            f"define {wty} @f(ptr %_p, {ity} %x) {{\n"
            + "\n".join(ref_lines)
            + f"\n  ret {wty} {cur}\n}}\n"
        )
        return ll_a, ll_b

    if kind == "insert_single_lane":
        ll_a = (
            f"define {ity} @f(ptr %_p, {ity} %x) {{\n"
            f"  %v = insertelement <1 x {ity}> poison, {ity} %x, i64 0\n"
            f"  %r = bitcast <1 x {ity}> %v to {ity}\n"
            f"  ret {ity} %r\n"
            f"}}\n"
        )
        mut_line = f"  %r = xor {ity} %x, 1\n" if mutated else f"  %r = bitcast {ity} %x to {ity}\n"
        ll_b = f"define {ity} @f(ptr %_p, {ity} %x) {{\n{mut_line}  ret {ity} %r\n}}\n"
        return ll_a, ll_b

    # insert_const_base or insert_reg_base
    if kind == "insert_const_base":
        base_a = "zeroinitializer"
        base_b_init = f"  %bv = bitcast {wty} 0 to {wty}\n"
        pre_a = ""
    else:
        base_a = "%v0"
        pre_a = f"  %v0 = load {vty}, ptr %_p, align 1\n"
        base_b_init = f"  %v0b = load {vty}, ptr %_p, align 1\n  %bv = bitcast {vty} %v0b to {wty}\n"

    params = f"ptr %_p, {ity} %x"
    ll_a = (
        f"define {wty} @f({params}) {{\n"
        f"{pre_a}"
        f"  %v1 = insertelement {vty} {base_a}, {ity} %x, i32 {idx}\n"
        f"  %r = bitcast {vty} %v1 to {wty}\n"
        f"  ret {wty} %r\n"
        f"}}\n"
    )
    lane_mask = (1 << bits) - 1
    full_mask = (1 << total_bits) - 1
    clear_mask = full_mask & ~(lane_mask << (idx * bits))
    shift = idx * bits
    ref_lines = [
        base_b_init.rstrip("\n"),
        f"  %cl = and {wty} %bv, {clear_mask}",
        f"  %zx = zext {ity} %x to {wty}",
        f"  %sh = shl {wty} %zx, {shift}",
        f"  %mg = or {wty} %cl, %sh",
    ]
    cur = "%mg"
    if mutated:
        ref_lines.append(f"  %rm = xor {wty} {cur}, {1 << shift}")
        cur = "%rm"
    ll_b = (
        f"define {wty} @f({params}) {{\n"
        + "\n".join(ref_lines)
        + f"\n  ret {wty} {cur}\n}}\n"
    )
    return ll_a, ll_b


def check_pair(a_ll, b_ll, mode, expect_eq, bytes_n=1, fuel=8):
    if mode == "smt" or not HAS_CHECKER:
        r = run([CHECK_SMT, "--a", a_ll, "f", "--b", b_ll, "f", "--bytes", str(bytes_n)])
        if expect_eq:
            assert r.returncode == 0 and "verdict: OracleEqual" in r.stdout, f"SMT eq fail: {r.stdout} {r.stderr}"
        else:
            assert r.returncode == 1 and "verdict: NotEqual" in r.stdout, f"SMT ne fail: {r.stdout} {r.stderr}"
    else:
        r = run([CHECK_PAIR, a_ll, "f", b_ll, "f", str(bytes_n), str(fuel)])
        if expect_eq:
            assert r.returncode == 0 and "Equal (checked)" in r.stdout, f"checked eq fail: {r.stdout} {r.stderr}"
        else:
            assert r.returncode == 1 and "NotEqual (replayed)" in r.stdout, f"checked ne fail: {r.stdout} {r.stderr}"


def test_pict_matrix(td):
    with open(PICT_TSV, encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    assert len(rows) >= 30, f"unexpected PICT row count: {len(rows)}"
    for i, row in enumerate(rows):
        ll_a, ll_b = build_pict_pair(row)
        a_ll = os.path.join(td, f"p{i}_a.ll")
        b_ll = os.path.join(td, f"p{i}_b.ll")
        write_ll(a_ll, ll_a)
        write_ll(b_ll, ll_b)
        lanes, bits = SHAPES[row["SHAPE"]]
        bytes_n = max(1, (lanes * bits) // 8)
        check_pair(a_ll, b_ll, row["MODE"], expect_eq=(row["REL"] == "equal"), bytes_n=bytes_n)
    print(f"PASS pict_matrix ({len(rows)} rows, checked={'on' if HAS_CHECKER else 'smt-fallback'})")


def test_cross_width_and_poison(td):
    # Cross-width splat: <4 x i8> -> <16 x i8>
    a_ll = os.path.join(td, "cw_a.ll")
    b_ll = os.path.join(td, "cw_b.ll")
    write_ll(a_ll, """
define i128 @f(ptr %_p, i8 %x) {
  %t = insertelement <4 x i8> poison, i8 %x, i64 2
  %s = shufflevector <4 x i8> %t, <4 x i8> poison, <16 x i32> splat (i32 2)
  %r = bitcast <16 x i8> %s to i128
  ret i128 %r
}
""")
    write_ll(b_ll, """
define i128 @f(ptr %_p, i8 %x) {
  %t = insertelement <16 x i8> poison, i8 %x, i64 0
  %s = shufflevector <16 x i8> %t, <16 x i8> poison, <16 x i32> zeroinitializer
  %r = bitcast <16 x i8> %s to i128
  ret i128 %r
}
""")
    check_pair(a_ll, b_ll, "smt", expect_eq=True)
    if HAS_CHECKER:
        check_pair(a_ll, b_ll, "checked", expect_eq=True)

    # Poison propagation: poisoned element -> UndefinedA; poison base only -> OracleEqual (not UB).
    p_a = os.path.join(td, "poi_a.ll")
    p_b = os.path.join(td, "poi_b.ll")
    write_ll(p_a, """
define i32 @f(ptr %_p, i8 %x) {
  %ov = add nuw i8 %x, 1
  %t = insertelement <4 x i8> poison, i8 %ov, i64 0
  %s = shufflevector <4 x i8> %t, <4 x i8> poison, <4 x i32> zeroinitializer
  %r = bitcast <4 x i8> %s to i32
  ret i32 %r
}
""")
    write_ll(p_b, """
define i32 @f(ptr %_p, i8 %x) {
  %ov = add i8 %x, 1
  %t = insertelement <4 x i8> poison, i8 %ov, i64 0
  %s = shufflevector <4 x i8> %t, <4 x i8> poison, <4 x i32> zeroinitializer
  %r = bitcast <4 x i8> %s to i32
  ret i32 %r
}
""")
    r = run([CHECK_SMT, "--a", p_a, "f", "--b", p_b, "f", "--bytes", "1"])
    assert r.returncode == 1 and "verdict: UndefinedA" in r.stdout, f"poison prop fail: {r.stdout} {r.stderr}"
    print("PASS cross_width_and_poison")


def test_real_neon_vdupq_runtime_scalar(td):
    if platform.machine() not in ("arm64", "aarch64"):
        print("SKIP real_neon_vdupq_runtime_scalar (non-arm64 host)")
        return
    ref_ll = os.path.join(td, "neon_ref.ll")
    opt_ll = os.path.join(td, "neon_opt.ll")
    mut_ll = os.path.join(td, "neon_mut.ll")
    ref_c = """
#include <stdint.h>
uint32_t find_delim(const uint8_t *p, uint8_t delim, uint8_t extra) {
  for (uint32_t i = 0; i < 16; i++) {
    uint8_t c = p[i];
    if (c == 10 || c == delim || c == extra) return i;
  }
  return 16;
}
"""
    opt_c = """
#include <arm_neon.h>
#include <stdint.h>
uint32_t find_delim(const uint8_t *p, uint8_t delim, uint8_t extra) {
  uint8x16_t v = vld1q_u8(p);
  uint8x16_t m = vceqq_u8(v, vdupq_n_u8(10));
  m = vorrq_u8(m, vceqq_u8(v, vdupq_n_u8(delim)));
  m = vorrq_u8(m, vceqq_u8(v, vdupq_n_u8(extra)));
  uint16x8_t m16 = vreinterpretq_u16_u8(m);
  uint8x8_t nib = vshrn_n_u16(m16, 4);
  uint64_t bits = vget_lane_u64(vreinterpret_u64_u8(nib), 0);
  return bits ? (uint32_t)(__builtin_ctzll(bits) >> 2) : 16u;
}
"""
    mut_c = opt_c.replace("vdupq_n_u8(extra)", "vdupq_n_u8(delim)")
    for src, out in ((ref_c, ref_ll), (opt_c, opt_ll), (mut_c, mut_ll)):
        r = run([CLANG, "-O2", "-fno-strict-aliasing", "-S", "-emit-llvm", "-x", "c", "-", "-o", out], input=src)
        assert r.returncode == 0, f"clang failed: {r.stderr}"
    assert "insertelement <16 x i8> poison" in open(opt_ll).read()
    assert "shufflevector <16 x i8>" in open(opt_ll).read()
    r = run([CHECK_SMT, "--a", ref_ll, "find_delim", "--b", opt_ll, "find_delim", "--bytes", "16"])
    assert r.returncode == 0 and "verdict: OracleEqual" in r.stdout, f"neon smt fail: {r.stdout} {r.stderr}"
    if HAS_CHECKER:
        r2 = run([CHECK_PAIR, ref_ll, "find_delim", opt_ll, "find_delim", "16", "20"])
        assert r2.returncode == 0 and "Equal (checked)" in r2.stdout, f"neon checked fail: {r2.stdout} {r2.stderr}"
        r3 = run([CHECK_PAIR, ref_ll, "find_delim", mut_ll, "find_delim", "16", "20"])
        assert r3.returncode == 1 and "NotEqual (replayed)" in r3.stdout, f"neon mut fail: {r3.stdout} {r3.stderr}"
    print("PASS real_neon_vdupq_runtime_scalar")


def test_rejections(td):
    cases = [
        ("poison_insert_direct_use", """
define i32 @f(ptr %_p, i8 %x) {
  %t = insertelement <4 x i8> poison, i8 %x, i64 0
  %r = bitcast <4 x i8> %t to i32
  ret i32 %r
}
"""),
        ("var_index", """
define i32 @f(ptr %_p, i8 %x, i32 %idx) {
  %t = insertelement <4 x i8> zeroinitializer, i8 %x, i32 %idx
  %r = bitcast <4 x i8> %t to i32
  ret i32 %r
}
"""),
        ("oob_index", """
define i32 @f(ptr %_p, i8 %x) {
  %t = insertelement <4 x i8> zeroinitializer, i8 %x, i64 4
  %r = bitcast <4 x i8> %t to i32
  ret i32 %r
}
"""),
        ("poison_insert_non_uniform_mask", """
define i32 @f(ptr %_p, i8 %x) {
  %t = insertelement <4 x i8> poison, i8 %x, i64 0
  %s = shufflevector <4 x i8> %t, <4 x i8> poison, <4 x i32> <i32 0, i32 1, i32 0, i32 1>
  %r = bitcast <4 x i8> %s to i32
  ret i32 %r
}
"""),
        ("non_uniform_too_wide", """
define i8 @f(ptr %p) {
  %t = load <32 x i8>, ptr %p, align 1
  %s = shufflevector <32 x i8> %t, <32 x i8> poison, <32 x i32> <i32 1, i32 0, i32 3, i32 2, i32 5, i32 4, i32 7, i32 6, i32 9, i32 8, i32 11, i32 10, i32 13, i32 12, i32 15, i32 14, i32 17, i32 16, i32 19, i32 18, i32 21, i32 20, i32 23, i32 22, i32 25, i32 24, i32 27, i32 26, i32 29, i32 28, i32 31, i32 30>
  %r = call i8 @llvm.vector.reduce.xor.v32i8(<32 x i8> %s)
  ret i8 %r
}
"""),
        ("oob_mask", """
define i32 @f(ptr %_p, i8 %x) {
  %t = insertelement <4 x i8> zeroinitializer, i8 %x, i64 0
  %s = shufflevector <4 x i8> %t, <4 x i8> poison, <4 x i32> splat (i32 8)
  %r = bitcast <4 x i8> %s to i32
  ret i32 %r
}
"""),
        ("poison_mask", """
define i32 @f(ptr %_p, i8 %x) {
  %t = insertelement <4 x i8> zeroinitializer, i8 %x, i64 0
  %s = shufflevector <4 x i8> %t, <4 x i8> poison, <4 x i32> poison
  %r = bitcast <4 x i8> %s to i32
  ret i32 %r
}
"""),
        ("select_from_poison", """
define i32 @f(ptr %_p, i8 %x) {
  %t = insertelement <4 x i8> zeroinitializer, i8 %x, i64 0
  %s = shufflevector <4 x i8> poison, <4 x i8> %t, <4 x i32> zeroinitializer
  %r = bitcast <4 x i8> %s to i32
  ret i32 %r
}
"""),
        ("mismatch_lane_poison_insert", """
define i32 @f(ptr %_p, i8 %x) {
  %t = insertelement <4 x i8> poison, i8 %x, i64 1
  %s = shufflevector <4 x i8> %t, <4 x i8> poison, <4 x i32> zeroinitializer
  %r = bitcast <4 x i8> %s to i32
  ret i32 %r
}
"""),
        ("too_wide_256", """
define i8 @f(ptr %_p, i8 %x) {
  %t = insertelement <32 x i8> poison, i8 %x, i64 0
  %s = shufflevector <32 x i8> %t, <32 x i8> poison, <32 x i32> zeroinitializer
  %r = call i8 @llvm.vector.reduce.or.v32i8(<32 x i8> %s)
  ret i8 %r
}
"""),
    ]
    for name, body in cases:
        ll = os.path.join(td, f"rej_{name}.ll")
        write_ll(ll, body)
        r = run([PEQUIV, "emit", "--a", ll, "f", "--b", ll, "f", "--bytes", "1"])
        assert r.returncode == 2, f"expected Unsupported (rc=2) for {name}, got rc={r.returncode}: {r.stdout} {r.stderr}"
    print(f"PASS rejections ({len(cases)} cases)")


def main():
    with tempfile.TemporaryDirectory() as td:
        test_pict_matrix(td)
        test_cross_width_and_poison(td)
        test_real_neon_vdupq_runtime_scalar(td)
        test_rejections(td)
    print("ALL vec-insert tests passed")


if __name__ == "__main__":
    main()
