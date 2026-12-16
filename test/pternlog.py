#!/usr/bin/env python3
"""Tests for @llvm.x86.avx512.pternlog.{d,q}.{128,256,512} lowering."""

import csv
import os
import subprocess
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PEQUIV = os.environ.get("PEQUIV", os.path.join(ROOT, "build", "pequiv"))
CHECK_SMT = os.path.join(ROOT, "scripts", "pequiv-check")
CHECK_PAIR = os.path.join(ROOT, "tools", "check-pair.sh")
PAIR_CHECKER = os.path.join(ROOT, "build", "pair-checker")
CLANG = os.environ.get("PEQUIV_CC", "/usr/bin/clang")
PICT_TSV = os.path.join(ROOT, "verification", "pict", "pternlog.tsv")
DL = 'target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"\n\n'
HAS_CHECKER = os.path.isfile(PAIR_CHECKER) and os.access(PAIR_CHECKER, os.X_OK)
REQUIRE_CHECKER = os.environ.get("PEQUIV_REQUIRE_CHECKER") == "1"

IMM_MAP = {
    "const0": 0x00,
    "const1": 0xFF,
    "proj_a": 0xF0,
    "xor3": 0x96,
    "mux_ca": 0xCA,
    "nor_bc": 0x11,
    "maj": 0xE8,
}


def run(cmd, **kwargs):
    env = os.environ.copy()
    env["PEQUIV"] = PEQUIV
    return subprocess.run(cmd, capture_output=True, text=True, env=env, **kwargs)


def write_ll(path, body):
    with open(path, "w", encoding="utf-8") as f:
        f.write(DL + body)


def vec_shape(elem, width):
    bits = 32 if elem == "d" else 64
    lanes = int(width) // bits
    return lanes, bits, f"<{lanes} x i{bits}>", int(width) // 8


def ref_expr_ir(vty, bits, imm_cls):
    """Build clean algebraic reference IR for each PICT imm class over %a, %b, %c."""
    if imm_cls == "const0":
        return f"  %res = xor {vty} %a, %a"
    if imm_cls == "const1":
        return f"  %res = or {vty} %a, splat (i{bits} -1)"
    if imm_cls == "proj_a":
        return f"  %res = or {vty} %a, zeroinitializer"
    if imm_cls == "xor3":
        return (
            f"  %ab = xor {vty} %a, %b\n"
            f"  %res = xor {vty} %ab, %c"
        )
    if imm_cls == "mux_ca":
        return (
            f"  %na = xor {vty} %a, splat (i{bits} -1)\n"
            f"  %t1 = and {vty} %a, %b\n"
            f"  %t2 = and {vty} %na, %c\n"
            f"  %res = or {vty} %t1, %t2"
        )
    if imm_cls == "nor_bc":
        return (
            f"  %bc = or {vty} %b, %c\n"
            f"  %res = xor {vty} %bc, splat (i{bits} -1)"
        )
    if imm_cls == "maj":
        return (
            f"  %ab = and {vty} %a, %b\n"
            f"  %ac = and {vty} %a, %c\n"
            f"  %bc = and {vty} %b, %c\n"
            f"  %t1 = or {vty} %ab, %ac\n"
            f"  %res = or {vty} %t1, %bc"
        )
    raise ValueError(f"unknown imm_cls: {imm_cls}")


def make_pternlog_ir(elem, width, imm_str, noundef_mode, mutated=False):
    lanes, bits, vty, nbytes = vec_shape(elem, width)
    callee = f"@llvm.x86.avx512.pternlog.{elem}.{width}"
    nd = "noundef " if noundef_mode in ("all", "unused_poison") else ""
    if noundef_mode == "unused_poison":
        # Make an unused operand conditionally poison via `add nuw` when first byte is 0xFF.
        # For const0/const1/proj_a, %c is unused; for nor_bc, %a is unused.
        if imm_str == str(IMM_MAP["nor_bc"]):
            poison_setup = (
                f"  %p_a = add nuw {vty} %a, splat (i{bits} 1)\n"
                f"  %p_b = or {vty} %b, zeroinitializer\n"
                f"  %p_c = or {vty} %c, zeroinitializer\n"
            )
        else:
            poison_setup = (
                f"  %p_a = or {vty} %a, zeroinitializer\n"
                f"  %p_b = or {vty} %b, zeroinitializer\n"
                f"  %p_c = add nuw {vty} %c, splat (i{bits} 1)\n"
            )
        args = f"{vty} {nd}%p_a, {vty} {nd}%p_b, {vty} {nd}%p_c, i32 {imm_str}"
    else:
        poison_setup = ""
        args = f"{vty} {nd}%a, {vty} {nd}%b, {vty} {nd}%c, i32 {imm_str}"
    imm_param = ", i32 %imm" if imm_str == "%imm" else ""
    body = f"""
define i{bits} @f(ptr %p{imm_param}) {{
  %a = load {vty}, ptr %p, align 1
  %p1 = getelementptr inbounds nuw i8, ptr %p, i64 {nbytes}
  %b = load {vty}, ptr %p1, align 1
  %p2 = getelementptr inbounds nuw i8, ptr %p, i64 {nbytes * 2}
  %c = load {vty}, ptr %p2, align 1
{poison_setup}  %r = call {vty} {callee}({args})
  %red = call i{bits} @llvm.vector.reduce.xor.v{lanes}i{bits}({vty} %r)
  ret i{bits} %red
}}
"""
    if mutated:
        body = body.replace(f"i32 {imm_str}", f"i32 {int(imm_str) ^ 1}")
    return body, nbytes * 3


def make_ref_ir(elem, width, imm_cls):
    lanes, bits, vty, nbytes = vec_shape(elem, width)
    expr = ref_expr_ir(vty, bits, imm_cls)
    return f"""
define i{bits} @f(ptr %p) {{
  %a = load {vty}, ptr %p, align 1
  %p1 = getelementptr inbounds nuw i8, ptr %p, i64 {nbytes}
  %b = load {vty}, ptr %p1, align 1
  %p2 = getelementptr inbounds nuw i8, ptr %p, i64 {nbytes * 2}
  %c = load {vty}, ptr %p2, align 1
{expr}
  %red = call i{bits} @llvm.vector.reduce.xor.v{lanes}i{bits}({vty} %res)
  ret i{bits} %red
}}
""", nbytes * 3


def test_pict_rows(td):
    with open(PICT_TSV, encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    assert len(rows) == 27, f"expected 27 PICT rows, got {len(rows)}"
    checked_count = 0
    for idx, row in enumerate(rows):
        elem = row["ELEM"]
        width = row["WIDTH"]
        imm_cls = row["IMM_CLASS"]
        noundef = row["NOUNDEF"]
        path = row["PATH"]
        a_ll = os.path.join(td, f"p_{idx}_a.ll")
        b_ll = os.path.join(td, f"p_{idx}_b.ll")
        m_ll = os.path.join(td, f"p_{idx}_m.ll")

        if imm_cls in ("oob", "nonconst"):
            imm_str = "256" if imm_cls == "oob" else "%imm"
            body_a, nbytes = make_pternlog_ir(elem, width, imm_str, noundef)
            write_ll(a_ll, body_a)
            r = run([PEQUIV, "emit", "--a", a_ll, "f", "--b", a_ll, "f", "--bytes", str(nbytes)])
            assert r.returncode == 2 and "unsupported:" in r.stderr, (
                f"row {idx} ({row}) should refuse: rc={r.returncode} stderr={r.stderr}"
            )
            continue

        imm = IMM_MAP[imm_cls]
        body_a, nbytes = make_pternlog_ir(elem, width, str(imm), noundef)
        body_b, _ = make_ref_ir(elem, width, imm_cls)
        write_ll(a_ll, body_a)
        write_ll(b_ll, body_b)

        if noundef == "unused_poison":
            # Unused poison + noundef must trigger UB (not Equal, and not Unsupported/Unknown).
            if path == "smt" or not HAS_CHECKER:
                r = run([CHECK_SMT, "--a", a_ll, "f", "--b", b_ll, "f", "--bytes", str(nbytes)])
                assert r.returncode == 1 and "verdict: Undefined" in r.stdout, (
                    f"row {idx} ({row}) unused poison should be Undefined (rc=1): rc={r.returncode} {r.stdout} {r.stderr}"
                )
            else:
                checked_count += 1
                r = run([CHECK_PAIR, a_ll, "f", b_ll, "f", str(nbytes), "8"])
                assert r.returncode == 1 and "NotEqual (replayed)" in r.stdout, (
                    f"row {idx} ({row}) unused poison should be NotEqual (replayed) (rc=1): rc={r.returncode} {r.stdout} {r.stderr}"
                )
            continue

        body_m, _ = make_pternlog_ir(elem, width, str(imm), noundef, mutated=True)
        write_ll(m_ll, body_m)

        if path == "smt" or not HAS_CHECKER:
            r = run([CHECK_SMT, "--a", a_ll, "f", "--b", b_ll, "f", "--bytes", str(nbytes)])
            assert r.returncode == 0 and "verdict: OracleEqual" in r.stdout, (
                f"row {idx} ({row}) smt eq fail: rc={r.returncode} {r.stdout} {r.stderr}"
            )
            r_ne = run([CHECK_SMT, "--a", a_ll, "f", "--b", m_ll, "f", "--bytes", str(nbytes)])
            assert r_ne.returncode == 1 and "verdict: NotEqual" in r_ne.stdout, (
                f"row {idx} ({row}) smt ne fail: rc={r_ne.returncode} {r_ne.stdout} {r_ne.stderr}"
            )
        else:
            checked_count += 1
            r = run([CHECK_PAIR, a_ll, "f", b_ll, "f", str(nbytes), "8"])
            assert r.returncode == 0 and "Equal (checked)" in r.stdout, (
                f"row {idx} ({row}) checked eq fail: rc={r.returncode} {r.stdout} {r.stderr}"
            )
            r_ne = run([CHECK_PAIR, a_ll, "f", m_ll, "f", str(nbytes), "8"])
            assert r_ne.returncode == 1 and "NotEqual (replayed)" in r_ne.stdout, (
                f"row {idx} ({row}) checked ne fail: rc={r_ne.returncode} {r_ne.stdout} {r_ne.stderr}"
            )
    if REQUIRE_CHECKER:
        assert checked_count > 0, "PEQUIV_REQUIRE_CHECKER=1 but no checked rows ran"
    print(f"PASS pict_rows ({len(rows)} rows, {checked_count} checked)")


def test_all_256_imm8(td):
    """Exhaustively verify all 256 truth tables (0..255) on pternlog.d.128 against naive minterms."""
    for batch in range(8):
        lo_imm = batch * 32
        hi_imm = lo_imm + 32
        header = [
            "define i128 @all256(ptr %p, i32 %sel) {",
            "  %a = load <4 x i32>, ptr %p, align 1",
            "  %p1 = getelementptr inbounds nuw i8, ptr %p, i64 16",
            "  %b = load <4 x i32>, ptr %p1, align 1",
            "  %p2 = getelementptr inbounds nuw i8, ptr %p, i64 32",
            "  %c = load <4 x i32>, ptr %p2, align 1",
        ]
        al = list(header)
        bl = list(header)
        bl.append("  %na = xor <4 x i32> %a, splat (i32 -1)")
        bl.append("  %nb = xor <4 x i32> %b, splat (i32 -1)")
        bl.append("  %nc = xor <4 x i32> %c, splat (i32 -1)")
        for idx in range(8):
            va = "%a" if (idx & 4) else "%na"
            vb = "%b" if (idx & 2) else "%nb"
            vc = "%c" if (idx & 1) else "%nc"
            bl.append(f"  %ab{idx} = and <4 x i32> {va}, {vb}")
            bl.append(f"  %mt{idx} = and <4 x i32> %ab{idx}, {vc}")

        sw_a = ["  switch i32 %sel, label %def ["]
        for imm in range(lo_imm, hi_imm):
            sw_a.append(f"    i32 {imm}, label %b{imm}")
        sw_a.append("  ]")
        al.extend(sw_a)
        bl.extend(sw_a)

        for imm in range(lo_imm, hi_imm):
            al.append(f"b{imm}:")
            al.append(
                f"  %t{imm} = call <4 x i32> @llvm.x86.avx512.pternlog.d.128("
                f"<4 x i32> %a, <4 x i32> %b, <4 x i32> %c, i32 {imm})"
            )
            al.append(f"  %r{imm} = bitcast <4 x i32> %t{imm} to i128")
            al.append(f"  ret i128 %r{imm}")

            bl.append(f"b{imm}:")
            terms = [f"%mt{k}" for k in range(8) if (imm >> k) & 1]
            if not terms:
                bl.append("  ret i128 0")
            else:
                rreg = terms[0]
                for ti, nxt in enumerate(terms[1:], 1):
                    d = f"%o{imm}_{ti}"
                    bl.append(f"  {d} = or <4 x i32> {rreg}, {nxt}")
                    rreg = d
                bl.append(f"  %r{imm} = bitcast <4 x i32> {rreg} to i128")
                bl.append(f"  ret i128 %r{imm}")

        al.extend(["def:", "  ret i128 0", "}"])
        bl.extend(["def:", "  ret i128 0", "}"])

        a_ll = os.path.join(td, f"all256_{batch}_a.ll")
        b_ll = os.path.join(td, f"all256_{batch}_b.ll")
        write_ll(a_ll, "\n".join(al) + "\n")
        write_ll(b_ll, "\n".join(bl) + "\n")
        r = run([CHECK_SMT, "--a", a_ll, "all256", "--b", b_ll, "all256", "--bytes", "48"])
        assert r.returncode == 0 and "verdict: OracleEqual" in r.stdout, (
            f"batch {batch} (imm {lo_imm}..{hi_imm - 1}) failed: {r.stdout} {r.stderr}"
        )
    print("PASS all_256_imm8")


def test_real_clang_avx512(td):
    """Compile real AVX-512 C code with _mm*_ternarylogic_epi{32,64} and verify against scalar."""
    avx_c = os.path.join(td, "avx512.c")
    ref_c = os.path.join(td, "scalar.c")
    with open(avx_c, "w", encoding="utf-8") as f:
        f.write("""
#include <immintrin.h>
#include <stdint.h>
#include <string.h>
static inline __m128i ld128(const uint8_t *p) { __m128i v; memcpy(&v, p, 16); return v; }
static inline __m256i ld256(const uint8_t *p) { __m256i v; memcpy(&v, p, 32); return v; }
static inline __m512i ld512(const uint8_t *p) { __m512i v; memcpy(&v, p, 64); return v; }

uint32_t mux_d128(const uint8_t *p) {
  __m128i r = _mm_ternarylogic_epi32(ld128(p), ld128(p + 16), ld128(p + 32), 0xCA);
  uint32_t tmp[4]; memcpy(tmp, &r, 16);
  return tmp[0] ^ tmp[1] ^ tmp[2] ^ tmp[3];
}
uint64_t maj_q256(const uint8_t *p) {
  __m256i r = _mm256_ternarylogic_epi64(ld256(p), ld256(p + 32), ld256(p + 64), 0xE8);
  uint64_t tmp[4]; memcpy(tmp, &r, 32);
  return tmp[0] ^ tmp[1] ^ tmp[2] ^ tmp[3];
}
uint32_t xor3_d512(const uint8_t *p) {
  __m512i r = _mm512_ternarylogic_epi32(ld512(p), ld512(p + 64), ld512(p + 128), 0x96);
  uint32_t tmp[16]; memcpy(tmp, &r, 64);
  uint32_t acc = 0;
  for (int i = 0; i < 16; i++) acc ^= tmp[i];
  return acc;
}
""")
    with open(ref_c, "w", encoding="utf-8") as f:
        f.write("""
#include <stdint.h>
#include <string.h>
static inline uint32_t rd32(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }
static inline uint64_t rd64(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }

uint32_t mux_d128(const uint8_t *p) {
  uint32_t acc = 0;
  for (int i = 0; i < 4; i++) {
    uint32_t a = rd32(p + i * 4), b = rd32(p + 16 + i * 4), c = rd32(p + 32 + i * 4);
    acc ^= (a & b) | (~a & c);
  }
  return acc;
}
uint64_t maj_q256(const uint8_t *p) {
  uint64_t acc = 0;
  for (int i = 0; i < 4; i++) {
    uint64_t a = rd64(p + i * 8), b = rd64(p + 32 + i * 8), c = rd64(p + 64 + i * 8);
    acc ^= (a & b) | (a & c) | (b & c);
  }
  return acc;
}
uint32_t xor3_d512(const uint8_t *p) {
  uint32_t acc = 0;
  for (int i = 0; i < 16; i++) {
    uint32_t a = rd32(p + i * 4), b = rd32(p + 64 + i * 4), c = rd32(p + 128 + i * 4);
    acc ^= a ^ b ^ c;
  }
  return acc;
}
""")
    avx_ll = os.path.join(td, "avx512.ll")
    ref_ll = os.path.join(td, "scalar.ll")
    target = "x86_64-apple-macos14" if os.uname().sysname == "Darwin" else "x86_64-unknown-linux-gnu"
    r1 = run([CLANG, f"--target={target}", "-mavx512f", "-mavx512vl", "-O2",
              "-fno-strict-aliasing", "-S", "-emit-llvm", avx_c, "-o", avx_ll])
    assert r1.returncode == 0, f"clang avx512 failed: {r1.stderr}"
    r2 = run([CLANG, f"--target={target}", "-O2", "-fno-strict-aliasing",
              "-S", "-emit-llvm", ref_c, "-o", ref_ll])
    assert r2.returncode == 0, f"clang scalar failed: {r2.stderr}"
    ir_txt = open(avx_ll, encoding="utf-8").read()
    assert "@llvm.x86.avx512.pternlog.d.128" in ir_txt, "expected pternlog.d.128 in clang IR"
    assert "@llvm.x86.avx512.pternlog.q.256" in ir_txt, "expected pternlog.q.256 in clang IR"
    assert "@llvm.x86.avx512.pternlog.d.512" in ir_txt, "expected pternlog.d.512 in clang IR"

    for fn, nbytes in [("mux_d128", 48), ("maj_q256", 96), ("xor3_d512", 192)]:
        r = run([CHECK_SMT, "--a", avx_ll, fn, "--b", ref_ll, fn, "--bytes", str(nbytes)])
        assert r.returncode == 0 and "verdict: OracleEqual" in r.stdout, (
            f"clang {fn} smt fail: {r.stdout} {r.stderr}"
        )
        if HAS_CHECKER:
            rc = run([CHECK_PAIR, avx_ll, fn, ref_ll, fn, str(nbytes), "8"])
            assert rc.returncode == 0 and "Equal (checked)" in rc.stdout, (
                f"clang {fn} checked fail: {rc.stdout} {rc.stderr}"
            )
    print("PASS real_clang_avx512")


def test_negative_types(td):
    cases = [
        ("bad_ret", """
define i32 @f(ptr %p) {
  %a = load <4 x i32>, ptr %p, align 1
  %r = call <2 x i64> @llvm.x86.avx512.pternlog.d.128(<4 x i32> %a, <4 x i32> %a, <4 x i32> %a, i32 202)
  %x = call i64 @llvm.vector.reduce.xor.v2i64(<2 x i64> %r)
  %t = trunc i64 %x to i32
  ret i32 %t
}
"""),
        ("bad_arg", """
define i32 @f(ptr %p) {
  %a = load <4 x i32>, ptr %p, align 1
  %b = load <2 x i64>, ptr %p, align 1
  %r = call <4 x i32> @llvm.x86.avx512.pternlog.d.128(<4 x i32> %a, <2 x i64> %b, <4 x i32> %a, i32 202)
  %x = call i32 @llvm.vector.reduce.xor.v4i32(<4 x i32> %r)
  ret i32 %x
}
"""),
        ("neg_imm", """
define i32 @f(ptr %p) {
  %a = load <4 x i32>, ptr %p, align 1
  %r = call <4 x i32> @llvm.x86.avx512.pternlog.d.128(<4 x i32> %a, <4 x i32> %a, <4 x i32> %a, i32 -1)
  %x = call i32 @llvm.vector.reduce.xor.v4i32(<4 x i32> %r)
  ret i32 %x
}
"""),
    ]
    for name, body in cases:
        p = os.path.join(td, f"neg_{name}.ll")
        write_ll(p, body)
        r = run([PEQUIV, "emit", "--a", p, "f", "--b", p, "f", "--bytes", "16"])
        assert r.returncode == 2 and "unsupported:" in r.stderr, (
            f"neg {name} should refuse: rc={r.returncode} {r.stderr}"
        )
    print("PASS negative_types")


def main():
    with tempfile.TemporaryDirectory() as td:
        test_pict_rows(td)
        test_all_256_imm8(td)
        test_real_clang_avx512(td)
        test_negative_types(td)
    print("ALL pternlog tests passed")


if __name__ == "__main__":
    main()
