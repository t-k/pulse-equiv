#!/usr/bin/env python3
"""Tests for non-uniform (and uniform) constant-mask shufflevector lowering."""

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
PICT_TSV = os.path.join(ROOT, "verification", "pict", "shufflevector.tsv")
DL = 'target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"\n\n'
HAS_CHECKER = os.path.isfile(PAIR_CHECKER) and os.access(PAIR_CHECKER, os.X_OK)
REQUIRE_CHECKER = os.environ.get("PEQUIV_REQUIRE_CHECKER") == "1"

SHAPES = {
    "v16i8": (16, 8),
    "v8i8": (8, 8),
    "v4i32": (4, 32),
    "v8i16": (8, 16),
    "v2i64": (2, 64),
}


def run(cmd, **kwargs):
    env = os.environ.copy()
    env["PEQUIV"] = PEQUIV
    return subprocess.run(cmd, capture_output=True, text=True, env=env, **kwargs)


def write_ll(path, body):
    with open(path, "w", encoding="utf-8") as f:
        f.write(DL + body)


def build_mask(src_ty, mask_kind):
    n, _ = SHAPES[src_ty]
    if mask_kind == "uniform":
        return [1 % n] * n, False, False
    if mask_kind == "zip_interleave":
        m = []
        for i in range(n // 2):
            m.append(i)
            m.append(n + i)
        return m, False, False
    if mask_kind == "reverse":
        return list(reversed(range(n))), False, False
    if mask_kind == "concat_or_slice":
        if src_ty == "v8i8":
            return list(range(16)), False, False  # <8 x i8> + <8 x i8> -> <16 x i8>
        if src_ty == "v16i8":
            return [0, 16, 1, 17, 2, 18, 3, 19], False, False  # <16 x i8> -> <8 x i8>
        if src_ty == "v4i32":
            return [3, 5], False, False  # <4 x i32> -> <2 x i32>
        raise ValueError(src_ty)
    if mask_kind == "single_a_poison_b":
        return [(i * 3 + 1) % n for i in range(n)], False, True
    if mask_kind == "single_b_poison_a":
        return [n + ((i * 3 + 1) % n) for i in range(n)], True, False
    if mask_kind == "poison_selected":
        return [0, n] + [0] * (n - 2), False, True
    if mask_kind == "oob_idx":
        return [0, 2 * n] + [0] * (n - 2), False, False
    raise ValueError(mask_kind)


def format_vec_const(n, bits, vals):
    return "<" + ", ".join(f"i{bits} {v}" for v in vals) + ">"


def make_shuf_and_ref_ir(src_ty, mask_kind, src_kind):
    n, bits = SHAPES[src_ty]
    mask, a_poison, b_poison = build_mask(src_ty, mask_kind)
    m = len(mask)
    vty = f"<{n} x i{bits}>"
    out_vty = f"<{m} x i{bits}>"
    out_bits = m * bits
    nbytes = (n * bits) // 8
    total_bytes = nbytes * 2

    mask_str = "<" + ", ".join(f"i32 {c}" for c in mask) + ">"

    # Prepare source operands %va and %vb in IR.
    if src_kind == "load":
        setup = (
            f"  %va = load {vty}, ptr %p, align 1\n"
            f"  %p2 = getelementptr inbounds nuw i8, ptr %p, i64 {nbytes}\n"
            f"  %vb = load {vty}, ptr %p2, align 1\n"
        )
        ref_a_vals = None
        ref_b_vals = None
    elif src_kind == "insertelement":
        setup = (
            f"  %va0 = load {vty}, ptr %p, align 1\n"
            f"  %p2 = getelementptr inbounds nuw i8, ptr %p, i64 {nbytes}\n"
            f"  %vb0 = load {vty}, ptr %p2, align 1\n"
            f"  %e0 = load i{bits}, ptr %p2, align 1\n"
            f"  %va = insertelement {vty} %va0, i{bits} %e0, i64 {1 % n}\n"
            f"  %vb = insertelement {vty} %vb0, i{bits} 42, i64 0\n"
        )
        ref_a_vals = "ins"
        ref_b_vals = "ins"
    elif src_kind == "const":
        ca = [(i * 7 + 3) & ((1 << bits) - 1) for i in range(n)]
        cb = [(i * 11 + 5) & ((1 << bits) - 1) for i in range(n)]
        setup = (
            f"  %va = or {vty} {format_vec_const(n, bits, ca)}, zeroinitializer\n"
            f"  %vb = or {vty} {format_vec_const(n, bits, cb)}, zeroinitializer\n"
        )
        ref_a_vals = ca
        ref_b_vals = cb
    else:
        raise ValueError(src_kind)

    op_a = "poison" if a_poison else "%va"
    op_b = "poison" if b_poison else "%vb"

    shuf_ir = f"""
define i{out_bits} @f(ptr %p) {{
{setup}  %s = shufflevector {vty} {op_a}, {vty} {op_b}, <{m} x i32> {mask_str}
  %r = bitcast {out_vty} %s to i{out_bits}
  ret i{out_bits} %r
}}
"""
    if mask_kind in ("poison_selected", "oob_idx"):
        return shuf_ir, None, None, total_bytes

    # Build independent scalar reference IR by loading each lane directly from memory (or const).
    ref_lines = [f"define i{out_bits} @f(ptr %p) {{"]
    acc = None
    elem_bytes = bits // 8
    for j, c in enumerate(mask):
        from_b = c >= n
        sl = c - n if from_b else c
        if src_kind == "const":
            v = ref_b_vals[sl] if from_b else ref_a_vals[sl]
            val_reg = f"%c_{j}"
            ref_lines.append(f"  {val_reg} = zext i{bits} {v} to i{out_bits}")
        else:
            if src_kind == "insertelement" and not from_b and sl == (1 % n):
                off = nbytes  # %e0 loaded from %p2
                ref_lines.append(f"  %gp_{j} = getelementptr inbounds nuw i8, ptr %p, i64 {off}")
                ref_lines.append(f"  %ld_{j} = load i{bits}, ptr %gp_{j}, align 1")
                val_reg = f"%zx_{j}"
                ref_lines.append(f"  {val_reg} = zext i{bits} %ld_{j} to i{out_bits}")
            elif src_kind == "insertelement" and from_b and sl == 0:
                val_reg = f"%c_{j}"
                ref_lines.append(f"  {val_reg} = zext i{bits} 42 to i{out_bits}")
            else:
                off = (nbytes if from_b else 0) + sl * elem_bytes
                ref_lines.append(f"  %gp_{j} = getelementptr inbounds nuw i8, ptr %p, i64 {off}")
                ref_lines.append(f"  %ld_{j} = load i{bits}, ptr %gp_{j}, align 1")
                val_reg = f"%zx_{j}"
                ref_lines.append(f"  {val_reg} = zext i{bits} %ld_{j} to i{out_bits}")
        if j > 0:
            sh_reg = f"%sh_{j}"
            ref_lines.append(f"  {sh_reg} = shl i{out_bits} {val_reg}, {j * bits}")
            term = sh_reg
        else:
            term = val_reg
        if acc is None:
            acc = term
        else:
            or_reg = f"%or_{j}"
            ref_lines.append(f"  {or_reg} = or i{out_bits} {acc}, {term}")
            acc = or_reg
    ref_lines.append(f"  ret i{out_bits} {acc}")
    ref_lines.append("}")
    ref_ir = "\n".join(ref_lines) + "\n"

    # Mutated ref: flip bit 0 of output.
    mut_ir = ref_ir.replace(f"ret i{out_bits} {acc}", f"  %mut = xor i{out_bits} {acc}, 1\n  ret i{out_bits} %mut")
    return shuf_ir, ref_ir, mut_ir, total_bytes


def test_pict_rows(td):
    with open(PICT_TSV, encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    assert len(rows) == 40, f"expected 40 PICT rows, got {len(rows)}"
    checked_count = 0
    for idx, row in enumerate(rows):
        src_ty = row["SRC_TY"]
        mask_kind = row["MASK_KIND"]
        src_kind = row["SRC_KIND"]
        path = row["PATH"]
        a_ll = os.path.join(td, f"s_{idx}_a.ll")
        b_ll = os.path.join(td, f"s_{idx}_b.ll")
        m_ll = os.path.join(td, f"s_{idx}_m.ll")

        shuf_ir, ref_ir, mut_ir, total_bytes = make_shuf_and_ref_ir(src_ty, mask_kind, src_kind)
        write_ll(a_ll, shuf_ir)
        if ref_ir is None:
            r = run([PEQUIV, "emit", "--a", a_ll, "f", "--b", a_ll, "f", "--bytes", str(total_bytes)])
            assert r.returncode == 2 and "unsupported:" in r.stderr, (
                f"row {idx} ({row}) should refuse: rc={r.returncode} {r.stderr}"
            )
            continue

        write_ll(b_ll, ref_ir)
        write_ll(m_ll, mut_ir)

        if path == "smt" or not HAS_CHECKER:
            r = run([CHECK_SMT, "--a", a_ll, "f", "--b", b_ll, "f", "--bytes", str(total_bytes)])
            assert r.returncode == 0 and "verdict: OracleEqual" in r.stdout, (
                f"row {idx} ({row}) smt eq fail: rc={r.returncode} {r.stdout} {r.stderr}"
            )
            r_ne = run([CHECK_SMT, "--a", a_ll, "f", "--b", m_ll, "f", "--bytes", str(total_bytes)])
            assert r_ne.returncode == 1 and "verdict: NotEqual" in r_ne.stdout, (
                f"row {idx} ({row}) smt ne fail: rc={r_ne.returncode} {r_ne.stdout} {r_ne.stderr}"
            )
        else:
            checked_count += 1
            r = run([CHECK_PAIR, a_ll, "f", b_ll, "f", str(total_bytes), "8"])
            assert r.returncode == 0 and "Equal (checked)" in r.stdout, (
                f"row {idx} ({row}) checked eq fail: rc={r.returncode} {r.stdout} {r.stderr}"
            )
            r_ne = run([CHECK_PAIR, a_ll, "f", m_ll, "f", str(total_bytes), "8"])
            assert r_ne.returncode == 1 and "NotEqual (replayed)" in r_ne.stdout, (
                f"row {idx} ({row}) checked ne fail: rc={r_ne.returncode} {r_ne.stdout} {r_ne.stderr}"
            )
    if REQUIRE_CHECKER:
        assert checked_count > 0, "PEQUIV_REQUIRE_CHECKER=1 but no checked rows ran"
    print(f"PASS pict_rows ({len(rows)} rows, {checked_count} checked)")


def test_real_neon_hex_encode_16_to_32(td):
    """Real arm64 NEON 16B->32B hex encode using vzip1q_u8/vzip2q_u8 + vqtbl1q_u8."""
    if os.uname().machine not in ("arm64", "aarch64"):
        print("SKIP real_neon_hex_encode_16_to_32 (non-arm64 host)")
        return
    neon_c = os.path.join(td, "hex_neon.c")
    ref_c = os.path.join(td, "hex_ref.c")
    with open(neon_c, "w", encoding="utf-8") as f:
        f.write("""
#include <arm_neon.h>
#include <stdint.h>

static const uint8_t HEX[16] = "0123456789abcdef";

void hex16_to_32(const uint8_t *in, uint8_t *out) {
  uint8x16_t tbl = vld1q_u8(HEX);
  uint8x16_t v = vld1q_u8(in);
  uint8x16_t hi_nib = vshrq_n_u8(v, 4);
  uint8x16_t lo_nib = vandq_u8(v, vdupq_n_u8(0x0f));
  uint8x16_t hi_chr = vqtbl1q_u8(tbl, hi_nib);
  uint8x16_t lo_chr = vqtbl1q_u8(tbl, lo_nib);
  uint8x16_t out0 = vzip1q_u8(hi_chr, lo_chr);
  uint8x16_t out1 = vzip2q_u8(hi_chr, lo_chr);
  vst1q_u8(out, out0);
  vst1q_u8(out + 16, out1);
}
""")
    with open(ref_c, "w", encoding="utf-8") as f:
        f.write("""
#include <stdint.h>

static const uint8_t HEX[16] = "0123456789abcdef";

void hex16_to_32(const uint8_t *in, uint8_t *out) {
  for (int i = 0; i < 16; i++) {
    uint8_t b = in[i];
    out[2 * i] = HEX[b >> 4];
    out[2 * i + 1] = HEX[b & 0x0f];
  }
}
""")
    neon_ll = os.path.join(td, "hex_neon.ll")
    ref_ll = os.path.join(td, "hex_ref.ll")
    target = "arm64-apple-macos14" if os.uname().sysname == "Darwin" else "aarch64-unknown-linux-gnu"
    r1 = run([CLANG, f"--target={target}", "-O2", "-fno-strict-aliasing",
              "-S", "-emit-llvm", neon_c, "-o", neon_ll])
    assert r1.returncode == 0, f"clang neon failed: {r1.stderr}"
    r2 = run([CLANG, f"--target={target}", "-O2", "-fno-strict-aliasing",
              "-S", "-emit-llvm", ref_c, "-o", ref_ll])
    assert r2.returncode == 0, f"clang ref failed: {r2.stderr}"
    ir_txt = open(neon_ll, encoding="utf-8").read()
    assert "shufflevector <16 x i8>" in ir_txt, "expected non-uniform shufflevector in NEON IR"

    if HAS_CHECKER:
        rc = run([
            CHECK_PAIR, neon_ll, "hex16_to_32", ref_ll, "hex16_to_32", "16", "64",
            "--out-param", "1", "--out-bytes", "32", "--out-init", "poison",
        ])
        assert rc.returncode == 0 and "Equal (checked)" in rc.stdout, (
            f"NEON hex16_to_32 checked fail: rc={rc.returncode} {rc.stdout} {rc.stderr}"
        )
    else:
        rt = run([
            PEQUIV, "tokens", neon_ll, "hex16_to_32",
            "--out-param", "1", "--out-bytes", "32", "--out-init", "poison",
        ])
        assert rt.returncode == 0, f"NEON hex16_to_32 tokens fail: {rt.stderr}"
    print("PASS real_neon_hex_encode_16_to_32")


def main():
    with tempfile.TemporaryDirectory() as td:
        test_pict_rows(td)
        test_real_neon_hex_encode_16_to_32(td)
    print("ALL shufflevector tests passed")


if __name__ == "__main__":
    main()
