#!/usr/bin/env python3
"""Tests for @llvm.memset.p0.{i64,i32} lowering (checked path & token/fstar emit)."""

import csv
import os
import platform
import subprocess
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PEQUIV = os.environ.get("PEQUIV", os.path.join(ROOT, "build", "pequiv"))
CHECK_PAIR = os.path.join(ROOT, "tools", "check-pair.sh")
PAIR_CHECKER = os.path.join(ROOT, "build", "pair-checker")
PICT_TSV = os.path.join(ROOT, "verification", "pict", "memset.tsv")
CLANG = os.environ.get("PEQUIV_CC", "/usr/bin/clang")
DL = 'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n\n'
HAS_CHECKER = os.path.isfile(PAIR_CHECKER) and os.access(PAIR_CHECKER, os.X_OK)

LENS = {"len0": 0, "len1": 1, "len7": 7, "len16": 16, "len64": 64}
ALIGNS = {"align1": 1, "align16": 16}


def run(cmd, **kwargs):
    env = os.environ.copy()
    env["PEQUIV"] = PEQUIV
    return subprocess.run(cmd, capture_output=True, text=True, env=env, **kwargs)


def write_ll(path, body):
    with open(path, "w", encoding="utf-8") as f:
        f.write(DL + body)


def byte_store_lines(ptr_name, val_expr, length, mutated=False):
    lines = []
    for i in range(length):
        if i == 0:
            p = ptr_name
        else:
            p = f"%p{i}"
            lines.append(f"  {p} = getelementptr inbounds i8, ptr {ptr_name}, i64 {i}")
        v = val_expr
        if mutated and i == length - 1:
            lines.append(f"  %vm = xor i8 {val_expr}, 1")
            v = "%vm"
        lines.append(f"  store i8 {v}, ptr {p}, align 1")
    return "\n".join(lines)


def test_pict_matrix(td):
    with open(PICT_TSV, encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    assert len(rows) >= 15
    for i, row in enumerate(rows):
        length = LENS[row["LEN"]]
        val_kind = row["VAL_KIND"]
        align = ALIGNS[row["ALIGN"]]
        target_kind = row["TARGET_KIND"]
        mutated = row["REL"] == "mutated"

        if val_kind == "const_zero":
            val_expr = "0"
            extra_param = ""
        elif val_kind == "const_nz":
            val_expr = "165"
            extra_param = ""
        else:
            val_expr = "%v"
            extra_param = ", i8 %v"

        a_ll = os.path.join(td, f"ms_{i}_a.ll")
        b_ll = os.path.join(td, f"ms_{i}_b.ll")

        ptr_attrs = f"align {align}" if length == 0 else f"noundef nonnull align {align} dereferenceable({length})"
        if target_kind == "alloca_local":
            sz = max(length, 1)
            ret_off = max(length - 1, 0)
            load_tail = (
                f"  %lp = getelementptr inbounds i8, ptr %buf, i64 {ret_off}\n"
                f"  %r = load i8, ptr %lp, align 1\n"
                f"  ret i8 %r\n"
            )
            init_line = "  store i8 7, ptr %buf, align 1\n" if length == 0 else ""
            ll_a = (
                f"define i8 @f(ptr %_p{extra_param}) {{\n"
                f"  %buf = alloca [{sz} x i8], align 16\n"
                f"{init_line}"
                f"  call void @llvm.memset.p0.i64(ptr {ptr_attrs} %buf, i8 {val_expr}, i64 {length}, i1 false)\n"
                f"{load_tail}"
                f"}}\n"
            )
            ll_b = (
                f"define i8 @f(ptr %_p{extra_param}) {{\n"
                f"  %buf = alloca [{sz} x i8], align 16\n"
                f"{init_line}"
                f"{byte_store_lines('%buf', val_expr, length, mutated=mutated)}\n"
                f"{load_tail}"
                f"}}\n"
            )
            out_flags = []
        else:
            out_bytes = max(length, 1)
            out_init = "poison" if target_kind == "outbuf_poison" else "zero"
            ll_a = (
                f"define void @f(ptr noundef writeonly %out{extra_param}) {{\n"
                f"  tail call void @llvm.memset.p0.i64(ptr {ptr_attrs} %out, i8 {val_expr}, i64 {length}, i1 false)\n"
                f"  ret void\n"
                f"}}\n"
            )
            ll_b = (
                f"define void @f(ptr noundef writeonly %out{extra_param}) {{\n"
                f"{byte_store_lines('%out', val_expr, length, mutated=mutated)}\n"
                f"  ret void\n"
                f"}}\n"
            )
            out_flags = ["--out-param", "0", "--out-bytes", str(out_bytes), "--out-init", out_init]

        write_ll(a_ll, ll_a)
        write_ll(b_ll, ll_b)

        # Always verify token emission and F* IR lowering structure (effective even without pair-checker in CI).
        tok_cmd = [PEQUIV, "tokens", "--fn", a_ll, "f"] + out_flags
        rt = run(tok_cmd)
        assert rt.returncode == 0, f"tokens row {i} failed: {rt.stderr}"
        rf = run([PEQUIV, "fstar", "--fn", a_ll, "f"] + out_flags)
        assert rf.returncode == 0, f"fstar row {i} failed: {rf.stderr}"
        fstar_ir = rf.stdout
        # Verify expected IStore chunk count and chunk types in the emitted F* IR.
        exp_types = []
        rem = length
        while rem > 0:
            sz = 16 if rem >= 16 else 8 if rem >= 8 else 4 if rem >= 4 else 2 if rem >= 2 else 1
            exp_types.append("(TVec 16 8)" if sz == 16 else f"(TInt {sz * 8})")
            rem -= sz
        store_lines = [ln for ln in fstar_ir.splitlines() if "IStore " in ln]
        extra_init_stores = 1 if (target_kind == "alloca_local" and length == 0) else 0
        if target_kind == "outbuf_zero":
            # outbuf_zero emits initial zero-fill IStores for out_bytes before the body;
            # the trailing len(exp_types) IStores must match our memset chunks in order.
            assert len(store_lines) >= len(exp_types), f"row {i}: too few IStores in {fstar_ir}"
            body_stores = store_lines[len(store_lines) - len(exp_types):]
        else:
            assert len(store_lines) == len(exp_types) + extra_init_stores, (
                f"row {i}: expected {len(exp_types) + extra_init_stores} IStores, got {len(store_lines)}"
            )
            body_stores = store_lines[extra_init_stores:]
        for st_line, ety in zip(body_stores, exp_types):
            assert ety in st_line, f"row {i}: expected type {ety} in {st_line}"
        if val_kind == "const_nz" and length >= 1:
            assert "165" in fstar_ir or "42405" in fstar_ir or "2779096485" in fstar_ir, (
                f"row {i}: constant 0xA5 missing from lowered IR"
            )

        if HAS_CHECKER:
            rc = run([CHECK_PAIR, a_ll, "f", b_ll, "f", "0", "16"] + out_flags)
            if mutated:
                assert rc.returncode == 1 and "NotEqual (replayed)" in rc.stdout, f"mut row {i}: {rc.stdout} {rc.stderr}"
            else:
                assert rc.returncode == 0 and "Equal (checked)" in rc.stdout, f"eq row {i}: {rc.stdout} {rc.stderr}"
    print(f"PASS pict_matrix ({len(rows)} rows, checked={'on' if HAS_CHECKER else 'tokens-only'})")


def test_real_neon_clear_block64(td):
    if platform.machine() not in ("arm64", "aarch64"):
        print("SKIP real_neon_clear_block64 (non-arm64 host)")
        return
    neon_ll = os.path.join(td, "clear_neon.ll")
    ref_ll = os.path.join(td, "clear_ref.ll")
    mut_ll = os.path.join(td, "clear_mut.ll")
    neon_c = """
#include <arm_neon.h>
#include <stdint.h>
void entry_clear_block64(uint8_t *c) {
  const uint8x16_t z16 = vdupq_n_u8(0);
  vst1q_u8(c, z16);
  vst1q_u8(c + 16u, z16);
  vst1q_u8(c + 32u, z16);
  vst1q_u8(c + 48u, z16);
}
"""
    ref_c = """
#include <stdint.h>
void entry_clear_block64(uint8_t *c) {
  for (unsigned i = 0; i < 64u; i++) c[i] = 0;
}
"""
    mut_c = """
#include <stdint.h>
void entry_clear_block64(uint8_t *c) {
  for (unsigned i = 0; i < 63u; i++) c[i] = 0;
  c[63] = 1;
}
"""
    for src, out in ((neon_c, neon_ll), (ref_c, ref_ll), (mut_c, mut_ll)):
        r = run([CLANG, "-O2", "-fno-strict-aliasing", "-S", "-emit-llvm", "-x", "c", "-", "-o", out], input=src)
        assert r.returncode == 0, f"clang failed: {r.stderr}"
    assert "@llvm.memset.p0.i64" in open(neon_ll).read()
    out_flags = ["--out-param", "0", "--out-bytes", "64", "--out-init", "poison"]
    if HAS_CHECKER:
        r1 = run([CHECK_PAIR, neon_ll, "entry_clear_block64", ref_ll, "entry_clear_block64", "0", "16"] + out_flags)
        assert r1.returncode == 0 and "Equal (checked)" in r1.stdout, f"clear64 eq fail: {r1.stdout} {r1.stderr}"
        r2 = run([CHECK_PAIR, neon_ll, "entry_clear_block64", mut_ll, "entry_clear_block64", "0", "16"] + out_flags)
        assert r2.returncode == 1 and "NotEqual (replayed)" in r2.stdout, f"clear64 mut fail: {r2.stdout} {r2.stderr}"
    print("PASS real_neon_clear_block64")


def test_memset_i32_and_rejections(td):
    # i32 length variant
    ok32 = os.path.join(td, "ms32.ll")
    ref32 = os.path.join(td, "ms32_ref.ll")
    write_ll(ok32, """
define void @f(ptr %out) {
  call void @llvm.memset.p0.i32(ptr align 1 %out, i8 42, i32 4, i1 false)
  ret void
}
""")
    write_ll(ref32, """
define void @f(ptr %out) {
  store i32 707406378, ptr %out, align 1
  ret void
}
""")
    flags = ["--out-param", "0", "--out-bytes", "4", "--out-init", "poison"]
    rt = run([PEQUIV, "tokens", "--fn", ok32, "f"] + flags)
    assert rt.returncode == 0, f"ms32 tokens fail: {rt.stderr}"
    if HAS_CHECKER:
        rc = run([CHECK_PAIR, ok32, "f", ref32, "f", "0", "8"] + flags)
        assert rc.returncode == 0 and "Equal (checked)" in rc.stdout, f"ms32 checked fail: {rc.stdout} {rc.stderr}"

    # Rejections
    bad_cases = [
        ("volatile_true", """
define void @f(ptr %out) {
  call void @llvm.memset.p0.i64(ptr align 1 %out, i8 0, i64 4, i1 true)
  ret void
}
"""),
        ("var_len", """
define void @f(ptr %out, i64 %n) {
  call void @llvm.memset.p0.i64(ptr align 1 %out, i8 0, i64 %n, i1 false)
  ret void
}
"""),
        ("deref_gt_len", """
define void @f(ptr %out) {
  call void @llvm.memset.p0.i64(ptr align 1 dereferenceable(16) %out, i8 0, i64 4, i1 false)
  ret void
}
"""),
        ("align_32", """
define void @f(ptr %out) {
  call void @llvm.memset.p0.i64(ptr align 32 %out, i8 0, i64 4, i1 false)
  ret void
}
"""),
        ("len0_noundef_ptr", """
define void @f(ptr %out) {
  call void @llvm.memset.p0.i64(ptr noundef align 1 %out, i8 0, i64 0, i1 false)
  ret void
}
"""),
        ("len0_align16", """
define void @f(ptr %out) {
  call void @llvm.memset.p0.i64(ptr align 16 %out, i8 0, i64 0, i1 false)
  ret void
}
"""),
        ("callsite_forbids_write", """
define void @f(ptr %out) {
  call void @llvm.memset.p0.i64(ptr align 1 %out, i8 0, i64 4, i1 false) #0
  ret void
}
attributes #0 = { memory(argmem: read) }
"""),
        ("shared_attr_group_forbids_write", """
define void @f(ptr %out) {
  call void @llvm.memset.p0.i64(ptr align 1 %out, i8 0, i64 0, i1 false) #0
  call void @llvm.memset.p0.i64(ptr align 1 %out, i8 0, i64 4, i1 false) #0
  ret void
}
attributes #0 = { memory(argmem: read) }
"""),
        ("tail_call_into_alloca", """
define i8 @f(ptr %_p) {
  %buf = alloca [4 x i8], align 16
  tail call void @llvm.memset.p0.i64(ptr align 1 %buf, i8 0, i64 4, i1 false)
  %v = load i8, ptr %buf, align 1
  ret i8 %v
}
"""),
    ]
    for name, body in bad_cases:
        ll = os.path.join(td, f"rej_{name}.ll")
        write_ll(ll, body)
        use_flags = [] if name == "tail_call_into_alloca" else flags
        r = run([PEQUIV, "tokens", "--fn", ll, "f"] + use_flags)
        assert r.returncode == 2, f"expected rc=2 for {name}, got rc={r.returncode}: {r.stdout} {r.stderr}"

    # Multiple runtime-value memsets (258B + 2B) must not collide on synthetic register names.
    multi_a = os.path.join(td, "multi_a.ll")
    multi_b = os.path.join(td, "multi_b.ll")
    write_ll(multi_a, """
define i16 @f(ptr %_p, i8 %v1, i8 %v2) {
  %buf = alloca [260 x i8], align 16
  call void @llvm.memset.p0.i64(ptr align 1 %buf, i8 %v1, i64 258, i1 false)
  %p2 = getelementptr inbounds i8, ptr %buf, i64 258
  call void @llvm.memset.p0.i64(ptr align 1 %p2, i8 %v2, i64 2, i1 false)
  %q1 = getelementptr inbounds i8, ptr %buf, i64 257
  %b1 = load i8, ptr %q1, align 1
  %q2 = getelementptr inbounds i8, ptr %buf, i64 259
  %b2 = load i8, ptr %q2, align 1
  %z1 = zext i8 %b1 to i16
  %z2 = zext i8 %b2 to i16
  %s2 = shl i16 %z2, 8
  %r = or i16 %z1, %s2
  ret i16 %r
}
""")
    write_ll(multi_b, """
define i16 @f(ptr %_p, i8 %v1, i8 %v2) {
  %z1 = zext i8 %v1 to i16
  %z2 = zext i8 %v2 to i16
  %s2 = shl i16 %z2, 8
  %r = or i16 %z1, %s2
  ret i16 %r
}
""")
    rm_tok = run([PEQUIV, "tokens", "--fn", multi_a, "f"])
    assert rm_tok.returncode == 0, f"multi memset tokens fail: {rm_tok.stderr}"
    rm_fs = run([PEQUIV, "fstar", "--fn", multi_a, "f"])
    assert rm_fs.returncode == 0, f"multi memset fstar fail: {rm_fs.stderr}"
    # Verify both %v1 (OReg 1) and %v2 (OReg 2) are zext'd to TInt 16 for the two 2-byte tail chunks,
    # proving the synthetic register names did not collide even when pair-checker is absent.
    assert "ZExt" in rm_fs.stdout and "(TInt 8) (OReg 1) (TInt 16)" in rm_fs.stdout, rm_fs.stdout
    assert "(TInt 8) (OReg 2) (TInt 16)" in rm_fs.stdout, rm_fs.stdout
    if HAS_CHECKER:
        rm_chk = run([CHECK_PAIR, multi_a, "f", multi_b, "f", "1", "16"])
        assert rm_chk.returncode == 0 and "Equal (checked)" in rm_chk.stdout, f"multi memset checked fail: {rm_chk.stdout} {rm_chk.stderr}"
    print(f"PASS memset_i32_and_rejections ({len(bad_cases)} rejections + multi-memset)")


def main():
    with tempfile.TemporaryDirectory() as td:
        test_pict_matrix(td)
        test_real_neon_clear_block64(td)
        test_memset_i32_and_rejections(td)
    print("ALL memset tests passed")


if __name__ == "__main__":
    main()
