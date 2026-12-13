#!/usr/bin/env python3
"""Tests for llvm.{u,s}{add,sub,mul}.with.overflow + extractvalue (SMT & checked paths)."""

import os
import subprocess
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PEQUIV = os.environ.get("PEQUIV", os.path.join(ROOT, "build", "pequiv"))
CHECK_SMT = os.path.join(ROOT, "scripts", "pequiv-check")
CHECK_PAIR = os.path.join(ROOT, "tools", "check-pair.sh")
CLANG = "/usr/bin/clang"
DL = 'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n\n'


def run(cmd, **kwargs):
    return subprocess.run(cmd, capture_output=True, text=True, **kwargs)


def write_ll(path, body):
    with open(path, "w", encoding="utf-8") as f:
        f.write(DL + body)


def compile_c(c_code, out_ll, opt="-O2"):
    r = run([CLANG, opt, "-fno-strict-aliasing", "-S", "-emit-llvm", "-x", "c", "-", "-o", out_ll], input=c_code)
    assert r.returncode == 0, f"clang failed: {r.stderr}"


def check_smt(a_ll, b_ll, fn, expect_eq=True, bytes_n=1):
    r = run([CHECK_SMT, "--a", a_ll, fn, "--b", b_ll, fn, "--bytes", str(bytes_n)])
    if expect_eq:
        assert r.returncode == 0 and "verdict: OracleEqual" in r.stdout, f"SMT eq fail {fn}: {r.stdout} {r.stderr}"
    else:
        assert r.returncode == 1, f"SMT ne fail {fn}: {r.stdout} {r.stderr}"


def check_checked(a_ll, b_ll, fn, expect_eq=True, bytes_n=0, fuel=8, out_flags=None):
    cmd = [CHECK_PAIR, a_ll, fn, b_ll, fn, str(bytes_n), str(fuel)] + (out_flags or [])
    r = run(cmd)
    if expect_eq:
        assert r.returncode == 0 and "Equal (checked)" in r.stdout, f"checked eq fail {fn}: {r.stdout} {r.stderr}"
    else:
        assert r.returncode == 1 and ("NotEqual (replayed)" in r.stdout or "Undefined" in r.stdout), (
            f"checked ne fail {fn}: rc={r.returncode} {r.stdout} {r.stderr}"
        )


def test_clang_builtin_overflow_with_outbuf(td):
    """Real clang -O2 __builtin_add_overflow / __builtin_sub_overflow with output pointer."""
    a_ll = os.path.join(td, "sadd_a.ll")
    b_ll = os.path.join(td, "sadd_b.ll")
    mut_ll = os.path.join(td, "sadd_mut.ll")

    compile_c("""
#include <stdint.h>
int checked_sadd(int64_t a, int64_t b, int64_t *out) {
  int64_t r;
  if (__builtin_add_overflow(a, b, &r)) return 0;
  *out = r;
  return 1;
}
""", a_ll)

    compile_c("""
#include <stdint.h>
int checked_sadd(int64_t a, int64_t b, int64_t *out) {
  uint64_t ua = (uint64_t)a, ub = (uint64_t)b;
  uint64_t us = ua + ub;
  int64_t s = (int64_t)us;
  if ((a > 0 && b > 0 && s < 0) || (a < 0 && b < 0 && s >= 0)) return 0;
  *out = s;
  return 1;
}
""", b_ll)

    # Mutant: wrong boundary (s <= 0 instead of s < 0 on positive overflow)
    compile_c("""
#include <stdint.h>
int checked_sadd(int64_t a, int64_t b, int64_t *out) {
  uint64_t ua = (uint64_t)a, ub = (uint64_t)b;
  uint64_t us = ua + ub;
  int64_t s = (int64_t)us;
  if ((a > 0 && b > 0 && s <= 0) || (a < 0 && b < 0 && s > 0)) return 0;
  *out = s;
  return 1;
}
""", mut_ll)

    # Confirm clang actually emitted llvm.sadd.with.overflow.i64!
    assert "llvm.sadd.with.overflow.i64" in open(a_ll).read()
    flags = ["--out-param", "2", "--out-bytes", "8", "--out-init", "zero"]
    check_checked(a_ll, b_ll, "checked_sadd", expect_eq=True, bytes_n=0, fuel=10, out_flags=flags)
    check_checked(a_ll, mut_ll, "checked_sadd", expect_eq=False, bytes_n=0, fuel=10, out_flags=flags)


def test_all_six_ovf_intrinsics(td):
    """Verify uadd, sadd, usub, ssub, umul, smul against exact widening reference on SMT & checked."""
    specs = [
        ("uadd", 8, "zext", "add", "ugt", "255"),
        ("usub", 8, "zext", "sub", "ugt", "255"),
        ("umul", 8, "zext", "mul", "ugt", "255"),
        ("sadd", 8, "sext", "add", "sgt_or_slt", None),
        ("ssub", 8, "sext", "sub", "sgt_or_slt", None),
        ("smul", 8, "sext", "mul", "sgt_or_slt", None),
    ]
    for name, w, ext, op, chk, lim in specs:
        a_ll = os.path.join(td, f"{name}_a.ll")
        b_ll = os.path.join(td, f"{name}_b.ll")
        write_ll(a_ll, f"""
define i16 @ovf_{name}(ptr %_p, i{w} %a, i{w} %b) {{
  %p = call {{ i{w}, i1 }} @llvm.{name}.with.overflow.i{w}(i{w} %a, i{w} %b)
  %v = extractvalue {{ i{w}, i1 }} %p, 0
  %f = extractvalue {{ i{w}, i1 }} %p, 1
  %zv = zext i{w} %v to i16
  %zf = zext i1 %f to i16
  %sf = shl i16 %zf, {w}
  %r = or i16 %zv, %sf
  ret i16 %r
}}
""")
        if chk == "ugt":
            ovf_expr = f"""
  %ovf = icmp ugt i16 %res, {lim}"""
        else:
            ovf_expr = f"""
  %hi = icmp sgt i16 %res, 127
  %lo = icmp slt i16 %res, -128
  %ovf = or i1 %hi, %lo"""
        write_ll(b_ll, f"""
define i16 @ovf_{name}(ptr %_p, i{w} %a, i{w} %b) {{
  %ea = {ext} i{w} %a to i16
  %eb = {ext} i{w} %b to i16
  %res = {op} i16 %ea, %eb
  %v = trunc i16 %res to i{w}{ovf_expr}
  %zv = zext i{w} %v to i16
  %zf = zext i1 %ovf to i16
  %sf = shl i16 %zf, {w}
  %r = or i16 %zv, %sf
  ret i16 %r
}}
""")
        check_smt(a_ll, b_ll, f"ovf_{name}", expect_eq=True, bytes_n=1)
        check_checked(a_ll, b_ll, f"ovf_{name}", expect_eq=True, bytes_n=1, fuel=6)


def test_poison_and_rejections(td):
    """Poison propagates through with.overflow; invalid extractvalue / wide mul are rejected."""
    pa = os.path.join(td, "poi_a.ll")
    pb = os.path.join(td, "poi_b.ll")
    write_ll(pa, """
define i1 @poi(ptr %_p, i8 %x) {
  %u = add nuw i8 %x, 1
  %p = call { i8, i1 } @llvm.uadd.with.overflow.i8(i8 %u, i8 0)
  %f = extractvalue { i8, i1 } %p, 1
  ret i1 %f
}
""")
    write_ll(pb, "define i1 @poi(ptr %_p, i8 %x) {\n  ret i1 false\n}\n")
    check_smt(pa, pb, "poi", expect_eq=False, bytes_n=1)
    check_checked(pa, pb, "poi", expect_eq=False, bytes_n=1, fuel=4)

    bad_idx = os.path.join(td, "bad_idx.ll")
    write_ll(bad_idx, """
define i8 @f(ptr %_p, i8 %a, i8 %b) {
  %p = call { i8, i1 } @llvm.uadd.with.overflow.i8(i8 %a, i8 %b)
  %v = extractvalue { i8, i1 } %p, 2
  ret i8 %v
}
""")
    r = run([PEQUIV, "tokens", "--fn", bad_idx, "f"])
    assert r.returncode == 2 and "out of range" in r.stderr, r.stderr

    bad_src = os.path.join(td, "bad_src.ll")
    write_ll(bad_src, """
define i8 @f(ptr %_p, i8 %a) {
  %v = extractvalue { i8, i1 } %a, 0
  ret i8 %v
}
""")
    r = run([PEQUIV, "tokens", "--fn", bad_src, "f"])
    assert r.returncode == 2 and "not a matching with.overflow" in r.stderr, r.stderr

    wide_mul = os.path.join(td, "wide_mul.ll")
    write_ll(wide_mul, """
define i1 @f(ptr %_p, i128 %a, i128 %b) {
  %p = call { i128, i1 } @llvm.umul.with.overflow.i128(i128 %a, i128 %b)
  %f = extractvalue { i128, i1 } %p, 1
  ret i1 %f
}
""")
    r = run([PEQUIV, "tokens", "--fn", wide_mul, "f"])
    assert r.returncode == 2 and "above 64 bits" in r.stderr, r.stderr

    # Synthetic register names must NEVER collide with valid LLVM names like %__ovf_v_0 / %__ovf_f_0.
    col_a = os.path.join(td, "col_a.ll")
    col_b = os.path.join(td, "col_b.ll")
    write_ll(col_a, """
define i8 @col(ptr %_p, i8 %__ovf_v_0, i8 %__ovf_f_0) {
  %p = call { i8, i1 } @llvm.sadd.with.overflow.i8(i8 %__ovf_v_0, i8 %__ovf_f_0)
  %v = extractvalue { i8, i1 } %p, 0
  %r = add i8 %v, %__ovf_v_0
  ret i8 %r
}
""")
    write_ll(col_b, """
define i8 @col(ptr %_p, i8 %a, i8 %b) {
  %s = add i8 %a, %b
  %r = add i8 %s, %a
  ret i8 %r
}
""")
    check_smt(col_a, col_b, "col", expect_eq=True, bytes_n=1)
    check_checked(col_a, col_b, "col", expect_eq=True, bytes_n=1, fuel=6)


def main():
    with tempfile.TemporaryDirectory(prefix="pequiv-ovf-") as td:
        test_clang_builtin_overflow_with_outbuf(td)
        test_all_six_ovf_intrinsics(td)
        test_poison_and_rejections(td)
    print("ovf: all tests passed")


if __name__ == "__main__":
    main()
