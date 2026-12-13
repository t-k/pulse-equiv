#!/usr/bin/env python3
"""Tests for writable output buffer equivalence (--out-param / --out-bytes / --out-init)."""

import os
import subprocess
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PEQUIV = os.environ.get("PEQUIV", os.path.join(ROOT, "build", "pequiv"))
CHECK_PAIR = os.path.join(ROOT, "tools", "check-pair.sh")
CLANG = "/usr/bin/clang"
DL = 'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n\n'


def run(cmd, **kwargs):
    return subprocess.run(cmd, capture_output=True, text=True, **kwargs)


def write_ll(path, body):
    with open(path, "w", encoding="utf-8") as f:
        f.write(DL + body)


def compile_c_to_ll(c_code, out_ll, opt="-O2"):
    r = run([CLANG, opt, "-fno-strict-aliasing", "-S", "-emit-llvm", "-x", "c", "-", "-o", out_ll], input=c_code)
    assert r.returncode == 0, f"clang failed: {r.stderr}"


def check_pair(a_ll, fn_a, b_ll, fn_b, bytes_n, fuel, out_flags, expect_eq=True):
    cmd = [CHECK_PAIR, a_ll, fn_a, b_ll, fn_b, str(bytes_n), str(fuel)] + out_flags
    r = run(cmd)
    if expect_eq:
        assert r.returncode == 0 and "Equal (checked)" in r.stdout, (
            f"expected Equal (checked) for {fn_a}: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}"
        )
    else:
        assert r.returncode == 1 and ("NotEqual (replayed)" in r.stdout or "Undefined" in r.stdout), (
            f"expected NotEqual/Undefined for {fn_a}: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}"
        )


def expect_reject(args, substr):
    r = run([PEQUIV] + args)
    assert r.returncode == 2, f"expected rc=2 for {args}, got {r.returncode}: {r.stderr!r}"
    assert substr in r.stderr, f"expected {substr!r} in stderr, got {r.stderr!r}"


def test_clang_encode_u32_le(td):
    """Real clang -O2 void function: byte-by-byte vs memcpy uint32_t store."""
    a_ll = os.path.join(td, "u32_a.ll")
    b_ll = os.path.join(td, "u32_b.ll")
    mut_swap_ll = os.path.join(td, "u32_swap.ll")
    mut_miss_ll = os.path.join(td, "u32_miss.ll")

    compile_c_to_ll("""
#include <stdint.h>
void encode_u32_le(uint32_t x, uint8_t *out) {
  out[0] = (uint8_t)(x & 0xffu);
  out[1] = (uint8_t)((x >> 8) & 0xffu);
  out[2] = (uint8_t)((x >> 16) & 0xffu);
  out[3] = (uint8_t)((x >> 24) & 0xffu);
}
""", a_ll)

    compile_c_to_ll("""
#include <stdint.h>
void encode_u32_le(uint32_t x, uint8_t *out) {
  uint32_t lo = x & 0xffffu;
  uint32_t hi = x >> 16;
  out[0] = (uint8_t)lo;
  out[1] = (uint8_t)(lo >> 8);
  out[2] = (uint8_t)hi;
  out[3] = (uint8_t)(hi >> 8);
}
""", b_ll)

    compile_c_to_ll("""
#include <stdint.h>
void encode_u32_le(uint32_t x, uint8_t *out) {
  out[0] = (uint8_t)(x & 0xffu);
  out[1] = (uint8_t)((x >> 16) & 0xffu);
  out[2] = (uint8_t)((x >> 8) & 0xffu);
  out[3] = (uint8_t)((x >> 24) & 0xffu);
}
""", mut_swap_ll)

    compile_c_to_ll("""
#include <stdint.h>
void encode_u32_le(uint32_t x, uint8_t *out) {
  out[0] = (uint8_t)(x & 0xffu);
  out[1] = (uint8_t)((x >> 8) & 0xffu);
  out[2] = (uint8_t)((x >> 16) & 0xffu);
}
""", mut_miss_ll)

    flags = ["--out-param", "1", "--out-bytes", "4"]
    check_pair(a_ll, "encode_u32_le", b_ll, "encode_u32_le", 0, 4, flags, expect_eq=True)
    check_pair(a_ll, "encode_u32_le", mut_swap_ll, "encode_u32_le", 0, 4, flags, expect_eq=False)
    check_pair(a_ll, "encode_u32_le", mut_miss_ll, "encode_u32_le", 0, 4, flags, expect_eq=False)

    # Also verify `pequiv fstar` succeeds on the same clang IR.
    r = run([PEQUIV, "fstar", "--fn", a_ll, "encode_u32_le"] + flags)
    assert r.returncode == 0 and "IAlloca 1" in r.stdout and "TRet (TInt 32)" in r.stdout, r.stderr


def test_clang_in_and_out_buffer(td):
    """Real clang -O2 function with BOTH read-only input buffer (ptr %in) and writable output buffer (ptr %out)."""
    a_ll = os.path.join(td, "b64_a.ll")
    b_ll = os.path.join(td, "b64_b.ll")
    mut_ll = os.path.join(td, "b64_mut.ll")

    # Pack 3 input bytes into 4 6-bit symbols + return 4.
    compile_c_to_ll("""
#include <stdint.h>
int pack3to4(const uint8_t *in, uint8_t *out) {
  uint32_t v = ((uint32_t)in[0] << 16) | ((uint32_t)in[1] << 8) | (uint32_t)in[2];
  out[0] = (uint8_t)((v >> 18) & 0x3fu);
  out[1] = (uint8_t)((v >> 12) & 0x3fu);
  out[2] = (uint8_t)((v >> 6) & 0x3fu);
  out[3] = (uint8_t)(v & 0x3fu);
  return 4;
}
""", a_ll)

    compile_c_to_ll("""
#include <stdint.h>
int pack3to4(const uint8_t *in, uint8_t *out) {
  uint8_t a = in[0], b = in[1], c = in[2];
  out[0] = (uint8_t)(a >> 2);
  out[1] = (uint8_t)(((a & 0x03u) << 4) | (b >> 4));
  out[2] = (uint8_t)(((b & 0x0fu) << 2) | (c >> 6));
  out[3] = (uint8_t)(c & 0x3fu);
  return 4;
}
""", b_ll)

    compile_c_to_ll("""
#include <stdint.h>
int pack3to4(const uint8_t *in, uint8_t *out) {
  uint8_t a = in[0], b = in[1], c = in[2];
  out[0] = (uint8_t)(a >> 2);
  out[1] = (uint8_t)(((a & 0x03u) << 4) | (b >> 4));
  out[2] = (uint8_t)(((b & 0x0fu) << 2) | (c >> 5));
  out[3] = (uint8_t)(c & 0x3fu);
  return 4;
}
""", mut_ll)

    flags = ["--out-param", "1", "--out-bytes", "4"]
    check_pair(a_ll, "pack3to4", b_ll, "pack3to4", 3, 4, flags, expect_eq=True)
    check_pair(a_ll, "pack3to4", mut_ll, "pack3to4", 3, 4, flags, expect_eq=False)


def test_clang_checked_add_conditional_write(td):
    """Conditional output write with range(i32 0, 2) return attribute under --out-init zero."""
    a_ll = os.path.join(td, "cadd_a.ll")
    b_ll = os.path.join(td, "cadd_b.ll")
    mut_ll = os.path.join(td, "cadd_mut.ll")

    compile_c_to_ll("""
#include <stdint.h>
int checked_add_u64(uint64_t a, uint64_t b, uint64_t *out) {
  uint64_t s = a + b;
  if (s < a) return 0;
  *out = s;
  return 1;
}
""", a_ll)

    compile_c_to_ll("""
#include <stdint.h>
int checked_add_u64(uint64_t a, uint64_t b, uint64_t *out) {
  if (a > UINT64_MAX - b) return 0;
  *out = a + b;
  return 1;
}
""", b_ll)

    # Mutant: conditionally writes *out on a specific overflow case (clang does not infer initializes).
    compile_c_to_ll("""
#include <stdint.h>
int checked_add_u64(uint64_t a, uint64_t b, uint64_t *out) {
  uint64_t s = a + b;
  if (s < a) {
    if (a == 1) *out = 1;
    return 0;
  }
  *out = s;
  return 1;
}
""", mut_ll)

    flags = ["--out-param", "2", "--out-bytes", "8", "--out-init", "zero"]
    check_pair(a_ll, "checked_add_u64", b_ll, "checked_add_u64", 0, 6, flags, expect_eq=True)
    check_pair(a_ll, "checked_add_u64", mut_ll, "checked_add_u64", 0, 6, flags, expect_eq=False)

    # Under --out-init symbolic, prove *out is preserved for ALL 2^64 initial values on overflow,
    # and catch a mutant that zeroes *out on overflow (which --out-init zero would miss!).
    mut_zero_ll = os.path.join(td, "cadd_mut_zero.ll")
    compile_c_to_ll("""
#include <stdint.h>
int checked_add_u64(uint64_t a, uint64_t b, uint64_t *out) {
  uint64_t s = a + b;
  if (s < a) {
    if (a == 1) *out = 0;
    return 0;
  }
  *out = s;
  return 1;
}
""", mut_zero_ll)
    sym_flags = ["--out-param", "2", "--out-bytes", "8", "--out-init", "symbolic"]
    check_pair(a_ll, "checked_add_u64", b_ll, "checked_add_u64", 0, 6, sym_flags, expect_eq=True)
    check_pair(a_ll, "checked_add_u64", mut_zero_ll, "checked_add_u64", 0, 6, sym_flags, expect_eq=False)


def test_multichunk_and_rmw_and_ub(td):
    """Non-power-of-two size (5 bytes = 4+1 chunks), read-modify-write, OOB store, misaligned store."""
    a_ll = os.path.join(td, "five_a.ll")
    b_ll = os.path.join(td, "five_b.ll")
    write_ll(a_ll, """
define void @write5(i32 %x, i8 %y, ptr %out) {
  store i32 %x, ptr %out, align 1
  %p4 = getelementptr inbounds i8, ptr %out, i64 4
  store i8 %y, ptr %p4, align 1
  ret void
}
""")
    write_ll(b_ll, """
define void @write5(i32 %x, i8 %y, ptr %out) {
  %p4 = getelementptr inbounds i8, ptr %out, i64 4
  store i8 %y, ptr %p4, align 1
  %b0 = trunc i32 %x to i8
  store i8 %b0, ptr %out, align 1
  %s1 = lshr i32 %x, 8
  %b1 = trunc i32 %s1 to i8
  %p1 = getelementptr inbounds i8, ptr %out, i64 1
  store i8 %b1, ptr %p1, align 1
  %s2 = lshr i32 %x, 16
  %b2 = trunc i32 %s2 to i8
  %p2 = getelementptr inbounds i8, ptr %out, i64 2
  store i8 %b2, ptr %p2, align 1
  %s3 = lshr i32 %x, 24
  %b3 = trunc i32 %s3 to i8
  %p3 = getelementptr inbounds i8, ptr %out, i64 3
  store i8 %b3, ptr %p3, align 1
  ret void
}
""")
    check_pair(a_ll, "write5", b_ll, "write5", 0, 4, ["--out-param", "2", "--out-bytes", "5"], expect_eq=True)

    # Read-modify-write on %out under --out-init zero
    rmw_a = os.path.join(td, "rmw_a.ll")
    rmw_b = os.path.join(td, "rmw_b.ll")
    write_ll(rmw_a, """
define i8 @rmw(i8 %x, ptr %out) {
  %old = load i8, ptr %out, align 1
  %n = add i8 %old, %x
  store i8 %n, ptr %out, align 1
  ret i8 %n
}
""")
    write_ll(rmw_b, """
define i8 @rmw(i8 %x, ptr %out) {
  store i8 %x, ptr %out, align 1
  ret i8 %x
}
""")
    check_pair(rmw_a, "rmw", rmw_b, "rmw", 0, 4, ["--out-param", "1", "--out-bytes", "1", "--out-init", "zero"], expect_eq=True)

    # Out-of-bounds store (offset 4 on 4-byte buffer -> Undefined)
    oob = os.path.join(td, "oob.ll")
    write_ll(oob, """
define void @oob(i8 %x, ptr %out) {
  store i32 0, ptr %out, align 1
  %p = getelementptr i8, ptr %out, i64 4
  store i8 %x, ptr %p, align 1
  ret void
}
""")
    check_pair(oob, "oob", oob, "oob", 0, 4, ["--out-param", "1", "--out-bytes", "4"], expect_eq=False)

    # Misaligned store (align 4 at offset 1 -> Undefined)
    mis = os.path.join(td, "mis.ll")
    write_ll(mis, """
define void @mis(i32 %x, ptr %out) {
  store i64 0, ptr %out, align 1
  %p = getelementptr i8, ptr %out, i64 1
  store i32 %x, ptr %p, align 4
  ret void
}
""")
    check_pair(mis, "mis", mis, "mis", 0, 4, ["--out-param", "1", "--out-bytes", "8"], expect_eq=False)


def test_sound_rejections(td):
    """Reject contradictory attributes and invalid CLI combinations."""
    ro = os.path.join(td, "ro.ll")
    write_ll(ro, """
define void @f(ptr %out) memory(argmem: read) {
  store i8 1, ptr %out, align 1
  ret void
}
""")
    expect_reject(["tokens", "--fn", ro, "f", "--out-param", "0", "--out-bytes", "1"], "forbids argument-memory writes")

    wo = os.path.join(td, "wo.ll")
    write_ll(wo, """
define i8 @f(ptr writeonly %out) {
  store i8 1, ptr %out, align 1
  %v = load i8, ptr %out, align 1
  ret i8 %v
}
""")
    expect_reject(["tokens", "--fn", wo, "f", "--out-param", "0", "--out-bytes", "1"], "load from a writeonly output parameter")

    ro_param = os.path.join(td, "ro_param.ll")
    write_ll(ro_param, """
define void @f(ptr readonly %out) {
  store i8 1, ptr %out, align 1
  ret void
}
""")
    expect_reject(["tokens", "--fn", ro_param, "f", "--out-param", "0", "--out-bytes", "1"],
                  "store to a readonly output parameter")

    ro_gep = os.path.join(td, "ro_gep.ll")
    write_ll(ro_gep, """
define void @f(ptr readonly %out) {
  %p = getelementptr inbounds i8, ptr %out, i64 1
  store i8 1, ptr %p, align 1
  ret void
}
""")
    expect_reject(["tokens", "--fn", ro_gep, "f", "--out-param", "0", "--out-bytes", "2"],
                  "store to a readonly output parameter")

    init_over = os.path.join(td, "init_over.ll")
    write_ll(init_over, """
define void @f(ptr initializes((0, 8)) %out) {
  store i32 0, ptr %out, align 1
  ret void
}
""")
    expect_reject(["tokens", "--fn", init_over, "f", "--out-param", "0", "--out-bytes", "4"], "exceeds --out-bytes")
    expect_reject(["tokens", "--fn", init_over, "f", "--out-param", "0", "--out-bytes", "8", "--out-init", "zero"],
                  "initializes() attribute is only supported with --out-init poison")
    expect_reject(["tokens", "--fn", init_over, "f", "--out-param", "0", "--out-bytes", "8", "--out-init", "symbolic"],
                  "initializes() attribute is only supported with --out-init poison")

    nonptr = os.path.join(td, "nonptr.ll")
    write_ll(nonptr, """
define i8 @f(i32 %x, ptr %out) {
  store i8 1, ptr %out, align 1
  ret i8 0
}
""")
    expect_reject(["tokens", "--fn", nonptr, "f", "--out-param", "0", "--out-bytes", "1"], "must be a pointer parameter")
    expect_reject(["tokens", "--fn", nonptr, "f", "--out-param", "5", "--out-bytes", "1"], "out of range")
    expect_reject(["tokens", "--fn", nonptr, "f", "--out-param", "1"], "must be given together")
    expect_reject(["tokens", "--fn", nonptr, "f", "--fn", nonptr, "f"], "duplicate --fn")

    # check-pair.sh must refuse unknown extra flags such as --fn override.
    r = run([CHECK_PAIR, nonptr, "f", nonptr, "f", "0", "4", "--fn", nonptr, "f"])
    assert r.returncode == 4 and "unknown option" in r.stderr, (
        f"expected rc=4 for --fn override in check-pair.sh, got rc={r.returncode} err={r.stderr!r}"
    )


def main():
    with tempfile.TemporaryDirectory(prefix="pequiv-outbuf-") as td:
        test_clang_encode_u32_le(td)
        test_clang_in_and_out_buffer(td)
        test_clang_checked_add_conditional_write(td)
        test_multichunk_and_rmw_and_ub(td)
        test_sound_rejections(td)
    print("outbuf: all tests passed")


if __name__ == "__main__":
    main()
