#!/usr/bin/env python3
"""Tests for IEEE 754 binary64 (double) support: fcmp, bitcast, constants, and fireemu-fstar f64_order_u64."""

import os
import struct
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PEQUIV = os.environ.get("PEQUIV", os.path.join(ROOT, "build", "pequiv"))
CHECK_SMT = os.path.join(ROOT, "scripts", "pequiv-check")
CHECK_PAIR = os.path.join(ROOT, "tools", "check-pair.sh")

PREDS = [
    "false", "oeq", "ogt", "oge", "olt", "ole", "one", "ord",
    "ueq", "ugt", "uge", "ult", "ule", "une", "uno", "true",
]

# Representative IEEE 754 binary64 bit patterns.
SAMPLES = [
    ("pos_zero", 0x0000000000000000),
    ("neg_zero", 0x8000000000000000),
    ("pos_sub",  0x0000000000000001),
    ("neg_sub",  0x8000000000000001),
    ("pos_one",  0x3FF0000000000000),
    ("neg_one",  0xBFF0000000000000),
    ("pos_max",  0x7FEFFFFFFFFFFFFF),
    ("neg_max",  0xFFEFFFFFFFFFFFFF),
    ("pos_inf",  0x7FF0000000000000),
    ("neg_inf",  0xFFF0000000000000),
    ("qnan",     0x7FF8000000000000),
    ("snan",     0x7FF0000000000001),
    ("neg_qnan", 0xFFF8000000000001),
]


def run(cmd, **kwargs):
    return subprocess.run(cmd, capture_output=True, text=True, **kwargs)


DL = 'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n\n'


def write_file(path, text):
    with open(path, "w", encoding="utf-8") as f:
        f.write(DL + text)


def check_smt(a_ll, b_ll, fn, expect_eq=True, bytes_n=1):
    cmd = [CHECK_SMT, "--a", a_ll, fn, "--b", b_ll, fn, "--bytes", str(bytes_n)]
    r = run(cmd)
    if expect_eq:
        assert r.returncode == 0 and "verdict: OracleEqual" in r.stdout, (
            f"expected SMT OracleEqual for {fn}: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}"
        )
    else:
        assert r.returncode == 1, (
            f"expected SMT non-equivalent for {fn}: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}"
        )


def check_checked(a_ll, b_ll, fn, expect_eq=True, bytes_n=0, fuel=4):
    cmd = [CHECK_PAIR, a_ll, fn, b_ll, fn, str(bytes_n), str(fuel)]
    r = run(cmd)
    if expect_eq:
        assert r.returncode == 0 and "Equal (checked)" in r.stdout, (
            f"expected Equal (checked) for {fn}: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}"
        )
    else:
        assert r.returncode == 1 and ("NotEqual (replayed)" in r.stdout or "Undefined" in r.stdout), (
            f"expected NotEqual/Undefined (replayed) for {fn}: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}"
        )


def expect_reject(ll_path, fn, substr):
    r = run([PEQUIV, "emit", "--a", ll_path, fn, "--b", ll_path, fn, "--bytes", "1"])
    assert r.returncode == 2, f"expected rc=2 for {fn}, got {r.returncode}: {r.stderr!r}"
    assert substr in r.stderr, f"expected {substr!r} in stderr, got {r.stderr!r}"


def native_fcmp(pred, a_bits, b_bits):
    a = struct.unpack("<d", struct.pack("<Q", a_bits))[0]
    b = struct.unpack("<d", struct.pack("<Q", b_bits))[0]
    nan = (a != a) or (b != b)
    if pred == "false":
        return 0
    if pred == "true":
        return 1
    if pred == "ord":
        return 0 if nan else 1
    if pred == "uno":
        return 1 if nan else 0
    if pred == "oeq":
        return 0 if nan else int(a == b)
    if pred == "ogt":
        return 0 if nan else int(a > b)
    if pred == "oge":
        return 0 if nan else int(a >= b)
    if pred == "olt":
        return 0 if nan else int(a < b)
    if pred == "ole":
        return 0 if nan else int(a <= b)
    if pred == "one":
        return 0 if nan else int(a != b)
    if pred == "ueq":
        return 1 if nan else int(a == b)
    if pred == "ugt":
        return 1 if nan else int(a > b)
    if pred == "uge":
        return 1 if nan else int(a >= b)
    if pred == "ult":
        return 1 if nan else int(a < b)
    if pred == "ule":
        return 1 if nan else int(a <= b)
    if pred == "une":
        return 1 if nan else int(a != b)
    raise ValueError(pred)


def test_all_16_predicates_ground_truth(td):
    """Verify all 16 fcmp predicates on concrete IEEE 754 edge pairs on both SMT and checked paths."""
    pairs = [
        ("pos_zero", "neg_zero"),
        ("neg_sub", "pos_sub"),
        ("neg_one", "pos_one"),
        ("pos_one", "pos_one"),
        ("neg_inf", "pos_inf"),
        ("pos_max", "pos_inf"),
        ("qnan", "pos_zero"),
        ("pos_one", "snan"),
        ("qnan", "neg_qnan"),
    ]
    by_name = dict(SAMPLES)
    # Build one function per predicate that packs all 9 pair comparisons into a 9-bit integer,
    # and compare against the exact IEEE 754 bitmask computed by Python/C.
    for pred in PREDS:
        expected_mask = 0
        lines = [f"define i16 @f_{pred}(ptr %_p) {{"]
        prev = "0"
        for idx, (na, nb) in enumerate(pairs):
            ba, bb = by_name[na], by_name[nb]
            bit = native_fcmp(pred, ba, bb)
            expected_mask |= (bit << idx)
            lines.append(f"  %c{idx} = fcmp {pred} double 0x{ba:016X}, 0x{bb:016X}")
            lines.append(f"  %z{idx} = zext i1 %c{idx} to i16")
            lines.append(f"  %s{idx} = shl i16 %z{idx}, {idx}")
            lines.append(f"  %a{idx} = or i16 {prev}, %s{idx}")
            prev = f"%a{idx}"
        lines.append(f"  ret i16 {prev}")
        lines.append("}")
        a_ll = os.path.join(td, f"pred_{pred}_a.ll")
        b_ll = os.path.join(td, f"pred_{pred}_b.ll")
        write_file(a_ll, "\n".join(lines) + "\n")
        write_file(b_ll, f"define i16 @f_{pred}(ptr %_p) {{\n  ret i16 {expected_mask}\n}}\n")
        check_smt(a_ll, b_ll, f"f_{pred}", expect_eq=True, bytes_n=1)
        check_checked(a_ll, b_ll, f"f_{pred}", expect_eq=True, bytes_n=1)


def test_symbolic_pred_identities(td):
    """Verify symbolic identities across all 2^128 (double, double) inputs."""
    # De Morgan: !(fcmp olt a, b) == fcmp uge a, b
    a_ll = os.path.join(td, "demorgan_a.ll")
    b_ll = os.path.join(td, "demorgan_b.ll")
    write_file(a_ll, """
define i1 @demorgan(ptr %_p, double %a, double %b) {
  %c = fcmp olt double %a, %b
  %n = xor i1 %c, true
  ret i1 %n
}
""")
    write_file(b_ll, """
define i1 @demorgan(ptr %_p, double %a, double %b) {
  %c = fcmp uge double %a, %b
  ret i1 %c
}
""")
    check_smt(a_ll, b_ll, "demorgan", expect_eq=True, bytes_n=1)
    check_checked(a_ll, b_ll, "demorgan", expect_eq=True, bytes_n=1)

    # Non-equivalence: fcmp oeq != fcmp ueq (differs on NaN)
    c_ll = os.path.join(td, "nan_diff_a.ll")
    d_ll = os.path.join(td, "nan_diff_b.ll")
    write_file(c_ll, """
define i1 @eq_cmp(ptr %_p, double %a, double %b) {
  %c = fcmp oeq double %a, %b
  ret i1 %c
}
""")
    write_file(d_ll, """
define i1 @eq_cmp(ptr %_p, double %a, double %b) {
  %c = fcmp ueq double %a, %b
  ret i1 %c
}
""")
    check_smt(c_ll, d_ll, "eq_cmp", expect_eq=False, bytes_n=1)
    check_checked(c_ll, d_ll, "eq_cmp", expect_eq=False, bytes_n=1)


def test_fireemu_f64_order_u64(td):
    """Prove fireemu-fstar's f64_order_u64 order-preserving key equivalence on SMT and F* checked paths."""
    # Reference: IEEE 754 fcmp olt / oeq guarded by !NaN (fcmp ord).
    # Implementation: bitcast double -> i64, normalize -0.0 -> +0.0, flip sign/all bits, compare with icmp ult/eq.
    ref_ll = os.path.join(td, "f64_order_ref.ll")
    impl_ll = os.path.join(td, "f64_order_impl.ll")
    mut_ll = os.path.join(td, "f64_order_mut.ll")

    write_file(ref_ll, """
define i8 @order_cmp(ptr %_p, double %a, double %b) {
  %ord = fcmp ord double %a, %b
  %lt = fcmp olt double %a, %b
  %eq = fcmp oeq double %a, %b
  %r_lt = select i1 %lt, i8 1, i8 2
  %r_ord = select i1 %eq, i8 0, i8 %r_lt
  %res = select i1 %ord, i8 %r_ord, i8 3
  ret i8 %res
}
""")

    write_file(impl_ll, """
define i8 @order_cmp(ptr %_p, double %a, double %b) {
  %ba = bitcast double %a to i64
  %bb = bitcast double %b to i64
  %abs_a = and i64 %ba, 9223372036854775807
  %abs_b = and i64 %bb, 9223372036854775807
  %nan_a = icmp ugt i64 %abs_a, 9218868437227405312
  %nan_b = icmp ugt i64 %abs_b, 9218868437227405312
  %any_nan = or i1 %nan_a, %nan_b

  %z_a = icmp eq i64 %abs_a, 0
  %ba_n = select i1 %z_a, i64 0, i64 %ba
  %s_a = ashr i64 %ba_n, 63
  %m_a = or i64 %s_a, -9223372036854775808
  %ka = xor i64 %ba_n, %m_a

  %z_b = icmp eq i64 %abs_b, 0
  %bb_n = select i1 %z_b, i64 0, i64 %bb
  %s_b = ashr i64 %bb_n, 63
  %m_b = or i64 %s_b, -9223372036854775808
  %kb = xor i64 %bb_n, %m_b

  %lt = icmp ult i64 %ka, %kb
  %eq = icmp eq i64 %ka, %kb
  %r_lt = select i1 %lt, i8 1, i8 2
  %r_ord = select i1 %eq, i8 0, i8 %r_lt
  %res = select i1 %any_nan, i8 3, i8 %r_ord
  ret i8 %res
}
""")

    # Mutant: omits -0.0 normalization (treats -0.0 < +0.0).
    write_file(mut_ll, """
define i8 @order_cmp(ptr %_p, double %a, double %b) {
  %ba = bitcast double %a to i64
  %bb = bitcast double %b to i64
  %abs_a = and i64 %ba, 9223372036854775807
  %abs_b = and i64 %bb, 9223372036854775807
  %nan_a = icmp ugt i64 %abs_a, 9218868437227405312
  %nan_b = icmp ugt i64 %abs_b, 9218868437227405312
  %any_nan = or i1 %nan_a, %nan_b

  %s_a = ashr i64 %ba, 63
  %m_a = or i64 %s_a, -9223372036854775808
  %ka = xor i64 %ba, %m_a

  %s_b = ashr i64 %bb, 63
  %m_b = or i64 %s_b, -9223372036854775808
  %kb = xor i64 %bb, %m_b

  %lt = icmp ult i64 %ka, %kb
  %eq = icmp eq i64 %ka, %kb
  %r_lt = select i1 %lt, i8 1, i8 2
  %r_ord = select i1 %eq, i8 0, i8 %r_lt
  %res = select i1 %any_nan, i8 3, i8 %r_ord
  ret i8 %res
}
""")

    check_smt(ref_ll, impl_ll, "order_cmp", expect_eq=True, bytes_n=1)
    check_checked(ref_ll, impl_ll, "order_cmp", expect_eq=True, bytes_n=1)
    check_smt(ref_ll, mut_ll, "order_cmp", expect_eq=False, bytes_n=1)
    check_checked(ref_ll, mut_ll, "order_cmp", expect_eq=False, bytes_n=1)


def test_consts_load_select_poison(td):
    """Test decimal/scientific constants, load double, select double, and poison propagation."""
    a_ll = os.path.join(td, "misc_a.ll")
    b_ll = os.path.join(td, "misc_b.ll")
    write_file(a_ll, """
define i1 @misc(ptr %p, i1 %c) {
  %x = load double, ptr %p, align 8
  %y = select i1 %c, double %x, double 1.0e+2
  %z = select i1 %c, double -0.0, double -1.5e-3
  %r = fcmp ole double %z, %y
  ret i1 %r
}
""")
    write_file(b_ll, """
define i1 @misc(ptr %p, i1 %c) {
  %x = load double, ptr %p, align 8
  %y = select i1 %c, double %x, double 0x4059000000000000
  %z = select i1 %c, double 0x8000000000000000, double 0xBF589374BC6A7EF9
  %r = fcmp ole double %z, %y
  ret i1 %r
}
""")
    check_smt(a_ll, b_ll, "misc", expect_eq=True, bytes_n=8)
    check_checked(a_ll, b_ll, "misc", expect_eq=True, bytes_n=8)

    # Poison propagation: fcmp true on a poisoned double must still be poison (not equivalent to ret i1 true).
    pa = os.path.join(td, "poi_a.ll")
    pb = os.path.join(td, "poi_b.ll")
    write_file(pa, """
define i1 @poi(ptr %_p, i64 %x) {
  %u = add nuw i64 %x, 1
  %d = bitcast i64 %u to double
  %r = fcmp true double %d, 0.0
  ret i1 %r
}
""")
    write_file(pb, """
define i1 @poi(ptr %_p, i64 %x) {
  ret i1 true
}
""")
    check_smt(pa, pb, "poi", expect_eq=False, bytes_n=1)
    check_checked(pa, pb, "poi", expect_eq=False, bytes_n=1)


def test_rejections(td):
    """Reject fast-math flags, integer ops on double, invalid constants."""
    cases = [
        ("fmf", "define i1 @f(ptr %_p, double %a, double %b) {\n  %r = fcmp fast oeq double %a, %b\n  ret i1 %r\n}\n",
         "unsupported fcmp predicate or fast-math flag"),
        ("add_f64", "define double @f(ptr %_p, double %a, double %b) {\n  %r = add double %a, %b\n  ret double %r\n}\n",
         "integer arithmetic on a non-integer type"),
        ("icmp_f64", "define i1 @f(ptr %_p, double %a, double %b) {\n  %r = icmp eq double %a, %b\n  ret i1 %r\n}\n",
         "icmp on floating-point type"),
        ("call_f64", "define double @f(ptr %_p, double %a) {\n  %r = call double @llvm.abs.i64(double %a, i1 false)\n  ret double %r\n}\n",
         "returning floating-point type"),
        ("hex_over", "define i1 @f(ptr %_p, double %a) {\n  %r = fcmp oeq double %a, 0x10000000000000000\n  ret i1 %r\n}\n",
         "invalid hex double constant"),
        ("dec_nan", "define i1 @f(ptr %_p, double %a) {\n  %r = fcmp oeq double %a, nan\n  ret i1 %r\n}\n",
         "invalid double constant"),
    ]
    for name, body, msg in cases:
        p = os.path.join(td, f"rej_{name}.ll")
        write_file(p, body)
        expect_reject(p, "f", msg)

    # Padded double datalayout (f64:128:128) must be rejected.
    padded = os.path.join(td, "padded_f64.ll")
    with open(padded, "w", encoding="utf-8") as f:
        f.write(
            'target datalayout = "e-f64:128:128-i64:64-n32:64-S128"\n\n'
            "define double @f(ptr %p) {\n"
            "  %q = getelementptr double, ptr %p, i64 1\n"
            "  %v = load double, ptr %q, align 8\n"
            "  ret double %v\n"
            "}\n"
        )
    expect_reject(padded, "f", "aligns f64 to 128 bits")

    # Escaped characters in target datalayout (e.g. f64\3A128:128) must be rejected.
    escaped_dl = os.path.join(td, "escaped_dl.ll")
    with open(escaped_dl, "w", encoding="utf-8") as f:
        f.write(
            'target datalayout = "e-f64\\3A128:128-i64:64-n32:64-S128"\n\n'
            "define double @f(ptr %p) {\n"
            "  ret double 0.0\n"
            "}\n"
        )
    expect_reject(escaped_dl, "f", "escaped characters in target datalayout")

    # Checked path must reject double vs i64 ABI signature mismatch (return and param).
    ret_d = os.path.join(td, "sig_ret_d.ll")
    ret_i = os.path.join(td, "sig_ret_i.ll")
    write_file(ret_d, "define double @f(ptr %_p) {\n  ret double 0x3FF0000000000000\n}\n")
    write_file(ret_i, "define i64 @f(ptr %_p) {\n  ret i64 4607182418800017408\n}\n")
    r = run([CHECK_PAIR, ret_d, "f", ret_i, "f", "1", "4"])
    assert r.returncode == 3 and "signature mismatch" in r.stdout, (
        f"expected checked signature mismatch for double vs i64 ret, got rc={r.returncode} out={r.stdout!r}"
    )

    arg_d = os.path.join(td, "sig_arg_d.ll")
    arg_i = os.path.join(td, "sig_arg_i.ll")
    write_file(arg_d, "define i64 @f(ptr %_p, double %x) {\n  %b = bitcast double %x to i64\n  ret i64 %b\n}\n")
    write_file(arg_i, "define i64 @f(ptr %_p, i64 %x) {\n  ret i64 %x\n}\n")
    r = run([CHECK_PAIR, arg_d, "f", arg_i, "f", "1", "4"])
    assert r.returncode == 3 and "signature mismatch" in r.stdout, (
        f"expected checked signature mismatch for double vs i64 param, got rc={r.returncode} out={r.stdout!r}"
    )


def main():
    with tempfile.TemporaryDirectory(prefix="pequiv-f64-") as td:
        test_all_16_predicates_ground_truth(td)
        test_symbolic_pred_identities(td)
        test_fireemu_f64_order_u64(td)
        test_consts_load_select_poison(td)
        test_rejections(td)
    print("f64: all tests passed")


if __name__ == "__main__":
    main()
