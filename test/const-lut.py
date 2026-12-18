#!/usr/bin/env python3
"""Tests for constant global array [N x i8] GEP lookup (SMT & checked paths)."""

import csv
import os
import subprocess
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PEQUIV = os.environ.get("PEQUIV", os.path.join(ROOT, "build", "pequiv"))
CHECK_SMT = os.path.join(ROOT, "scripts", "pequiv-check")
CHECK_PAIR = os.path.join(ROOT, "tools", "check-pair.sh")
PAIR_CHECKER = os.path.join(ROOT, "build", "pair-checker")
PICT_TSV = os.path.join(ROOT, "verification", "pict", "const_lut.tsv")
CLANG = os.environ.get("PEQUIV_CC", "/usr/bin/clang")
DL = 'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n\n'
HAS_CHECKER = os.path.isfile(PAIR_CHECKER) and os.access(PAIR_CHECKER, os.X_OK)
REQUIRE_CHECKER = os.environ.get("PEQUIV_REQUIRE_CHECKER") == "1"

SIZES = {"n4": 4, "n64": 64, "n100": 100, "n256": 256}


def run(cmd, **kwargs):
    env = os.environ.copy()
    env["PEQUIV"] = PEQUIV
    return subprocess.run(cmd, capture_output=True, text=True, env=env, **kwargs)


def write_ll(path, body):
    with open(path, "w", encoding="utf-8") as f:
        f.write(DL + body)


def bucket_table(n, zero=False):
    if zero:
        return [0] * n
    out = []
    for i in range(n):
        if i == 0:
            out.append(0)
        elif i == 1:
            out.append(1)
        elif i == 2:
            out.append(2)
        elif i == 3:
            out.append(4)
        elif i < 8:
            out.append(8)
        elif i < 16:
            out.append(16)
        elif i < 32:
            out.append(32)
        elif i < 128:
            out.append(64)
        else:
            out.append(128)
    return out


def format_global(init_kind, table):
    n = len(table)
    if init_kind == "zeroinit":
        return f"@lut = internal unnamed_addr constant [{n} x i8] zeroinitializer, align 1\n\n"
    if init_kind == "cstring":
        esc = "".join(f"\\{b:02X}" for b in table)
        return f'@lut = internal unnamed_addr constant [{n} x i8] c"{esc}", align 1\n\n'
    if init_kind == "array_lit":
        # Include signed representation for >= 128 to exercise negative i8 parsing too.
        items = ", ".join(f"i8 {b - 256 if b >= 128 else b}" for b in table)
        return f"@lut = private unnamed_addr constant [{n} x i8] [{items}], align 1\n\n"
    if init_kind == "packed_zero_tail":
        # bucket_table always has table[0] == 0, so split into [1 x i8] zeroinitializer + [n-1 x i8] c"...".
        assert table[0] == 0 and n >= 2
        esc = "".join(f"\\{b:02X}" for b in table[1:])
        return (
            f"@lut = internal unnamed_addr constant <{{ [1 x i8], [{n - 1} x i8] }}> "
            f'<{{ [1 x i8] zeroinitializer, [{n - 1} x i8] c"{esc}" }}>, align 1\n\n'
        )
    if init_kind == "packed_mixed":
        # Exercise zeroinitializer, scalar i8, array literal [i8 ...], and c"..." in one packed struct.
        assert table[0] == 0 and n >= 4
        b1 = table[1] - 256 if table[1] >= 128 else table[1]
        b2 = table[2] - 256 if table[2] >= 128 else table[2]
        esc = "".join(f"\\{b:02X}" for b in table[3:])
        return (
            f"@lut = private unnamed_addr constant <{{ [1 x i8], i8, [1 x i8], [{n - 3} x i8] }}> "
            f'<{{ [1 x i8] zeroinitializer, i8 {b1}, [1 x i8] [i8 {b2}], [{n - 3} x i8] c"{esc}" }}>, align 1\n\n'
        )
    raise ValueError(init_kind)


def bucket_ref_ir(idx_expr, zero=False, mutated=False):
    if zero:
        val = "1" if mutated else "0"
        return f"  ret i8 {val}\n"
    # Branchless select chain matching bucket_table(i) for i in 0..255
    last_val = "127" if mutated else "128"
    return (
        f"  %c0 = icmp eq i8 {idx_expr}, 0\n"
        f"  %c1 = icmp eq i8 {idx_expr}, 1\n"
        f"  %c2 = icmp eq i8 {idx_expr}, 2\n"
        f"  %c3 = icmp eq i8 {idx_expr}, 3\n"
        f"  %c4 = icmp ult i8 {idx_expr}, 8\n"
        f"  %c5 = icmp ult i8 {idx_expr}, 16\n"
        f"  %c6 = icmp ult i8 {idx_expr}, 32\n"
        f"  %c7 = icmp ult i8 {idx_expr}, 128\n"
        f"  %s7 = select i1 %c7, i8 64, i8 {last_val}\n"
        f"  %s6 = select i1 %c6, i8 32, i8 %s7\n"
        f"  %s5 = select i1 %c5, i8 16, i8 %s6\n"
        f"  %s4 = select i1 %c4, i8 8, i8 %s5\n"
        f"  %s3 = select i1 %c3, i8 4, i8 %s4\n"
        f"  %s2 = select i1 %c2, i8 2, i8 %s3\n"
        f"  %s1 = select i1 %c1, i8 1, i8 %s2\n"
        f"  %s0 = select i1 %c0, i8 0, i8 %s1\n"
        f"  ret i8 %s0\n"
    )


def test_pict_matrix(td):
    with open(PICT_TSV, encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    assert len(rows) >= 15
    for i, row in enumerate(rows):
        init_kind = row["INIT_KIND"]
        n = SIZES[row["SIZE"]]
        idx_kind = row["INDEX_KIND"]
        mode = row["MODE"]
        mutated = row["REL"] == "mutated"
        zero = init_kind == "zeroinit"
        table = bucket_table(n, zero=zero)
        gdef = format_global(init_kind, table)

        a_ll = os.path.join(td, f"lut_{i}_a.ll")
        b_ll = os.path.join(td, f"lut_{i}_b.ll")

        if idx_kind == "const_idx":
            cidx = n - 1
            ll_a = gdef + (
                f"define i8 @f(ptr %_p, i8 %x) {{\n"
                f"  %g = getelementptr inbounds nuw [{n} x i8], ptr @lut, i64 0, i64 {cidx}\n"
                f"  %v = load i8, ptr %g, align 1\n"
                f"  ret i8 %v\n"
                f"}}\n"
            )
            exp = (table[cidx] ^ 1) if mutated else table[cidx]
            ll_b = f"define i8 @f(ptr %_p, i8 %x) {{\n  ret i8 {exp}\n}}\n"
        elif idx_kind == "var_i8_zext64":
            assert n == 256
            ll_a = gdef + (
                f"define i8 @f(ptr %_p, i8 %x) {{\n"
                f"  %z = zext i8 %x to i64\n"
                f"  %g = getelementptr inbounds nuw [{n} x i8], ptr @lut, i64 0, i64 %z\n"
                f"  %v = load i8, ptr %g, align 1\n"
                f"  ret i8 %v\n"
                f"}}\n"
            )
            ll_b = f"define i8 @f(ptr %_p, i8 %x) {{\n{bucket_ref_ir('%x', zero=zero, mutated=mutated)}}}\n"
        elif idx_kind == "var_i64_masked":
            # Mask %x into [0, n-1] via urem or bitmask.
            mask = n - 1 if (n & (n - 1)) == 0 else 63
            ll_a = gdef + (
                f"define i8 @f(ptr %_p, i8 %x) {{\n"
                f"  %m = and i8 %x, {mask}\n"
                f"  %z = zext i8 %m to i64\n"
                f"  %g = getelementptr inbounds nuw [{n} x i8], ptr @lut, i64 0, i64 %z\n"
                f"  %v = load i8, ptr %g, align 1\n"
                f"  ret i8 %v\n"
                f"}}\n"
            )
            ll_b = (
                f"define i8 @f(ptr %_p, i8 %x) {{\n"
                f"  %m = and i8 %x, {mask}\n"
                + (
                    f"  ret i8 {1 if mutated else 0}\n"
                    if zero
                    else (
                        bucket_ref_ir("%m", zero=False, mutated=False).replace(
                            "ret i8 %s0",
                            "  %rm = xor i8 %s0, 1\n  ret i8 %rm" if mutated else "  ret i8 %s0",
                        )
                    )
                )
                + "}\n"
            )
        else:
            # oob_var: unguarded i8 -> zext i64 into table of size < 256 (or i8 direct -> negative UB for n=256).
            if n < 256:
                ll_a = gdef + (
                    f"define i8 @f(ptr %_p, i8 %x) {{\n"
                    f"  %z = zext i8 %x to i64\n"
                    f"  %g = getelementptr inbounds [{n} x i8], ptr @lut, i64 0, i64 %z\n"
                    f"  %v = load i8, ptr %g, align 1\n"
                    f"  ret i8 %v\n"
                    f"}}\n"
                )
            else:
                # Direct i8 index: signed -128..-1 is OOB!
                ll_a = gdef + (
                    f"define i8 @f(ptr %_p, i8 %x) {{\n"
                    f"  %g = getelementptr inbounds [{n} x i8], ptr @lut, i64 0, i8 %x\n"
                    f"  %v = load i8, ptr %g, align 1\n"
                    f"  ret i8 %v\n"
                    f"}}\n"
                )
            ll_b = "define i8 @f(ptr %_p, i8 %x) {\n  ret i8 0\n}\n"

        write_ll(a_ll, ll_a)
        write_ll(b_ll, ll_b)

        if idx_kind == "oob_var":
            if mode == "smt" or not HAS_CHECKER:
                r = run([CHECK_SMT, "--a", a_ll, "f", "--b", b_ll, "f", "--bytes", "1"])
                assert r.returncode == 1 and "verdict: UndefinedA" in r.stdout, f"oob smt row {i}: {r.stdout} {r.stderr}"
            else:
                r = run([CHECK_PAIR, a_ll, "f", b_ll, "f", "1", "8"])
                assert r.returncode == 1 and "NotEqual (replayed)" in r.stdout, f"oob checked row {i}: {r.stdout} {r.stderr}"
        else:
            if mode == "smt" or not HAS_CHECKER:
                r = run([CHECK_SMT, "--a", a_ll, "f", "--b", b_ll, "f", "--bytes", "1"])
                if mutated:
                    assert r.returncode == 1 and "verdict: NotEqual" in r.stdout, f"ne smt row {i}: {r.stdout} {r.stderr}"
                else:
                    assert r.returncode == 0 and "verdict: OracleEqual" in r.stdout, f"eq smt row {i}: {r.stdout} {r.stderr}"
            else:
                r = run([CHECK_PAIR, a_ll, "f", b_ll, "f", "1", "8"])
                if mutated:
                    assert r.returncode == 1 and "NotEqual (replayed)" in r.stdout, f"ne chk row {i}: {r.stdout} {r.stderr}"
                else:
                    assert r.returncode == 0 and "Equal (checked)" in r.stdout, f"eq chk row {i}: {r.stdout} {r.stderr}"
    print(f"PASS pict_matrix ({len(rows)} rows)")


def test_real_clang_lut256(td):
    lut_ll = os.path.join(td, "lut_c.ll")
    spec_ll = os.path.join(td, "spec_c.ll")
    mut_ll = os.path.join(td, "mut_c.ll")
    lut_c = """
#include <stdint.h>
uint8_t entry_bucket_bit(uint8_t count) {
  static const uint8_t lut[256] = {
    0, 1, 2, 4, 8, 8, 8, 8, 16, 16, 16, 16, 16, 16, 16, 16,
    [16 ... 31] = 32, [32 ... 127] = 64, [128 ... 255] = 128
  };
  return lut[count];
}
"""
    spec_c = """
#include <stdint.h>
uint8_t entry_bucket_bit(uint8_t count) {
  if (count == 0) return 0;
  if (count == 1) return 1;
  if (count == 2) return 2;
  if (count == 3) return 4;
  if (count < 8) return 8;
  if (count < 16) return 16;
  if (count < 32) return 32;
  if (count < 128) return 64;
  return 128;
}
"""
    mut_c = spec_c.replace("if (count < 32) return 32;", "if (count <= 32) return 32;")
    for src, out in ((lut_c, lut_ll), (spec_c, spec_ll), (mut_c, mut_ll)):
        r = run([CLANG, "-O2", "-fno-strict-aliasing", "-S", "-emit-llvm", "-x", "c", "-", "-o", out], input=src)
        assert r.returncode == 0, f"clang failed: {r.stderr}"
    assert "[256 x i8]" in open(lut_ll).read()
    rt = run([PEQUIV, "tokens", "--fn", lut_ll, "entry_bucket_bit"])
    assert rt.returncode == 0, f"clang lut tokens fail: {rt.stderr}"
    if HAS_CHECKER or REQUIRE_CHECKER:
        rc = run([CHECK_PAIR, lut_ll, "entry_bucket_bit", spec_ll, "entry_bucket_bit", "0", "16"])
        assert rc.returncode == 0 and "Equal (checked)" in rc.stdout, f"clang lut checked fail: {rc.stdout} {rc.stderr}"
        rm = run([CHECK_PAIR, lut_ll, "entry_bucket_bit", mut_ll, "entry_bucket_bit", "0", "16"])
        assert rm.returncode == 1 and "NotEqual (replayed)" in rm.stdout, f"clang lut mut fail: {rm.stdout} {rm.stderr}"
    print("PASS real_clang_lut256")


def test_real_clang_lut256_zero_tail(td):
    """Real Clang -O2 256-byte LUT with zero tail (emitted as packed struct <{ [123 x i8], [133 x i8] }>)."""
    lut_ll = os.path.join(td, "id_lut.ll")
    spec_ll = os.path.join(td, "id_spec.ll")
    mut_ll = os.path.join(td, "id_mut.ll")
    lut_c = """
#include <stdbool.h>
#include <stdint.h>
static const uint8_t tmt_id_lut[256] = {
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0, 2,2,2,2,2,2,2,2,2,2,0,0,0,0,0,0,
  0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3, 3,3,3,3,3,3,3,3,3,3,3,0,0,0,0,3,
  0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3, 3,3,3,3,3,3,3,3,3,3,3,0,0,0,0,0,
};
bool ident_start(uint8_t ch) { return (tmt_id_lut[ch] & 1U) != 0U; }
bool ident_continue(uint8_t ch) { return (tmt_id_lut[ch] & 2U) != 0U; }
"""
    spec_c = """
#include <stdbool.h>
#include <stdint.h>
bool ident_start(uint8_t ch) {
  return (ch >= 'A' && ch <= 'Z') || (ch >= 'a' && ch <= 'z') || ch == '_' || ch == '$';
}
bool ident_continue(uint8_t ch) {
  return (ch >= 'A' && ch <= 'Z') || (ch >= 'a' && ch <= 'z') || (ch >= '0' && ch <= '9') || ch == '_' || ch == '$';
}
"""
    mut_c = spec_c.replace("ch == '$'", "ch == '@'")
    for src, out in ((lut_c, lut_ll), (spec_c, spec_ll), (mut_c, mut_ll)):
        r = run([CLANG, "-O2", "-fno-strict-aliasing", "-S", "-emit-llvm", "-x", "c", "-", "-o", out], input=src)
        assert r.returncode == 0, f"clang failed: {r.stderr}"
    ir_text = open(lut_ll).read()
    assert "<{ [" in ir_text and "zeroinitializer }>" in ir_text, f"expected packed struct zero tail in IR:\n{ir_text}"
    for fn in ("ident_start", "ident_continue"):
        rt = run([PEQUIV, "tokens", "--fn", lut_ll, fn])
        assert rt.returncode == 0, f"tokens {fn}: {rt.stderr}"
        if HAS_CHECKER or REQUIRE_CHECKER:
            rc = run([CHECK_PAIR, lut_ll, fn, spec_ll, fn, "0", "16"])
            assert rc.returncode == 0 and "Equal (checked)" in rc.stdout, f"chk {fn}: {rc.stdout} {rc.stderr}"
            rm = run([CHECK_PAIR, lut_ll, fn, mut_ll, fn, "0", "16"])
            assert rm.returncode == 1 and "NotEqual (replayed)" in rm.stdout, f"chk mut {fn}: {rm.stdout} {rm.stderr}"
    print("PASS real_clang_lut256_zero_tail")


def test_packed_struct_zeroinitializer(td):
    a_ll = os.path.join(td, "ps_zero_a.ll")
    b_ll = os.path.join(td, "ps_zero_b.ll")
    write_ll(a_ll, """
@lut = internal unnamed_addr constant <{ [2 x i8], i8, [1 x i8] }> zeroinitializer, align 1
define i8 @f(ptr %_p, i8 %x) {
  %m = and i8 %x, 3
  %z = zext i8 %m to i64
  %g = getelementptr inbounds nuw [4 x i8], ptr @lut, i64 0, i64 %z
  %v = load i8, ptr %g, align 1
  ret i8 %v
}
""")
    write_ll(b_ll, "define i8 @f(ptr %_p, i8 %x) {\n  ret i8 0\n}\n")
    r = run([CHECK_SMT, "--a", a_ll, "f", "--b", b_ll, "f", "--bytes", "1"])
    assert r.returncode == 0 and "verdict: OracleEqual" in r.stdout, f"ps zeroinit: {r.stdout} {r.stderr}"
    print("PASS packed_struct_zeroinitializer")


def test_rejections(td):
    cases = [
        ("mutable_global", """
@mut_arr = internal global [4 x i8] zeroinitializer, align 1
define i8 @f(ptr %_p, i8 %x) {
  %g = getelementptr inbounds [4 x i8], ptr @mut_arr, i64 0, i64 0
  %v = load i8, ptr %g, align 1
  ret i8 %v
}
"""),
        ("weak_linkage", """
@weak_lut = weak constant [4 x i8] [i8 1, i8 2, i8 3, i8 4], align 1
define i8 @f(ptr %_p, i8 %x) {
  %g = getelementptr inbounds [4 x i8], ptr @weak_lut, i64 0, i64 0
  %v = load i8, ptr %g, align 1
  ret i8 %v
}
"""),
        ("external_linkage", """
@ext_lut = constant [4 x i8] [i8 1, i8 2, i8 3, i8 4], align 1
define i8 @f(ptr %_p, i8 %x) {
  %g = getelementptr inbounds [4 x i8], ptr @ext_lut, i64 0, i64 0
  %v = load i8, ptr %g, align 1
  ret i8 %v
}
"""),
        ("dso_preemptable_linkage", """
@pre_lut = internal dso_preemptable constant [4 x i8] [i8 1, i8 2, i8 3, i8 4], align 1
define i8 @f(ptr %_p, i8 %x) {
  %g = getelementptr inbounds [4 x i8], ptr @pre_lut, i64 0, i64 0
  %v = load i8, ptr %g, align 1
  ret i8 %v
}
"""),
        ("unknown_global", """
define i8 @f(ptr %_p, i8 %x) {
  %g = getelementptr inbounds [4 x i8], ptr @missing, i64 0, i64 0
  %v = load i8, ptr %g, align 1
  ret i8 %v
}
"""),
        ("length_mismatch", """
@lut = internal constant [4 x i8] zeroinitializer, align 1
define i8 @f(ptr %_p, i8 %x) {
  %g = getelementptr inbounds [8 x i8], ptr @lut, i64 0, i64 0
  %v = load i8, ptr %g, align 1
  ret i8 %v
}
"""),
        ("align_gt_1", """
@lut = internal constant [4 x i8] zeroinitializer, align 1
define i8 @f(ptr %_p, i8 %x) {
  %g = getelementptr inbounds [4 x i8], ptr @lut, i64 0, i64 0
  %v = load i8, ptr %g, align 2
  ret i8 %v
}
"""),
        ("non_i8_load", """
@lut = internal constant [4 x i8] zeroinitializer, align 1
define i16 @f(ptr %_p, i8 %x) {
  %g = getelementptr inbounds [4 x i8], ptr @lut, i64 0, i64 0
  %v = load i16, ptr %g, align 1
  ret i16 %v
}
"""),
        ("redefined_as_global", """
@dup_lut = internal constant [1 x i8] c"A", align 1
@dup_lut = internal global [1 x i8] c"B", align 1
define i8 @f(ptr %_p, i8 %x) {
  %v = load i8, ptr @dup_lut, align 1
  ret i8 %v
}
"""),
        ("oversized_300", """
@lut = internal constant [300 x i8] zeroinitializer, align 1
define i8 @f(ptr %_p, i8 %x) {
  %g = getelementptr inbounds [300 x i8], ptr @lut, i64 0, i64 0
  %v = load i8, ptr %g, align 1
  ret i8 %v
}
"""),
        ("unpacked_struct", """
@lut = internal constant { [2 x i8], [2 x i8] } { [2 x i8] zeroinitializer, [2 x i8] zeroinitializer }, align 1
define i8 @f(ptr %_p, i8 %x) {
  %g = getelementptr inbounds [4 x i8], ptr @lut, i64 0, i64 0
  %v = load i8, ptr %g, align 1
  ret i8 %v
}
"""),
        ("packed_struct_i16_field", """
@lut = internal constant <{ [2 x i8], i16 }> <{ [2 x i8] zeroinitializer, i16 0 }>, align 1
define i8 @f(ptr %_p, i8 %x) {
  %g = getelementptr inbounds [4 x i8], ptr @lut, i64 0, i64 0
  %v = load i8, ptr %g, align 1
  ret i8 %v
}
"""),
        ("packed_struct_len_mismatch", """
@lut = internal constant <{ [2 x i8], [2 x i8] }> <{ [3 x i8] zeroinitializer, [1 x i8] zeroinitializer }>, align 1
define i8 @f(ptr %_p, i8 %x) {
  %g = getelementptr inbounds [4 x i8], ptr @lut, i64 0, i64 0
  %v = load i8, ptr %g, align 1
  ret i8 %v
}
"""),
        ("packed_struct_count_mismatch", """
@lut = internal constant <{ [2 x i8], [2 x i8] }> <{ [2 x i8] zeroinitializer }>, align 1
define i8 @f(ptr %_p, i8 %x) {
  %g = getelementptr inbounds [4 x i8], ptr @lut, i64 0, i64 0
  %v = load i8, ptr %g, align 1
  ret i8 %v
}
"""),
        ("packed_struct_oversized_257", """
@lut = internal constant <{ [128 x i8], [129 x i8] }> zeroinitializer, align 1
define i8 @f(ptr %_p, i8 %x) {
  %g = getelementptr inbounds [256 x i8], ptr @lut, i64 0, i64 0
  %v = load i8, ptr %g, align 1
  ret i8 %v
}
"""),
    ]
    for name, body in cases:
        ll = os.path.join(td, f"rej_{name}.ll")
        write_ll(ll, body)
        r = run([PEQUIV, "emit", "--a", ll, "f", "--b", ll, "f", "--bytes", "1"])
        assert r.returncode == 2, f"expected rc=2 for {name}, got rc={r.returncode}: {r.stdout} {r.stderr}"
    print(f"PASS rejections ({len(cases)} cases)")


def test_multiline_metadata_string(td):
    # A multiline metadata string containing a line that looks like @table = internal constant ...
    # must NOT shadow the real @table definition below it.
    a_ll = os.path.join(td, "ml_a.ll")
    b_ll = os.path.join(td, "ml_b.ll")
    write_ll(a_ll, '''!0 = !{!"header
@table = internal constant [1 x i8] [i8 11], align 1
footer"}
@table = internal constant [1 x i8] [i8 22], align 1
define i8 @f(ptr %_p) {
  %g = getelementptr inbounds [1 x i8], ptr @table, i64 0, i64 0
  %v = load i8, ptr %g, align 1
  ret i8 %v
}
''')
    write_ll(b_ll, """
define i8 @f(ptr %_p) {
  ret i8 22
}
""")
    r = run([CHECK_SMT, "--a", a_ll, "f", "--b", b_ll, "f", "--bytes", "1"])
    assert r.returncode == 0 and "verdict: OracleEqual" in r.stdout, f"multiline meta fail: {r.stdout} {r.stderr}"
    print("PASS multiline_metadata_string")


def main():
    with tempfile.TemporaryDirectory() as td:
        test_pict_matrix(td)
        test_real_clang_lut256(td)
        test_real_clang_lut256_zero_tail(td)
        test_packed_struct_zeroinitializer(td)
        test_multiline_metadata_string(td)
        test_rejections(td)
    print("ALL const-lut tests passed")


if __name__ == "__main__":
    main()
