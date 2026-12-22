#!/usr/bin/env python3
"""Tests for calling conventions (ccc/fastcc/coldcc) and internal/private helper inlining."""

import csv
import os
import subprocess
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PEQUIV = os.environ.get("PEQUIV", os.path.join(ROOT, "build", "pequiv"))
CHECK_SMT = os.path.join(ROOT, "scripts", "pequiv-check")
CHECK_PAIR = os.path.join(ROOT, "tools", "check-pair.sh")
PAIR_CHECKER = os.path.join(ROOT, "build", "pair-checker")
PICT_TSV = os.path.join(ROOT, "verification", "pict", "internal_call.tsv")
CLANG = os.environ.get("PEQUIV_CC", "/usr/bin/clang")
DL = 'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n\n'
HAS_CHECKER = os.path.isfile(PAIR_CHECKER) and os.access(PAIR_CHECKER, os.X_OK)
REQUIRE_CHECKER = os.environ.get("PEQUIV_REQUIRE_CHECKER") == "1"


def run(cmd, **kwargs):
    env = os.environ.copy()
    env["PEQUIV"] = PEQUIV
    return subprocess.run(cmd, capture_output=True, text=True, env=env, **kwargs)


def write_ll(path, body):
    with open(path, "w", encoding="utf-8") as f:
        f.write(DL + body)


def build_pict_case(cconv, call_kind, linkage, shape):
    cc_tok = "" if cconv == "none" else f"{cconv} "
    call_prefix = {"call": "call", "tail_call": "tail call", "notail_call": "notail call"}[call_kind]
    if shape == "single_block":
        callee = (
            f"define {linkage} {cc_tok}i32 @helper(ptr noundef readonly %0) {{\n"
            f"  %2 = load i8, ptr %0, align 1\n"
            f"  %3 = zext i8 %2 to i32\n"
            f"  %4 = add nuw nsw i32 %3, 7\n"
            f"  ret i32 %4\n"
            f"}}\n"
        )
        caller = (
            f"define i32 @entry(ptr noundef readonly %0) {{\n"
            f"  %2 = {call_prefix} {cc_tok}i32 @helper(ptr noundef readonly %0)\n"
            f"  %3 = xor i32 %2, 3\n"
            f"  ret i32 %3\n"
            f"}}\n"
        )
        ref = (
            "define i32 @entry(ptr noundef readonly %0) {\n"
            "  %2 = load i8, ptr %0, align 1\n"
            "  %3 = zext i8 %2 to i32\n"
            "  %4 = add nuw nsw i32 %3, 7\n"
            "  %5 = xor i32 %4, 3\n"
            "  ret i32 %5\n"
            "}\n"
        )
        mut = ref.replace("xor i32 %4, 3", "xor i32 %4, 5")
    elif shape == "multi_block_phi":
        callee = (
            f"define {linkage} {cc_tok}i32 @helper(ptr noundef readonly %0) {{\n"
            f"  %2 = load i8, ptr %0, align 1\n"
            f"  %3 = icmp eq i8 %2, 10\n"
            f"  br i1 %3, label %hit, label %miss\n"
            f"hit:\n"
            f"  br label %done\n"
            f"miss:\n"
            f"  %4 = zext i8 %2 to i32\n"
            f"  br label %done\n"
            f"done:\n"
            f"  %5 = phi i32 [ 99, %hit ], [ %4, %miss ]\n"
            f"  ret i32 %5\n"
            f"}}\n"
        )
        caller = (
            f"define i32 @entry(ptr noundef readonly %0) {{\n"
            f"  %2 = {call_prefix} {cc_tok}i32 @helper(ptr noundef readonly %0)\n"
            f"  ret i32 %2\n"
            f"}}\n"
        )
        ref = (
            "define i32 @entry(ptr noundef readonly %0) {\n"
            "  %2 = load i8, ptr %0, align 1\n"
            "  %3 = icmp eq i8 %2, 10\n"
            "  %4 = zext i8 %2 to i32\n"
            "  %5 = select i1 %3, i32 99, i32 %4\n"
            "  ret i32 %5\n"
            "}\n"
        )
        mut = ref.replace("i32 99", "i32 98")
    elif shape == "nested_call":
        callee = (
            f"define {linkage} {cc_tok}i32 @leaf(i8 noundef %0) {{\n"
            f"  %2 = zext i8 %0 to i32\n"
            f"  %3 = shl nuw nsw i32 %2, 1\n"
            f"  ret i32 %3\n"
            f"}}\n\n"
            f"define {linkage} {cc_tok}i32 @helper(ptr noundef readonly %0) {{\n"
            f"  %2 = load i8, ptr %0, align 1\n"
            f"  %3 = {call_prefix} {cc_tok}i32 @leaf(i8 noundef %2)\n"
            f"  %4 = add nuw nsw i32 %3, 1\n"
            f"  ret i32 %4\n"
            f"}}\n"
        )
        caller = (
            f"define i32 @entry(ptr noundef readonly %0) {{\n"
            f"  %2 = {call_prefix} {cc_tok}i32 @helper(ptr noundef readonly %0)\n"
            f"  ret i32 %2\n"
            f"}}\n"
        )
        ref = (
            "define i32 @entry(ptr noundef readonly %0) {\n"
            "  %2 = load i8, ptr %0, align 1\n"
            "  %3 = zext i8 %2 to i32\n"
            "  %4 = shl nuw nsw i32 %3, 1\n"
            "  %5 = add nuw nsw i32 %4, 1\n"
            "  ret i32 %5\n"
            "}\n"
        )
        mut = ref.replace("add nuw nsw i32 %4, 1", "add nuw nsw i32 %4, 2")
    elif shape == "ret_range":
        callee = (
            f"define {linkage} {cc_tok}range(i32 0, 17) i32 @helper(ptr noundef readonly %0) {{\n"
            f"  %2 = load i8, ptr %0, align 1\n"
            f"  %3 = and i8 %2, 15\n"
            f"  %4 = zext i8 %3 to i32\n"
            f"  ret i32 %4\n"
            f"}}\n"
        )
        caller = (
            f"define i1 @entry(ptr noundef readonly %0) {{\n"
            f"  %2 = {call_prefix} {cc_tok}i32 @helper(ptr noundef readonly %0)\n"
            f"  %3 = icmp eq i32 %2, 15\n"
            f"  ret i1 %3\n"
            f"}}\n"
        )
        ref = (
            "define i1 @entry(ptr noundef readonly %0) {\n"
            "  %2 = load i8, ptr %0, align 1\n"
            "  %3 = and i8 %2, 15\n"
            "  %4 = icmp eq i8 %3, 15\n"
            "  ret i1 %4\n"
            "}\n"
        )
        mut = ref.replace("icmp eq i8 %3, 15", "icmp eq i8 %3, 14")
    else:
        raise ValueError(shape)
    return caller + "\n" + callee, ref, mut


def test_pict_matrix(td):
    with open(PICT_TSV, encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    assert len(rows) >= 15
    checked_count = 0
    for i, row in enumerate(rows):
        a_ir, b_ir, m_ir = build_pict_case(
            row["CCONV"], row["CALL_KIND"], row["LINKAGE"], row["CALLEE_SHAPE"]
        )
        a_ll = os.path.join(td, f"ic_{i}_a.ll")
        b_ll = os.path.join(td, f"ic_{i}_b.ll")
        m_ll = os.path.join(td, f"ic_{i}_m.ll")
        write_ll(a_ll, a_ir)
        write_ll(b_ll, b_ir)
        write_ll(m_ll, m_ir)

        if row["PATH"] == "checked" and (HAS_CHECKER or REQUIRE_CHECKER):
            r = run([CHECK_PAIR, a_ll, "entry", b_ll, "entry", "1", "16"])
            assert r.returncode == 0 and "Equal (checked)" in r.stdout, f"chk row {i} {row}: {r.stdout} {r.stderr}"
            rm = run([CHECK_PAIR, a_ll, "entry", m_ll, "entry", "1", "16"])
            assert rm.returncode == 1 and "NotEqual (replayed)" in rm.stdout, f"chk mut row {i}: {rm.stdout} {rm.stderr}"
            checked_count += 1
        else:
            r = run([CHECK_SMT, "--a", a_ll, "entry", "--b", b_ll, "entry", "--bytes", "1"])
            assert r.returncode == 0 and "verdict: OracleEqual" in r.stdout, f"smt row {i} {row}: {r.stdout} {r.stderr}"
            rm = run([CHECK_SMT, "--a", a_ll, "entry", "--b", m_ll, "entry", "--bytes", "1"])
            assert rm.returncode == 1 and "verdict: NotEqual" in rm.stdout, f"smt mut row {i}: {rm.stdout} {rm.stderr}"
    print(f"PASS pict_matrix ({len(rows)} rows, {checked_count} checked)")


def test_caller_phi_rewrite_and_multi_ret(td):
    """Caller block split by inlined call must rewrite successor PHI incoming labels; multi-ret callee merges via PHI."""
    a_ll = os.path.join(td, "phi_a.ll")
    b_ll = os.path.join(td, "phi_b.ll")
    write_ll(a_ll, """
define internal fastcc i32 @multi_ret(i8 %x) {
  %c = icmp eq i8 %x, 0
  br i1 %c, label %z, label %nz
z:
  ret i32 42
nz:
  %e = zext i8 %x to i32
  ret i32 %e
}

define i32 @entry(ptr readonly %p) {
  %b = load i8, ptr %p, align 1
  %hi = icmp ugt i8 %b, 100
  br i1 %hi, label %left, label %right
left:
  %r1 = tail call fastcc i32 @multi_ret(i8 %b)
  br label %join
right:
  %r2 = call fastcc i32 @multi_ret(i8 %b)
  %r3 = add i32 %r2, 1
  br label %join
join:
  %ans = phi i32 [ %r1, %left ], [ %r3, %right ]
  ret i32 %ans
}
""")
    write_ll(b_ll, """
define i32 @entry(ptr readonly %p) {
  %b = load i8, ptr %p, align 1
  %z = icmp eq i8 %b, 0
  %e = zext i8 %b to i32
  %m = select i1 %z, i32 42, i32 %e
  %hi = icmp ugt i8 %b, 100
  %m1 = add i32 %m, 1
  %ans = select i1 %hi, i32 %m, i32 %m1
  ret i32 %ans
}
""")
    r = run([CHECK_SMT, "--a", a_ll, "entry", "--b", b_ll, "entry", "--bytes", "1"])
    assert r.returncode == 0 and "verdict: OracleEqual" in r.stdout, f"phi smt: {r.stdout} {r.stderr}"
    if HAS_CHECKER or REQUIRE_CHECKER:
        rc = run([CHECK_PAIR, a_ll, "entry", b_ll, "entry", "1", "32"])
        assert rc.returncode == 0 and "Equal (checked)" in rc.stdout, f"phi chk: {rc.stdout} {rc.stderr}"
    print("PASS caller_phi_rewrite_and_multi_ret")


def test_ub_contracts(td):
    """Verify noundef arg and callee ret_range UB/poison semantics are preserved across inlining."""
    # 1. Passing a poison integer to a noundef parameter must be UB even if callee ignores the parameter.
    a1 = os.path.join(td, "ub_arg_a.ll")
    b1 = os.path.join(td, "ub_arg_b.ll")
    write_ll(a1, """
define internal fastcc i32 @ignore(i32 noundef %x) {
  ret i32 0
}
define i32 @entry(ptr readonly %p) {
  %b = load i8, ptr %p, align 1
  %z = zext i8 %b to i32
  %p1 = add nuw i32 %z, -1
  %r = call fastcc i32 @ignore(i32 %p1)
  ret i32 %r
}
""")
    write_ll(b1, "define i32 @entry(ptr readonly %p) {\n  ret i32 0\n}\n")
    r1 = run([CHECK_SMT, "--a", a1, "entry", "--b", b1, "entry", "--bytes", "1"])
    assert r1.returncode == 1 and "verdict: UndefinedA" in r1.stdout, f"ub arg noundef: {r1.stdout} {r1.stderr}"

    # 2. Callee ret_range violation produces poison (which becomes UB at caller ret).
    a2 = os.path.join(td, "ub_range_a.ll")
    write_ll(a2, """
define internal fastcc range(i32 0, 10) i32 @bad_range(ptr readonly %p) {
  %b = load i8, ptr %p, align 1
  %z = zext i8 %b to i32
  ret i32 %z
}
define i32 @entry(ptr readonly %p) {
  %r = tail call fastcc i32 @bad_range(ptr readonly %p)
  ret i32 %r
}
""")
    r2 = run([CHECK_SMT, "--a", a2, "entry", "--b", b1, "entry", "--bytes", "1"])
    assert r2.returncode == 1 and "verdict: UndefinedA" in r2.stdout, f"ub ret_range: {r2.stdout} {r2.stderr}"
    print("PASS ub_contracts")


def test_real_clang_fastcc_e2e(td):
    """Real Clang -O2 where static helper is outlined as `define internal fastcc` and called via `tail call fastcc`."""
    c_src = """
#include <stdbool.h>
#include <stdint.h>

static __attribute__((noinline)) unsigned ascii_line_count_helper(const uint8_t *s) {
  for (unsigned i = 0; i < 16; i++) {
    uint8_t c = s[i];
    if (c >= 0x80 || c == '\\n' || c == '\\r') return i;
  }
  return 16;
}

bool ascii_line_run(const uint8_t *s) {
  return ascii_line_count_helper(s) == 16;
}
"""
    spec_src = """
#include <stdbool.h>
#include <stdint.h>

bool ascii_line_run(const uint8_t *s) {
  for (unsigned i = 0; i < 16; i++) {
    uint8_t c = s[i];
    if (c >= 0x80 || c == '\\n' || c == '\\r') return false;
  }
  return true;
}
"""
    mut_src = spec_src.replace("c == '\\r'", "c == '\\t'")
    a_ll = os.path.join(td, "fastcc_a.ll")
    b_ll = os.path.join(td, "fastcc_b.ll")
    m_ll = os.path.join(td, "fastcc_m.ll")
    for src, out in ((c_src, a_ll), (spec_src, b_ll), (mut_src, m_ll)):
        r = run([CLANG, "-O2", "-fno-strict-aliasing", "-fno-vectorize", "-fno-slp-vectorize",
                 "-S", "-emit-llvm", "-x", "c", "-", "-o", out], input=src)
        assert r.returncode == 0, f"clang failed: {r.stderr}"
    ir_text = open(a_ll).read()
    assert "fastcc" in ir_text and "call fastcc" in ir_text, f"expected fastcc call in IR:\n{ir_text}"
    rs = run([CHECK_SMT, "--a", a_ll, "ascii_line_run", "--b", b_ll, "ascii_line_run", "--bytes", "16"])
    assert rs.returncode == 0 and "verdict: OracleEqual" in rs.stdout, f"clang fastcc smt: {rs.stdout} {rs.stderr}"
    rms = run([CHECK_SMT, "--a", a_ll, "ascii_line_run", "--b", m_ll, "ascii_line_run", "--bytes", "16"])
    assert rms.returncode == 1 and "verdict: NotEqual" in rms.stdout, f"clang fastcc smt mut: {rms.stdout} {rms.stderr}"
    if HAS_CHECKER or REQUIRE_CHECKER:
        rc = run([CHECK_PAIR, a_ll, "ascii_line_run", b_ll, "ascii_line_run", "16", "128"])
        assert rc.returncode == 0 and "Equal (checked)" in rc.stdout, f"clang fastcc chk: {rc.stdout} {rc.stderr}"
        rmc = run([CHECK_PAIR, a_ll, "ascii_line_run", m_ll, "ascii_line_run", "16", "128"])
        assert rmc.returncode == 1 and "NotEqual (replayed)" in rmc.stdout, f"clang fastcc chk mut: {rmc.stdout} {rmc.stderr}"
    print("PASS real_clang_fastcc_e2e")


def test_fresh_alpha_and_cconv_default(td):
    """Verify collision-proof alpha-renaming (even when caller uses __inl_ names and callee has cont:) and ccc default."""
    a_ll = os.path.join(td, "alpha_a.ll")
    b_ll = os.path.join(td, "alpha_b.ll")
    write_ll(a_ll, """
define internal ccc i32 @h(i8 %x) {
  br label %cont
cont:
  %v = zext i8 %x to i32
  %w = add i32 %v, 10
  ret i32 %w
}
define i32 @entry(ptr readonly %p) {
  %b = load i8, ptr %p, align 1
  %__inl_r_0_v = zext i8 %b to i32
  %r = call i32 @h(i8 %b)
  %s = add i32 %__inl_r_0_v, %r
  ret i32 %s
}
""")
    write_ll(b_ll, """
define i32 @entry(ptr readonly %p) {
  %b = load i8, ptr %p, align 1
  %z = zext i8 %b to i32
  %d = shl i32 %z, 1
  %s = add i32 %d, 10
  ret i32 %s
}
""")
    r = run([CHECK_SMT, "--a", a_ll, "entry", "--b", b_ll, "entry", "--bytes", "1"])
    assert r.returncode == 0 and "verdict: OracleEqual" in r.stdout, f"alpha smt: {r.stdout} {r.stderr}"
    if HAS_CHECKER or REQUIRE_CHECKER:
        rc = run([CHECK_PAIR, a_ll, "entry", b_ll, "entry", "1", "16"])
        assert rc.returncode == 0 and "Equal (checked)" in rc.stdout, f"alpha chk: {rc.stdout} {rc.stderr}"
    print("PASS fresh_alpha_and_cconv_default")


def test_rejections(td):
    cases = [
        ("external_callee", "call to '@ext' is not supported", """
define i32 @ext(i32 %x) {
  ret i32 %x
}
define i32 @entry(ptr %_p, i32 %x) {
  %r = call i32 @ext(i32 %x)
  ret i32 %r
}
"""),
        ("declared_only_callee", "call to '@missing' is not supported", """
declare i32 @missing(i32)
define i32 @entry(ptr %_p, i32 %x) {
  %r = call fastcc i32 @missing(i32 %x)
  ret i32 %r
}
"""),
        ("direct_recursion", "recursive call to '@rec' is not supported", """
define internal fastcc i32 @rec(i32 %x) {
  %r = call fastcc i32 @rec(i32 %x)
  ret i32 %r
}
define i32 @entry(ptr %_p, i32 %x) {
  %r = call fastcc i32 @rec(i32 %x)
  ret i32 %r
}
"""),
        ("mutual_recursion", "recursive call to '@h1' is not supported", """
define internal i32 @h1(i32 %x) {
  %r = call i32 @h2(i32 %x)
  ret i32 %r
}
define internal i32 @h2(i32 %x) {
  %r = call i32 @h1(i32 %x)
  ret i32 %r
}
define i32 @entry(ptr %_p, i32 %x) {
  %r = call i32 @h1(i32 %x)
  ret i32 %r
}
"""),
        ("arg_count_mismatch", "argument count", """
define internal fastcc i32 @h(i32 %x, i32 %y) {
  %s = add i32 %x, %y
  ret i32 %s
}
define i32 @entry(ptr %_p, i32 %x) {
  %r = call fastcc i32 @h(i32 %x)
  ret i32 %r
}
"""),
        ("arg_type_mismatch", "argument type", """
define internal fastcc i32 @h(i64 %x) {
  %t = trunc i64 %x to i32
  ret i32 %t
}
define i32 @entry(ptr %_p, i32 %x) {
  %r = call fastcc i32 @h(i32 %x)
  ret i32 %r
}
"""),
        ("ret_type_mismatch", "return type", """
define internal fastcc i64 @h(i32 %x) {
  %e = zext i32 %x to i64
  ret i64 %e
}
define i32 @entry(ptr %_p, i32 %x) {
  %r = call fastcc i32 @h(i32 %x)
  ret i32 %r
}
"""),
        ("unknown_llvm_intrinsic", "call to '@llvm.totally.unknown' is not supported", """
define i32 @entry(ptr %_p, i32 %x) {
  %r = call i32 @llvm.totally.unknown(i32 %x)
  ret i32 %r
}
"""),
        ("callee_with_alloca", "alloca", """
define internal fastcc i32 @h(i8 %x) {
  %s = alloca i8, align 1
  store i8 %x, ptr %s, align 1
  %v = load i8, ptr %s, align 1
  %z = zext i8 %v to i32
  ret i32 %z
}
define i32 @entry(ptr %_p, i8 %x) {
  %r = call fastcc i32 @h(i8 %x)
  ret i32 %r
}
"""),
        ("cconv_mismatch_fastcc_vs_default", "calling convention mismatch", """
define internal fastcc i32 @h(i32 %x) {
  ret i32 %x
}
define i32 @entry(ptr %_p, i32 %x) {
  %r = call i32 @h(i32 %x)
  ret i32 %r
}
"""),
        ("cconv_mismatch_coldcc_vs_fastcc", "calling convention mismatch", """
define internal coldcc i32 @h(i32 %x) {
  ret i32 %x
}
define i32 @entry(ptr %_p, i32 %x) {
  %r = call fastcc i32 @h(i32 %x)
  ret i32 %r
}
"""),
        ("noundef_derived_ptr", "potentially poison pointer", """
define internal fastcc i32 @h(ptr noundef %p) {
  ret i32 0
}
define i32 @entry(ptr %p) {
  %q = getelementptr inbounds i8, ptr %p, i64 2
  %r = call fastcc i32 @h(ptr noundef %q)
  ret i32 %r
}
"""),
        ("call_site_memory_none_reads", "forbids memory reads", """
attributes #0 = { memory(none) }
define internal fastcc i32 @h(ptr readonly %p) {
  %b = load i8, ptr %p, align 1
  %z = zext i8 %b to i32
  ret i32 %z
}
define i32 @entry(ptr readonly %p) {
  %r = call fastcc i32 @h(ptr readonly %p) #0
  ret i32 %r
}
"""),
        ("readonly_param_with_store", "readonly/readnone", """
define internal fastcc i32 @h(ptr readonly %p) {
  store i8 1, ptr %p, align 1
  ret i32 0
}
define i32 @entry(ptr %p) {
  %r = call fastcc i32 @h(ptr %p)
  ret i32 %r
}
"""),
        ("readnone_param_with_memset", "readonly/readnone", """
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
define internal fastcc i32 @h(ptr readnone %p) {
  call void @llvm.memset.p0.i64(ptr %p, i8 0, i64 4, i1 false)
  ret i32 0
}
define i32 @entry(ptr %p) {
  %r = call fastcc i32 @h(ptr %p)
  ret i32 %r
}
"""),
        ("noalias_two_ptrs_with_store", "noalias pointer argument with memory write", """
define internal fastcc i32 @h(ptr noalias %a, ptr %b) {
  store i8 1, ptr %a, align 1
  %v = load i8, ptr %b, align 1
  %z = zext i8 %v to i32
  ret i32 %z
}
define i32 @entry(ptr %p) {
  %r = call fastcc i32 @h(ptr %p, ptr %p)
  ret i32 %r
}
"""),
        ("tail_call_caller_alloca", "tail call passing caller alloca", """
define internal fastcc i32 @h(ptr readonly %p) {
  %v = load i8, ptr %p, align 1
  %z = zext i8 %v to i32
  ret i32 %z
}
define i32 @entry(ptr readonly %p) {
  %a = alloca i8, align 1
  %b = load i8, ptr %p, align 1
  store i8 %b, ptr %a, align 1
  %r = tail call fastcc i32 @h(ptr readonly %a)
  ret i32 %r
}
"""),
        ("nested_noundef_derived_ptr", "potentially poison pointer", """
define internal fastcc i32 @leaf(ptr noundef %p) {
  ret i32 0
}
define internal fastcc i32 @mid(ptr %p) {
  %r = call fastcc i32 @leaf(ptr %p)
  ret i32 %r
}
define i32 @entry(ptr %p) {
  %q = getelementptr inbounds i8, ptr %p, i64 2
  %r = call fastcc i32 @mid(ptr %q)
  ret i32 %r
}
"""),
        ("multi_attr_groups_memory_none_first", "forbids memory reads", """
attributes #0 = { memory(none) }
attributes #1 = { nounwind }
define internal fastcc i32 @h(ptr readonly %p) {
  %b = load i8, ptr %p, align 1
  %z = zext i8 %b to i32
  ret i32 %z
}
define i32 @entry(ptr readonly %p) {
  %r = call fastcc i32 @h(ptr readonly %p) #0 #1
  ret i32 %r
}
"""),
        ("multi_attr_groups_memory_none_second", "forbids memory reads", """
attributes #0 = { nounwind }
attributes #1 = { memory(none) }
define internal fastcc i32 @h(ptr readonly %p) {
  %b = load i8, ptr %p, align 1
  %z = zext i8 %b to i32
  ret i32 %z
}
define i32 @entry(ptr readonly %p) {
  %r = call fastcc i32 @h(ptr readonly %p) #0 #1
  ret i32 %r
}
"""),
        ("fastcc_on_intrinsic", "non-default calling convention on intrinsic", """
declare i8 @llvm.ctpop.i8(i8)
define i8 @entry(ptr %_p, i8 %x) {
  %r = call fastcc i8 @llvm.ctpop.i8(i8 %x)
  ret i8 %r
}
"""),
        ("empty_explicit_entry_label", "is empty", """
define i32 @entry(ptr %_p) {
entry:
next:
  ret i32 0
}
"""),
        ("returned_param_collides_explicit_entry_label", "is defined twice", """
define i32 @entry(i32 returned %x) {
x:
  ret i32 %x
}
"""),
    ]
    for name, expected_err, body in cases:
        ll = os.path.join(td, f"rej_{name}.ll")
        write_ll(ll, body)
        r = run([PEQUIV, "emit", "--a", ll, "entry", "--b", ll, "entry", "--bytes", "1"])
        assert r.returncode == 2, f"expected rc=2 for {name}, got rc={r.returncode}: {r.stdout} {r.stderr}"
        assert expected_err in r.stderr, f"expected '{expected_err}' in stderr for {name}, got: {r.stderr}"
    print(f"PASS rejections ({len(cases)} cases)")


def test_self_loop_explicit_entry_and_many_calls(td):
    # 1. Self-loop block calling an internal helper (single call and two calls in the same self-loop)
    self_loop_call = os.path.join(td, "self_loop_call.ll")
    self_loop_ref = os.path.join(td, "self_loop_ref.ll")
    self_loop_mut = os.path.join(td, "self_loop_mut.ll")
    write_ll(self_loop_call, """
define internal fastcc i32 @step(i32 %x, i8 %b) {
entry:
  %z = zext i8 %b to i32
  %s = add i32 %x, %z
  ret i32 %s
}
define i32 @f(ptr readonly %p) {
entry:
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %i1, %loop ]
  %acc = phi i32 [ 0, %entry ], [ %acc2, %loop ]
  %gep = getelementptr inbounds i8, ptr %p, i64 %i
  %b = load i8, ptr %gep, align 1
  %acc1 = call fastcc i32 @step(i32 %acc, i8 %b)
  %acc2 = call fastcc i32 @step(i32 %acc1, i8 1)
  %i1 = add nuw nsw i64 %i, 1
  %done = icmp eq i64 %i1, 3
  br i1 %done, label %exit, label %loop
exit:
  ret i32 %acc2
}
""")
    write_ll(self_loop_ref, """
define i32 @f(ptr readonly %p) {
start:
  %p0 = load i8, ptr %p, align 1
  %g1 = getelementptr inbounds i8, ptr %p, i64 1
  %p1 = load i8, ptr %g1, align 1
  %g2 = getelementptr inbounds i8, ptr %p, i64 2
  %p2 = load i8, ptr %g2, align 1
  %z0 = zext i8 %p0 to i32
  %z1 = zext i8 %p1 to i32
  %z2 = zext i8 %p2 to i32
  %s0 = add i32 %z0, %z1
  %s1 = add i32 %s0, %z2
  %s2 = add i32 %s1, 3
  ret i32 %s2
}
""")
    write_ll(self_loop_mut, """
define i32 @f(ptr readonly %p) {
start:
  %p0 = load i8, ptr %p, align 1
  %g1 = getelementptr inbounds i8, ptr %p, i64 1
  %p1 = load i8, ptr %g1, align 1
  %g2 = getelementptr inbounds i8, ptr %p, i64 2
  %p2 = load i8, ptr %g2, align 1
  %z0 = zext i8 %p0 to i32
  %z1 = zext i8 %p1 to i32
  %z2 = zext i8 %p2 to i32
  %s0 = add i32 %z0, %z1
  %s1 = add i32 %s0, %z2
  %s2 = add i32 %s1, 4
  ret i32 %s2
}
""")
    # Self-loop is cyclic: SMT mode rejects cycles, while tokens + Checked mode prove it.
    r_tok = run([PEQUIV, "tokens", "--fn", self_loop_call, "f"])
    assert r_tok.returncode == 0, f"self-loop tokens failed: {r_tok.stdout} {r_tok.stderr}"
    if HAS_CHECKER:
        r_chk = run([CHECK_PAIR, self_loop_call, "f", self_loop_ref, "f", "3", "32"])
        assert r_chk.returncode == 0 and "verdict: Equal (checked)" in r_chk.stdout, f"self-loop Checked equal failed: {r_chk.stdout} {r_chk.stderr}"
        r_chk_mut = run([CHECK_PAIR, self_loop_call, "f", self_loop_mut, "f", "3", "32"])
        assert r_chk_mut.returncode == 1 and "verdict: NotEqual (replayed)" in r_chk_mut.stdout, f"self-loop Checked mut failed: {r_chk_mut.stdout} {r_chk_mut.stderr}"
    elif REQUIRE_CHECKER:
        raise AssertionError("PEQUIV_REQUIRE_CHECKER=1 but build/pair-checker is missing")

    # 1b. Acyclic caller + callee with explicit entry:/start: labels (both SMT and Checked)
    exp_call = os.path.join(td, "explicit_entry_call.ll")
    write_ll(exp_call, """
define internal fastcc i32 @add7(i8 %b) {
entry:
  %z = zext i8 %b to i32
  %s = add i32 %z, 7
  ret i32 %s
}
define i32 @f(ptr readonly %p) {
start:
  %b = load i8, ptr %p, align 1
  %r = call fastcc i32 @add7(i8 %b)
  ret i32 %r
}
define i32 @ref(ptr readonly %p) {
  %b = load i8, ptr %p, align 1
  %z = zext i8 %b to i32
  %s = add i32 %z, 7
  ret i32 %s
}
""")
    r_exp_smt = run([CHECK_SMT, "--a", exp_call, "f", "--b", exp_call, "ref", "--bytes", "1"])
    assert r_exp_smt.returncode == 0 and "verdict: OracleEqual" in r_exp_smt.stdout, f"explicit entry SMT failed: {r_exp_smt.stdout} {r_exp_smt.stderr}"
    if HAS_CHECKER:
        r_exp_chk = run([CHECK_PAIR, exp_call, "f", exp_call, "ref", "1", "16"])
        assert r_exp_chk.returncode == 0 and "verdict: Equal (checked)" in r_exp_chk.stdout, f"explicit entry Checked failed: {r_exp_chk.stdout} {r_exp_chk.stderr}"

    # 2. 64 inlined calls in one function (memory efficiency & ASan/UBSan check)
    many_ll = os.path.join(td, "many64.ll")
    lines = [
        "define internal fastcc i32 @inc(i32 %x) {",
        "entry:",
        "  %y = add i32 %x, 1",
        "  ret i32 %y",
        "}",
        "define i32 @f(ptr readonly %p) {",
        "entry:",
        "  %b = load i8, ptr %p, align 1",
        "  %v0 = zext i8 %b to i32",
    ]
    for i in range(64):
        lines.append(f"  %v{i+1} = call fastcc i32 @inc(i32 %v{i})")
    lines += [
        "  ret i32 %v64",
        "}",
        "define i32 @ref(ptr readonly %p) {",
        "  %b = load i8, ptr %p, align 1",
        "  %v0 = zext i8 %b to i32",
        "  %v64 = add i32 %v0, 64",
        "  ret i32 %v64",
        "}",
    ]
    write_ll(many_ll, "\n".join(lines) + "\n")
    r_many = run([CHECK_SMT, "--a", many_ll, "f", "--b", many_ll, "ref", "--bytes", "1"])
    assert r_many.returncode == 0 and "verdict: OracleEqual" in r_many.stdout, f"many64 SMT failed: {r_many.stdout} {r_many.stderr}"
    print("PASS self-loop + explicit entry/start + 64-call inlining")


def main():
    with tempfile.TemporaryDirectory() as td:
        test_pict_matrix(td)
        test_caller_phi_rewrite_and_multi_ret(td)
        test_ub_contracts(td)
        test_fresh_alpha_and_cconv_default(td)
        test_real_clang_fastcc_e2e(td)
        test_self_loop_explicit_entry_and_many_calls(td)
        test_rejections(td)
    print("ALL internal-call tests passed")


if __name__ == "__main__":
    main()
