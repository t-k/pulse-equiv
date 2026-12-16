#!/usr/bin/env python3
"""Tests for parameter-level `returned` attribute validation and acceptance.

Covers:
  - All PICT rows in verification/pict/param_returned.tsv with per-case diagnostic matching
  - Issue regression: Clang -O1/-O2/-O3 on `((x ^ y) ^ y)` vs `x` emitting `returned`
  - Extra edge cases: attribute order, non-ret SSA-defining instruction, ret_range UB
    (SMT + checked + --out-param), --out-param with differing output/return (NotEqual),
    non-first returned param, one-sided returned (SMT + checked), side A/B mismatch,
    unreachable mismatched ret, duplicate SSA / overflow intrinsic / block-label collisions
"""
import csv
import os
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PEQUIV = os.environ.get("PEQUIV", os.path.join(ROOT, "build", "pequiv"))
PEQUIV_CHECK = os.path.join(ROOT, "scripts", "pequiv-check")
CHECK_PAIR = os.path.join(ROOT, "tools", "check-pair.sh")
COMPARE = os.path.join(ROOT, "tools", "pequiv-compare.py")
PAIR_CHECKER = os.path.join(ROOT, "build", "pair-checker")
CLANG = os.environ.get("CC", "/usr/bin/clang")
DL = 'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n\n'
HAS_CHECKER = os.path.isfile(PAIR_CHECKER) and os.access(PAIR_CHECKER, os.X_OK)


def run(cmd, env=None, **kwargs):
    e = dict(os.environ)
    e["PEQUIV"] = PEQUIV
    if env:
        e.update(env)
    return subprocess.run(cmd, capture_output=True, text=True, env=e, **kwargs)


def write_ll(path: str, body: str) -> None:
    with open(path, "w", encoding="utf-8") as f:
        f.write(DL + body)


def make_returned_ir(target: str, ret_expr: str, cfg: str, path: str) -> tuple[str, list[str], bool, str]:
    """Return (IR text for @fn, out_flags, should_accept, expected_err_substr)."""
    out_flags: list[str] = []
    if target == "void_ret":
        ir = (
            "define void @fn(ptr %out, i32 returned %x) {\n"
            "  store i8 1, ptr %out, align 1\n"
            "  ret void\n"
            "}\n"
        )
        return ir, ["--out-param", "0", "--out-bytes", "1", "--out-init", "poison"], False, "not supported on void functions"

    if target == "wrong_width":
        params = "ptr %p, i64 returned %x" if path == "smt" else "i64 returned %x"
        ir = f"define i32 @fn({params}) {{\n  ret i32 0\n}}\n"
        return ir, out_flags, False, "type does not match the function return type"

    if target == "ptr_param":
        ir = "define i32 @fn(ptr returned %p) {\n  ret i32 0\n}\n"
        return ir, out_flags, False, "type does not match the function return type"

    if target == "duplicate_two":
        params = "ptr %p, i32 returned %x, i32 returned %y" if path == "smt" else "i32 returned %x, i32 returned %y"
        ir = f"define i32 @fn({params}) {{\n  ret i32 %x\n}}\n"
        return ir, out_flags, False, "at most one parameter may have the 'returned' attribute"

    if target == "duplicate_same":
        params = "ptr %p, i32 returned returned %x" if path == "smt" else "i32 returned returned %x"
        ir = f"define i32 @fn({params}) {{\n  ret i32 %x\n}}\n"
        return ir, out_flags, False, "at most one parameter may have the 'returned' attribute"

    assert target == "matching_int", f"unexpected target: {target}"
    params = (
        "ptr %p, i32 returned %x, i32 %y, i1 %c"
        if path == "smt"
        else "i32 returned %x, i32 %y, i1 %c"
    )

    if cfg == "single_ret":
        if ret_expr == "direct_param":
            # Include a non-ret SSA-defining instruction to exercise ins->dst != NULL check.
            body = "  %unused = add i32 %x, %y\n  ret i32 %x\n"
            should_accept = True
            err_sub = ""
        elif ret_expr == "other_param":
            body = "  ret i32 %y\n"
            should_accept = False
            err_sub = "requires every ret to return '%x'"
        elif ret_expr == "const_val":
            body = "  ret i32 0\n"
            should_accept = False
            err_sub = "requires every ret to return '%x'"
        elif ret_expr == "computed":
            body = "  %z = add i32 %x, 0\n  ret i32 %z\n"
            should_accept = False
            err_sub = "requires every ret to return '%x'"
        else:
            raise ValueError(f"unknown ret_expr: {ret_expr}")
    elif cfg == "multi_all_match":
        assert ret_expr == "direct_param"
        body = (
            "  br i1 %c, label %t, label %e\n"
            "t:\n"
            "  ret i32 %x\n"
            "e:\n"
            "  ret i32 %x\n"
        )
        should_accept = True
        err_sub = ""
    elif cfg == "multi_one_mismatch":
        alt = "%y" if ret_expr == "other_param" else "0"
        body = (
            "  br i1 %c, label %t, label %e\n"
            "t:\n"
            "  ret i32 %x\n"
            "e:\n"
            f"  ret i32 {alt}\n"
        )
        should_accept = False
        err_sub = "requires every ret to return '%x'"
    else:
        raise ValueError(f"unknown cfg: {cfg}")

    ir = f"define i32 @fn({params}) {{\n{body}}}\n"
    return ir, out_flags, should_accept, err_sub


def test_returned_pict(td: str) -> None:
    tsv = os.path.join(ROOT, "verification", "pict", "param_returned.tsv")
    with open(tsv, newline="", encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    assert len(rows) > 0, "empty param_returned.tsv"

    for i, row in enumerate(rows):
        target = row["TARGET"]
        ret_expr = row["RET_EXPR"]
        cfg = row["CFG"]
        path = row["PATH"]
        label = f"ret_pict[{i}]: target={target} ret={ret_expr} cfg={cfg} path={path}"

        ir, out_flags, should_accept, err_sub = make_returned_ir(target, ret_expr, cfg, path)
        p = os.path.join(td, f"case_{i}.ll")
        write_ll(p, ir)

        if path == "smt":
            r = run([PEQUIV_CHECK, "--a", p, "fn", "--b", p, "fn", "--bytes", "1"])
            if should_accept:
                assert r.returncode == 0 and "verdict: OracleEqual" in r.stdout, (
                    f"{label}: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}"
                )
            else:
                assert r.returncode == 2 and "verdict: Unsupported" in r.stdout and err_sub in (r.stdout + r.stderr), (
                    f"{label}: expected {err_sub!r}, got rc={r.returncode} out={r.stdout!r} err={r.stderr!r}"
                )
        else:
            oa = os.path.join(td, f"case_{i}_a.tok")
            ob = os.path.join(td, f"case_{i}_b.tok")
            rt = run([PEQUIV, "pair-tokens", "--a", p, "fn", "--b", p, "fn", "--out-a", oa, "--out-b", ob] + out_flags)
            if should_accept:
                assert rt.returncode == 0, f"{label} (pair-tokens): rc={rt.returncode} err={rt.stderr!r}"
            else:
                assert rt.returncode == 2 and err_sub in rt.stderr, (
                    f"{label} (pair-tokens): expected rc=2 {err_sub!r}, got rc={rt.returncode} err={rt.stderr!r}"
                )
            if HAS_CHECKER:
                rc = run([CHECK_PAIR, p, "fn", p, "fn", "0", "8"] + out_flags)
                if should_accept:
                    assert rc.returncode == 0 and "verdict: Equal (checked)" in rc.stdout, (
                        f"{label} (check-pair): rc={rc.returncode} out={rc.stdout!r} err={rc.stderr!r}"
                    )
                else:
                    assert rc.returncode == 3 and "verdict: Refused" in rc.stdout and err_sub in rc.stdout, (
                        f"{label} (check-pair): expected rc=3 Refused {err_sub!r}, got rc={rc.returncode} out={rc.stdout!r} err={rc.stderr!r}"
                    )


def find_clang_for_regression() -> str:
    for candidate in (
        "/opt/homebrew/opt/llvm@22/bin/clang",
        "/opt/homebrew/opt/llvm/bin/clang",
        CLANG,
    ):
        if os.path.isfile(candidate) and os.access(candidate, os.X_OK):
            return candidate
    return shutil.which("clang") or CLANG


def test_issue_regression(td: str) -> None:
    """Reproduce the reported issue: ((x ^ y) ^ y) == x compiled with clang -O1/-O2/-O3."""
    src = """
#include <stdint.h>
uint32_t expr_lhs(uint32_t x, uint32_t y) { return (x ^ y) ^ y; }
uint32_t expr_rhs(uint32_t x, uint32_t y) { return x; }
"""
    clang = find_clang_for_regression()
    for opt in ("-O1", "-O2", "-O3"):
        ll = os.path.join(td, f"expr_{opt[1:]}.ll")
        r = run([clang, opt, "-S", "-emit-llvm", "-x", "c", "-", "-o", ll], input=src)
        assert r.returncode == 0, f"clang {opt} failed: {r.stderr}"
        with open(ll, encoding="utf-8") as f:
            ir_txt = f.read()
        assert "returned" in ir_txt, f"expected clang {opt} ({clang}) to emit returned attr:\n{ir_txt}"

        oa = os.path.join(td, f"expr_{opt[1:]}_a.tok")
        ob = os.path.join(td, f"expr_{opt[1:]}_b.tok")
        rt = run([PEQUIV, "pair-tokens", "--a", ll, "expr_lhs", "--b", ll, "expr_rhs", "--out-a", oa, "--out-b", ob])
        assert rt.returncode == 0, f"expr {opt} pair-tokens failed: rc={rt.returncode} err={rt.stderr!r}"

        if HAS_CHECKER:
            rc = run([
                sys.executable, COMPARE, "--mode", "checked",
                "--a", ll, "expr_lhs", "--b", ll, "expr_rhs", "--bytes", "0",
            ])
            assert rc.returncode == 0 and "verdict: Equal (checked)" in rc.stdout, (
                f"expr {opt} checked failed: rc={rc.returncode} out={rc.stdout!r} err={rc.stderr!r}"
            )


def test_extra_edge_cases(td: str) -> None:
    """Attribute ordering, ret_range UB, --out-param diffs, non-first param, one-sided, collisions."""
    # 1. Attribute ordering with harmless attrs.
    for name, attrs in (
        ("noundef_ret", "noundef returned"),
        ("ret_noundef", "returned noundef"),
        ("zeroext_ret", "zeroext returned"),
        ("signext_ret", "signext returned"),
    ):
        p = os.path.join(td, f"ord_{name}.ll")
        write_ll(p, f"define i32 @f(i32 {attrs} %x) {{\n  ret i32 %x\n}}\n")
        r = run([PEQUIV, "tokens", "--fn", p, "f"])
        assert r.returncode == 0, f"{name}: rc={r.returncode} err={r.stderr!r}"

    # 2. ret_range combined with returned: out-of-range %x triggers UB on SMT and checked (+ --out-param).
    rr_smt = os.path.join(td, "rr_smt.ll")
    write_ll(rr_smt, "define range(i32 0, 10) i32 @f(ptr %p, i32 returned %x) {\n  ret i32 %x\n}\n")
    rs = run([PEQUIV_CHECK, "--a", rr_smt, "f", "--b", rr_smt, "f", "--bytes", "1"])
    assert rs.returncode == 1 and "verdict: Undefined" in rs.stdout, (
        f"rr_smt: expected Undefined (rc=1), got rc={rs.returncode} out={rs.stdout!r} err={rs.stderr!r}"
    )
    if HAS_CHECKER:
        rc_rr = run([CHECK_PAIR, rr_smt, "f", rr_smt, "f", "1", "8"])
        assert rc_rr.returncode == 1 and "verdict: NotEqual (replayed)" in rc_rr.stdout, (
            f"rr_checked: expected NotEqual (replayed) (rc=1), got rc={rc_rr.returncode} out={rc_rr.stdout!r}"
        )

    rr_out = os.path.join(td, "rr_out.ll")
    write_ll(
        rr_out,
        "define range(i32 0, 10) i32 @f(ptr %out, i32 returned %x) {\n"
        "  store i8 1, ptr %out, align 1\n"
        "  ret i32 %x\n"
        "}\n",
    )
    rr_flags = ["--out-param", "0", "--out-bytes", "1", "--out-init", "poison"]
    r = run([PEQUIV, "tokens", "--fn", rr_out, "f"] + rr_flags)
    assert r.returncode == 0, f"rr_out tokens: rc={r.returncode} err={r.stderr!r}"
    if HAS_CHECKER:
        rc = run([CHECK_PAIR, rr_out, "f", rr_out, "f", "0", "8"] + rr_flags)
        assert rc.returncode == 1 and "verdict: NotEqual (replayed)" in rc.stdout, (
            f"rr_out checked: expected NotEqual (replayed) (rc=1), got rc={rc.returncode} out={rc.stdout!r}"
        )

    # 3. Non-void function with --out-param and returned scalar parameter: equal and differing pairs.
    out_a = os.path.join(td, "out_a.ll")
    out_b_diff_buf = os.path.join(td, "out_b_diff_buf.ll")
    out_b_diff_ret = os.path.join(td, "out_b_diff_ret.ll")
    write_ll(
        out_a,
        "define i32 @f(ptr %out, i32 returned %x) {\n"
        "  store i8 42, ptr %out, align 1\n"
        "  ret i32 %x\n"
        "}\n",
    )
    write_ll(
        out_b_diff_buf,
        "define i32 @f(ptr %out, i32 %x) {\n"
        "  store i8 43, ptr %out, align 1\n"
        "  ret i32 %x\n"
        "}\n",
    )
    write_ll(
        out_b_diff_ret,
        "define i32 @f(ptr %out, i32 %x) {\n"
        "  store i8 42, ptr %out, align 1\n"
        "  %y = add i32 %x, 1\n"
        "  ret i32 %y\n"
        "}\n",
    )
    out_flags = ["--out-param", "0", "--out-bytes", "1", "--out-init", "poison"]
    if HAS_CHECKER:
        rc_eq = run([CHECK_PAIR, out_a, "f", out_a, "f", "0", "8"] + out_flags)
        assert rc_eq.returncode == 0 and "verdict: Equal (checked)" in rc_eq.stdout, (
            f"out_param eq: rc={rc_eq.returncode} out={rc_eq.stdout!r}"
        )
        rc_db = run([CHECK_PAIR, out_a, "f", out_b_diff_buf, "f", "0", "8"] + out_flags)
        assert rc_db.returncode == 1 and "verdict: NotEqual (replayed)" in rc_db.stdout, (
            f"out_param diff_buf: rc={rc_db.returncode} out={rc_db.stdout!r}"
        )
        rc_dr = run([CHECK_PAIR, out_a, "f", out_b_diff_ret, "f", "0", "8"] + out_flags)
        assert rc_dr.returncode == 1 and "verdict: NotEqual (replayed)" in rc_dr.stdout, (
            f"out_param diff_ret: rc={rc_dr.returncode} out={rc_dr.stdout!r}"
        )

    # 4. Non-first parameter marked returned: accept when returning %b, refuse when returning %a.
    second_ok = os.path.join(td, "second_ok.ll")
    write_ll(second_ok, "define i32 @f(i32 %a, i32 returned %b) {\n  ret i32 %b\n}\n")
    r = run([PEQUIV, "tokens", "--fn", second_ok, "f"])
    assert r.returncode == 0, f"second_ok: rc={r.returncode} err={r.stderr!r}"

    second_bad = os.path.join(td, "second_bad.ll")
    write_ll(second_bad, "define i32 @f(i32 %a, i32 returned %b) {\n  ret i32 %a\n}\n")
    r = run([PEQUIV, "tokens", "--fn", second_bad, "f"])
    assert r.returncode == 2 and "requires every ret to return '%b'" in r.stderr, (
        f"second_bad: rc={r.returncode} err={r.stderr!r}"
    )

    # 5. One-sided returned: A has returned, B does not (SMT + checked).
    one_a_smt = os.path.join(td, "one_a_smt.ll")
    one_b_smt = os.path.join(td, "one_b_smt.ll")
    write_ll(one_a_smt, "define i32 @f(ptr %p, i32 noundef returned %x, i32 noundef %y) {\n  ret i32 %x\n}\n")
    write_ll(
        one_b_smt,
        "define i32 @f(ptr %p, i32 noundef %x, i32 noundef %y) {\n"
        "  %t = xor i32 %x, %y\n"
        "  %r = xor i32 %t, %y\n"
        "  ret i32 %r\n"
        "}\n",
    )
    rs_one = run([PEQUIV_CHECK, "--a", one_a_smt, "f", "--b", one_b_smt, "f", "--bytes", "1"])
    assert rs_one.returncode == 0 and "verdict: OracleEqual" in rs_one.stdout, (
        f"one_sided smt: rc={rs_one.returncode} out={rs_one.stdout!r} err={rs_one.stderr!r}"
    )
    if HAS_CHECKER:
        rc_one = run([CHECK_PAIR, one_a_smt, "f", one_b_smt, "f", "1", "8"])
        assert rc_one.returncode == 0 and "verdict: Equal (checked)" in rc_one.stdout, (
            f"one_sided checked: rc={rc_one.returncode} out={rc_one.stdout!r}"
        )

    # 6. Side A vs Side B mismatch refusal.
    good_f = os.path.join(td, "good_side.ll")
    bad_f = os.path.join(td, "bad_side.ll")
    write_ll(good_f, "define i32 @f(i32 returned %x, i32 %y, i1 %c) {\n  ret i32 %x\n}\n")
    write_ll(
        bad_f,
        "define i32 @f(i32 returned %x, i32 %y, i1 %c) {\n"
        "  br i1 %c, label %t, label %e\n"
        "t:\n  ret i32 %x\n"
        "e:\n  ret i32 %y\n"
        "}\n",
    )
    for tag, pa, pb in (("bad_a", bad_f, good_f), ("bad_b", good_f, bad_f)):
        rt = run([PEQUIV, "pair-tokens", "--a", pa, "f", "--b", pb, "f",
                  "--out-a", os.path.join(td, f"{tag}_a.tok"), "--out-b", os.path.join(td, f"{tag}_b.tok")])
        assert rt.returncode == 2 and "requires every ret to return '%x'" in rt.stderr, (
            f"{tag} pair-tokens: rc={rt.returncode} err={rt.stderr!r}"
        )

    # 7. Unreachable mismatched ret is conservatively refused.
    unreach = os.path.join(td, "unreach_ret.ll")
    write_ll(
        unreach,
        "define i32 @f(i32 returned %x) {\n"
        "  ret i32 %x\n"
        "dead:\n"
        "  ret i32 0\n"
        "}\n",
    )
    r = run([PEQUIV, "tokens", "--fn", unreach, "f"])
    assert r.returncode == 2 and "requires every ret to return '%x'" in r.stderr, (
        f"unreach_ret: rc={r.returncode} err={r.stderr!r}"
    )

    # 8. Numbered parameter starting at %1 must not collide with synthetic implicit entry block.
    num_one_checked = os.path.join(td, "num_one_checked.ll")
    write_ll(num_one_checked, "define i32 @f(i32 returned %1) {\n  ret i32 %1\n}\n")
    rt1 = run([PEQUIV, "pair-tokens", "--a", num_one_checked, "f", "--b", num_one_checked, "f",
               "--out-a", os.path.join(td, "n1_a.tok"), "--out-b", os.path.join(td, "n1_b.tok")])
    assert rt1.returncode == 0, f"num_one pair-tokens: rc={rt1.returncode} err={rt1.stderr!r}"
    if HAS_CHECKER:
        rc1 = run([CHECK_PAIR, num_one_checked, "f", num_one_checked, "f", "0", "8"])
        assert rc1.returncode == 0 and "verdict: Equal (checked)" in rc1.stdout, (
            f"num_one checked: rc={rc1.returncode} out={rc1.stdout!r}"
        )

    num_one_smt = os.path.join(td, "num_one_smt.ll")
    write_ll(num_one_smt, "define i32 @f(ptr %p, i32 returned %1) {\n  ret i32 %1\n}\n")
    rs1 = run([PEQUIV_CHECK, "--a", num_one_smt, "f", "--b", num_one_smt, "f", "--bytes", "1"])
    assert rs1.returncode == 0 and "verdict: OracleEqual" in rs1.stdout, (
        f"num_one smt: rc={rs1.returncode} out={rs1.stdout!r} err={rs1.stderr!r}"
    )

    # 9. Name collisions: duplicate param, body instruction, overflow intrinsic (pre-lowering),
    # explicit block label, and numeric label with leading zero (%2 vs 02:).
    collisions = [
        ("dup_param", "define i32 @f(i32 returned %x, i32 %x) {\n  ret i32 %x\n}\n"),
        ("dup_ins", "define i32 @f(i32 returned %x) {\n  %x = add i32 %x, 1\n  ret i32 %x\n}\n"),
        (
            "dup_ovf",
            "declare { i32, i1 } @llvm.uadd.with.overflow.i32(i32, i32)\n"
            "define i32 @f(i32 returned %x) {\n"
            "  %x = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 %x, i32 1)\n"
            "  %v = extractvalue { i32, i1 } %x, 0\n"
            "  ret i32 %x\n"
            "}\n",
        ),
        (
            "dup_label",
            "define i32 @f(i32 returned %x) {\n"
            "  br label %x\n"
            "x:\n"
            "  ret i32 %x\n"
            "}\n",
        ),
        (
            "dup_num_label",
            "define i32 @f(ptr %p, i32 returned %2) {\n"
            "  br label %02\n"
            "02:\n"
            "  ret i32 %2\n"
            "}\n",
        ),
    ]
    for name, ir in collisions:
        p = os.path.join(td, f"{name}.ll")
        write_ll(p, ir)
        r = run([PEQUIV, "tokens", "--fn", p, "f"])
        assert r.returncode == 2 and "defined twice" in r.stderr, (
            f"{name} tokens: rc={r.returncode} err={r.stderr!r}"
        )
        if name == "dup_num_label":
            rs_num = run([PEQUIV_CHECK, "--a", p, "f", "--b", p, "f", "--bytes", "1"])
            assert rs_num.returncode == 2 and "defined twice" in (rs_num.stdout + rs_num.stderr), (
                f"dup_num_label smt: rc={rs_num.returncode} out={rs_num.stdout!r} err={rs_num.stderr!r}"
            )


def main() -> int:
    if os.environ.get("PEQUIV_REQUIRE_CHECKER") == "1" and not HAS_CHECKER:
        print("FAIL: PEQUIV_REQUIRE_CHECKER=1 but build/pair-checker is missing", file=sys.stderr)
        return 1
    with tempfile.TemporaryDirectory(prefix="pequiv-attr-") as td:
        test_returned_pict(td)
        test_issue_regression(td)
        test_extra_edge_cases(td)
    print(f"PASS param-returned (checked={'yes' if HAS_CHECKER else 'pair-tokens only'})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
