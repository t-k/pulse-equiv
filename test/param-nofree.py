#!/usr/bin/env python3
"""Tests for parameter-level `nofree` attribute and trailing `!guid !N` function metadata.

Covers:
  - All 20 PICT rows in verification/pict/param_nofree.tsv (SMT and F* checked paths)
  - Issue regression: rustc 1.100.0 `pulse_opt_target` header with `ptr nofree noundef readonly captures(none) %p`
    and trailing `unnamed_addr #0 !guid !3` (SMT, checked, and pequiv-compare.py)
  - Non-equivalent pair carrying `nofree` + `!guid !3` must still be refuted (`NotEqual`)
  - Input + output pointer both carrying `nofree` (matching rustc `&[u8]` + `&mut [u8]` output)
  - Negative edge cases: non-pointer `nofree`, malformed `!guid` metadata node, `!guid` inside attribute group
"""
import csv
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PEQUIV = os.environ.get("PEQUIV", os.path.join(ROOT, "build", "pequiv"))
PEQUIV_CHECK = os.path.join(ROOT, "scripts", "pequiv-check")
CHECK_PAIR = os.path.join(ROOT, "tools", "check-pair.sh")
COMPARE = os.path.join(ROOT, "tools", "pequiv-compare.py")
PAIR_CHECKER = os.path.join(ROOT, "build", "pair-checker")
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


def build_pict_case(row: dict) -> tuple[str, bool, str, list[str], int]:
    """Return (ir_text, expect_ok, err_substr, out_flags, in_bytes)."""
    param_kind = row["PARAM_KIND"]
    attr_order = row["ATTR_ORDER"]
    fn_meta = row["FN_META"]

    if fn_meta == "none":
        meta_tail = ""
        meta_def = ""
    elif fn_meta == "guid_valid":
        meta_tail = " !guid !3"
        meta_def = "!3 = !{i64 123456789}\n"
    elif fn_meta == "guid_bad_node":
        meta_tail = " !guid !abc"
        meta_def = ""
    elif fn_meta == "unknown_meta":
        meta_tail = " !unknown !3"
        meta_def = "!3 = !{i64 123456789}\n"
    else:
        raise ValueError(f"unexpected FN_META: {fn_meta}")

    out_flags: list[str] = []
    in_bytes = 1

    if param_kind == "in_ptr_readonly":
        if attr_order == "before_other":
            param = "ptr nofree noundef readonly captures(none) %p"
        elif attr_order == "after_other":
            param = "ptr noundef readonly captures(none) nofree %p"
        elif attr_order == "alone":
            param = "ptr nofree %p"
        else:
            raise ValueError(attr_order)
        body = "  %b = load i8, ptr %p, align 1\n  %r = zext i8 %b to i32\n  ret i32 %r\n"
    elif param_kind == "in_ptr_readnone":
        if attr_order == "before_other":
            param = "ptr nofree readnone %p"
        elif attr_order == "after_other":
            param = "ptr readnone nofree %p"
        elif attr_order == "alone":
            param = "ptr nofree %p"
        else:
            raise ValueError(attr_order)
        body = "  ret i32 7\n"
    elif param_kind == "out_ptr_writeonly":
        if attr_order == "before_other":
            out_param = "ptr nofree noundef writeonly captures(none) initializes((0, 1)) %out"
        elif attr_order == "after_other":
            out_param = "ptr noundef writeonly captures(none) initializes((0, 1)) nofree %out"
        elif attr_order == "alone":
            out_param = "ptr nofree %out"
        else:
            raise ValueError(attr_order)
        param = f"ptr nofree readonly %p, {out_param}"
        body = "  %b = load i8, ptr %p, align 1\n  store i8 %b, ptr %out, align 1\n  ret i32 1\n"
        out_flags = ["--out-param", "1", "--out-bytes", "1"]
    elif param_kind == "int_param":
        if attr_order == "before_other":
            int_p = "i32 nofree noundef %x"
        elif attr_order == "after_other":
            int_p = "i32 noundef nofree %x"
        elif attr_order == "alone":
            int_p = "i32 nofree %x"
        else:
            raise ValueError(attr_order)
        param = f"ptr readonly %p, {int_p}"
        body = "  %b = load i8, ptr %p, align 1\n  %z = zext i8 %b to i32\n  %r = add i32 %z, %x\n  ret i32 %r\n"
    elif param_kind == "no_nofree":
        param = "ptr noundef readonly captures(none) %p"
        body = "  %b = load i8, ptr %p, align 1\n  %r = zext i8 %b to i32\n  ret i32 %r\n"
    else:
        raise ValueError(f"unexpected PARAM_KIND: {param_kind}")

    ir = (
        f"define noundef i32 @f({param}) unnamed_addr #0{meta_tail} {{\n"
        f"{body}"
        "}\n"
        "attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn }\n"
        f"{meta_def}"
    )

    if param_kind == "int_param":
        return ir, False, "nofree parameter attribute is only supported on pointer parameters", out_flags, in_bytes
    if fn_meta == "guid_bad_node":
        return ir, False, "expected a metadata node after !guid", out_flags, in_bytes
    if fn_meta == "unknown_meta":
        return ir, False, "unsupported function attribute '!unknown'", out_flags, in_bytes
    return ir, True, "", out_flags, in_bytes


def test_pict(td: str) -> None:
    tsv = os.path.join(ROOT, "verification", "pict", "param_nofree.tsv")
    with open(tsv, newline="", encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    assert len(rows) > 0, "empty param_nofree.tsv"

    for i, row in enumerate(rows):
        ir, expect_ok, err_substr, out_flags, in_bytes = build_pict_case(row)
        path_mode = row["PATH"]
        label = f"pict[{i}] {row}"
        p = os.path.join(td, f"pict_{i}.ll")
        write_ll(p, ir)

        if path_mode == "smt":
            r = run([PEQUIV_CHECK, "--a", p, "f", "--b", p, "f", "--bytes", str(in_bytes)])
            if expect_ok:
                assert r.returncode == 0 and "verdict: OracleEqual" in r.stdout, (
                    f"{label}: expected OracleEqual, got rc={r.returncode} out={r.stdout!r} err={r.stderr!r}"
                )
            else:
                combined = r.stdout + r.stderr
                assert r.returncode == 2 and "verdict: Unsupported" in r.stdout and err_substr in combined, (
                    f"{label}: expected Unsupported({err_substr!r}), got rc={r.returncode} out={r.stdout!r} err={r.stderr!r}"
                )
        else:
            tok_cmd = [PEQUIV, "tokens", "--fn", p, "f", *out_flags]
            rt = run(tok_cmd)
            if expect_ok:
                assert rt.returncode == 0, f"{label} tokens: rc={rt.returncode} err={rt.stderr!r}"
                if HAS_CHECKER:
                    chk_cmd = [CHECK_PAIR, p, "f", p, "f", str(in_bytes), "8", *out_flags]
                    rc = run(chk_cmd)
                    assert rc.returncode == 0 and "verdict: Equal (checked)" in rc.stdout, (
                        f"{label} checked: rc={rc.returncode} out={rc.stdout!r} err={rc.stderr!r}"
                    )
            else:
                assert rt.returncode == 2 and err_substr in rt.stderr, (
                    f"{label} tokens: expected refusal({err_substr!r}), got rc={rt.returncode} err={rt.stderr!r}"
                )
                if HAS_CHECKER:
                    chk_cmd = [CHECK_PAIR, p, "f", p, "f", str(in_bytes), "8", *out_flags]
                    rc = run(chk_cmd)
                    combined = rc.stdout + rc.stderr
                    assert rc.returncode == 3 and "verdict: Refused" in rc.stdout and err_substr in combined, (
                        f"{label} checked: expected Refused({err_substr!r}), got rc={rc.returncode} out={rc.stdout!r} err={rc.stderr!r}"
                    )


def test_rustc_issue_regression(td: str) -> None:
    """Exact header shape from docs.local/issues/open/2026-12-17-rustc-nofree-param-attr.md."""
    ir_a = (
        "define noundef range(i32 0, 2) i32 @pulse_opt_target("
        "ptr nofree noundef readonly captures(none) %p) unnamed_addr #0 !guid !3 {\n"
        "  %b = load i8, ptr %p, align 1\n"
        "  %c = icmp eq i8 %b, 0\n"
        "  %r = zext i1 %c to i32\n"
        "  ret i32 %r\n"
        "}\n"
        'attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: read) "frame-pointer"="non-leaf" "probe-stack"="inline-asm" "target-cpu"="apple-m1" }\n'
        "!3 = !{i64 -1046652537412764829}\n"
    )
    ir_b = (
        "define noundef range(i32 0, 2) i32 @pulse_opt_target("
        "ptr nofree noundef readonly captures(none) %p) unnamed_addr #0 !guid !5 {\n"
        "  %b = load i8, ptr %p, align 1\n"
        "  %nz = icmp ne i8 %b, 0\n"
        "  %r = select i1 %nz, i32 0, i32 1\n"
        "  ret i32 %r\n"
        "}\n"
        "attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: read) }\n"
        "!5 = !{i64 987654321}\n"
    )
    ir_bad = (
        "define noundef range(i32 0, 2) i32 @pulse_opt_target("
        "ptr nofree noundef readonly captures(none) %p) unnamed_addr #0 !guid !7 {\n"
        "  %b = load i8, ptr %p, align 1\n"
        "  %c = icmp eq i8 %b, 1\n"
        "  %r = zext i1 %c to i32\n"
        "  ret i32 %r\n"
        "}\n"
        "attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: read) }\n"
        "!7 = !{i64 555}\n"
    )
    pa = os.path.join(td, "rustc_a.ll")
    pb = os.path.join(td, "rustc_b.ll")
    pbad = os.path.join(td, "rustc_bad.ll")
    write_ll(pa, ir_a)
    write_ll(pb, ir_b)
    write_ll(pbad, ir_bad)

    rs = run([PEQUIV_CHECK, "--a", pa, "pulse_opt_target", "--b", pb, "pulse_opt_target", "--bytes", "1"])
    assert rs.returncode == 0 and "verdict: OracleEqual" in rs.stdout, (
        f"rustc smt equal: rc={rs.returncode} out={rs.stdout!r} err={rs.stderr!r}"
    )

    rs_bad = run([PEQUIV_CHECK, "--a", pa, "pulse_opt_target", "--b", pbad, "pulse_opt_target", "--bytes", "1"])
    assert rs_bad.returncode == 1 and "verdict: NotEqual" in rs_bad.stdout, (
        f"rustc smt notequal: rc={rs_bad.returncode} out={rs_bad.stdout!r} err={rs_bad.stderr!r}"
    )

    if HAS_CHECKER:
        rc = run([
            sys.executable, COMPARE, "--mode", "checked",
            "--a", pa, "pulse_opt_target",
            "--b", pb, "pulse_opt_target",
            "--bytes", "1",
        ])
        assert rc.returncode == 0 and "verdict: Equal (checked)" in rc.stdout, (
            f"rustc checked equal: rc={rc.returncode} out={rc.stdout!r} err={rc.stderr!r}"
        )

        rc_bad = run([
            sys.executable, COMPARE, "--mode", "checked",
            "--a", pa, "pulse_opt_target",
            "--b", pbad, "pulse_opt_target",
            "--bytes", "1",
        ])
        assert rc_bad.returncode == 1 and "verdict: NotEqual (replayed)" in rc_bad.stdout, (
            f"rustc checked notequal: rc={rc_bad.returncode} out={rc_bad.stdout!r} err={rc_bad.stderr!r}"
        )

    # Asymmetric parameter `nofree` (without function-level `nofree`) must still be Equal on both paths.
    ir_no_fn_nofree_a = (
        "define i32 @asym(ptr nofree readonly %p) unnamed_addr #0 !guid !3 {\n"
        "  %b = load i8, ptr %p, align 1\n"
        "  %r = zext i8 %b to i32\n"
        "  ret i32 %r\n"
        "}\n"
        "attributes #0 = { nounwind willreturn memory(argmem: read) }\n"
        "!3 = !{i64 11}\n"
    )
    ir_no_fn_nofree_b = (
        "define i32 @asym(ptr readonly %p) unnamed_addr #0 {\n"
        "  %b = load i8, ptr %p, align 1\n"
        "  %r = zext i8 %b to i32\n"
        "  ret i32 %r\n"
        "}\n"
        "attributes #0 = { nounwind willreturn memory(argmem: read) }\n"
    )
    p_asym_a = os.path.join(td, "asym_a.ll")
    p_asym_b = os.path.join(td, "asym_b.ll")
    write_ll(p_asym_a, ir_no_fn_nofree_a)
    write_ll(p_asym_b, ir_no_fn_nofree_b)
    r_asym_smt = run([PEQUIV_CHECK, "--a", p_asym_a, "asym", "--b", p_asym_b, "asym", "--bytes", "1"])
    assert r_asym_smt.returncode == 0 and "verdict: OracleEqual" in r_asym_smt.stdout, (
        f"asym smt: rc={r_asym_smt.returncode} out={r_asym_smt.stdout!r} err={r_asym_smt.stderr!r}"
    )
    if HAS_CHECKER:
        r_asym_chk = run([CHECK_PAIR, p_asym_a, "asym", p_asym_b, "asym", "1", "8"])
        assert r_asym_chk.returncode == 0 and "verdict: Equal (checked)" in r_asym_chk.stdout, (
            f"asym checked: rc={r_asym_chk.returncode} out={r_asym_chk.stdout!r} err={r_asym_chk.stderr!r}"
        )

    # UB (input-dependent division by zero) on one side carrying `nofree` + `!guid` must NOT become Equal.
    # Side A returns 1 on all inputs, matching `udiv %z, %z` on every non-zero input so only byte=0 UB separates them.
    ir_ub_a = (
        "define i32 @asym(ptr nofree readonly %p) unnamed_addr #0 !guid !3 {\n"
        "  %b = load i8, ptr %p, align 1\n"
        "  ret i32 1\n"
        "}\n"
        "attributes #0 = { nounwind willreturn memory(argmem: read) }\n"
        "!3 = !{i64 11}\n"
    )
    ir_ub_b = (
        "define i32 @asym(ptr nofree readonly %p) unnamed_addr #0 !guid !4 {\n"
        "  %b = load i8, ptr %p, align 1\n"
        "  %z = zext i8 %b to i32\n"
        "  %q = udiv i32 %z, %z\n"
        "  ret i32 %q\n"
        "}\n"
        "attributes #0 = { nounwind willreturn memory(argmem: read) }\n"
        "!4 = !{i64 22}\n"
    )
    p_ub_a = os.path.join(td, "ub_a.ll")
    p_ub_b = os.path.join(td, "ub_b.ll")
    write_ll(p_ub_a, ir_ub_a)
    write_ll(p_ub_b, ir_ub_b)
    r_ub_smt = run([PEQUIV_CHECK, "--a", p_ub_a, "asym", "--b", p_ub_b, "asym", "--bytes", "1"])
    assert r_ub_smt.returncode == 1 and "verdict: UndefinedB" in r_ub_smt.stdout, (
        f"ub smt: rc={r_ub_smt.returncode} out={r_ub_smt.stdout!r} err={r_ub_smt.stderr!r}"
    )
    if HAS_CHECKER:
        r_ub_chk = run([CHECK_PAIR, p_ub_a, "asym", p_ub_b, "asym", "1", "8"])
        assert (
            r_ub_chk.returncode == 1
            and "verdict: NotEqual (replayed)" in r_ub_chk.stdout
            and "witness: bytes [0]" in r_ub_chk.stdout
        ), f"ub checked: rc={r_ub_chk.returncode} out={r_ub_chk.stdout!r} err={r_ub_chk.stderr!r}"


def test_extra_edge_cases(td: str) -> None:
    cases = [
        (
            "guid_before_attr_group",
            "define i32 @f(ptr nofree readonly %p) !guid !3 #0 {\n  ret i32 0\n}\n"
            "attributes #0 = { nounwind }\n"
            "!3 = !{i64 1}\n",
            "unsupported function attribute '#'",
        ),
        (
            "guid_before_inline_attr",
            "define i32 @f(ptr nofree readonly %p) !guid !3 nounwind {\n  ret i32 0\n}\n"
            "!3 = !{i64 1}\n",
            "unsupported function attribute 'nounwind'",
        ),
        (
            "guid_in_attr_group",
            "define i32 @f(ptr nofree readonly %p) #0 {\n  ret i32 0\n}\n"
            "attributes #0 = { !guid !3 }\n"
            "!3 = !{i64 1}\n",
            "unsupported function attribute '!guid'",
        ),
        (
            "guid_missing_node_brace",
            "define i32 @f(ptr nofree readonly %p) !guid {\n  ret i32 0\n}\n",
            "expected a metadata node after !guid",
        ),
        (
            "guid_bare_bang",
            "define i32 @f(ptr nofree readonly %p) !guid ! {\n  ret i32 0\n}\n",
            "expected a metadata node after !guid",
        ),
        (
            "guid_plain_number",
            "define i32 @f(ptr nofree readonly %p) !guid 3 {\n  ret i32 0\n}\n",
            "expected a metadata node after !guid",
        ),
        (
            "guid_non_bang_with_digits",
            "define i32 @f(ptr nofree readonly %p) !guid x3 {\n  ret i32 0\n}\n",
            "expected a metadata node after !guid",
        ),
        (
            "nofree_on_double",
            "define i32 @f(double nofree %x) {\n  ret i32 0\n}\n",
            "nofree parameter attribute is only supported on pointer parameters",
        ),
        (
            "nofree_on_i64",
            "define i32 @f(i64 nofree %x) {\n  ret i32 0\n}\n",
            "nofree parameter attribute is only supported on pointer parameters",
        ),
    ]
    for name, ir, err_substr in cases:
        p = os.path.join(td, f"edge_{name}.ll")
        write_ll(p, ir)
        rt = run([PEQUIV, "tokens", "--fn", p, "f"])
        assert rt.returncode == 2 and err_substr in rt.stderr, (
            f"edge {name} tokens: expected {err_substr!r}, got rc={rt.returncode} err={rt.stderr!r}"
        )
        rs = run([PEQUIV_CHECK, "--a", p, "f", "--b", p, "f", "--bytes", "1"])
        assert rs.returncode == 2 and "verdict: Unsupported" in rs.stdout and err_substr in (rs.stdout + rs.stderr), (
            f"edge {name} smt: expected {err_substr!r}, got rc={rs.returncode} out={rs.stdout!r} err={rs.stderr!r}"
        )
        if HAS_CHECKER:
            rc = run([CHECK_PAIR, p, "f", p, "f", "1", "8"])
            assert rc.returncode == 3 and "verdict: Refused" in rc.stdout and err_substr in (rc.stdout + rc.stderr), (
                f"edge {name} checked: expected {err_substr!r}, got rc={rc.returncode} out={rc.stdout!r} err={rc.stderr!r}"
            )


def main() -> int:
    if os.environ.get("PEQUIV_REQUIRE_CHECKER") == "1" and not HAS_CHECKER:
        print("FAIL: PEQUIV_REQUIRE_CHECKER=1 but build/pair-checker is missing", file=sys.stderr)
        return 1
    with tempfile.TemporaryDirectory(prefix="pequiv-nofree-") as td:
        test_pict(td)
        test_rustc_issue_regression(td)
        test_extra_edge_cases(td)
    print(f"PASS param-nofree (checked={'yes' if HAS_CHECKER else 'pair-tokens only'})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
