#!/usr/bin/env python3
"""Tests for input-pointer contract enforcement and parameter-level `readnone` attribute.

Covers:
  - All PICT rows in verification/pict/pointer_contract.tsv
  - All PICT rows in verification/pict/param_readnone.tsv
  - Regression 1: Clang -O2 two-pointer function via pequiv-compare.py --mode checked
    returns Refused (exit 3), never NotEqual (replayed)
  - Regression 2: Clang -O2 unused-pointer function (`readnone`) with --bytes 0
    returns Equal (checked) (exit 0)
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


def make_pointer_ir(n_in_ptrs: int, has_out: bool) -> tuple[str, list[str]]:
    """Return (IR text for @fn, out_flags)."""
    params = [f"ptr %in{i}" for i in range(n_in_ptrs)]
    out_flags = []
    if has_out:
        out_idx = len(params)
        params.append("ptr %out")
        out_flags = ["--out-param", str(out_idx), "--out-bytes", "1"]
        body = "  store i8 7, ptr %out, align 1\n  ret i32 1\n"
    else:
        body = "  ret i32 1\n"
    sig = ", ".join(params)
    ir = f"define i32 @fn({sig}) {{\n{body}}}\n"
    return ir, out_flags


def test_pointer_contract_pict(td: str) -> None:
    tsv = os.path.join(ROOT, "verification", "pict", "pointer_contract.tsv")
    with open(tsv, newline="", encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    assert len(rows) > 0, "empty pointer_contract.tsv"

    for i, row in enumerate(rows):
        n_in = int(row["INPUT_PTRS"])
        has_out = row["OUT_BUF"] == "out_param"
        path = row["PATH"]
        side = row["SIDE"]
        label = f"ptr_pict[{i}]: in={n_in} out={row['OUT_BUF']} path={path} side={side}"

        ir_b, out_flags = make_pointer_ir(n_in, has_out)
        if side == "b_only":
            ir_a, out_flags_a = make_pointer_ir(1, has_out)
            # For b_only with out_param, out_param index differs between A and B;
            # keep out_param at index 0 so both sides share out_param index.
            if has_out:
                ir_a = "define i32 @fn(ptr %out, ptr %in0) {\n  store i8 7, ptr %out, align 1\n  ret i32 1\n}\n"
                ir_b = "define i32 @fn(ptr %out, ptr %in0, ptr %in1) {\n  store i8 7, ptr %out, align 1\n  ret i32 1\n}\n"
                out_flags = ["--out-param", "0", "--out-bytes", "1"]
            else:
                out_flags = out_flags_a
        else:
            ir_a = ir_b

        pa = os.path.join(td, f"ptr_{i}_a.ll")
        pb = os.path.join(td, f"ptr_{i}_b.ll")
        write_ll(pa, ir_a)
        write_ll(pb, ir_b)

        if path == "smt":
            expect_ok = (n_in == 1)
            r = run([PEQUIV_CHECK, "--a", pa, "fn", "--b", pb, "fn", "--bytes", "1"])
            if expect_ok:
                assert r.returncode == 0 and "verdict: OracleEqual" in r.stdout, f"{label}: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}"
            else:
                assert r.returncode == 2 and "verdict: Unsupported" in r.stdout and "pointer" in (r.stdout + r.stderr), (
                    f"{label}: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}"
                )
        else:
            expect_ok = (n_in <= 1)
            oa = os.path.join(td, f"ptr_{i}_a.tok")
            ob = os.path.join(td, f"ptr_{i}_b.tok")
            rt = run([PEQUIV, "pair-tokens", "--a", pa, "fn", "--b", pb, "fn", "--out-a", oa, "--out-b", ob] + out_flags)
            if expect_ok:
                assert rt.returncode == 0, f"{label} (pair-tokens): rc={rt.returncode} err={rt.stderr!r}"
            else:
                assert rt.returncode == 2 and "at most one input pointer" in rt.stderr, (
                    f"{label} (pair-tokens): expected rc=2 at most one input pointer, got rc={rt.returncode} err={rt.stderr!r}"
                )
            if HAS_CHECKER:
                rc = run([CHECK_PAIR, pa, "fn", pb, "fn", "1", "8"] + out_flags)
                if expect_ok:
                    assert rc.returncode == 0 and "verdict: Equal (checked)" in rc.stdout, (
                        f"{label} (check-pair): rc={rc.returncode} out={rc.stdout!r} err={rc.stderr!r}"
                    )
                else:
                    assert rc.returncode == 3 and "verdict: Refused" in rc.stdout and "at most one input pointer" in rc.stdout, (
                        f"{label} (check-pair): expected rc=3 Refused, got rc={rc.returncode} out={rc.stdout!r} err={rc.stderr!r}"
                    )


def make_readnone_ir(target: str, access: str, alloca: str) -> tuple[str, list[str], bool]:
    """Return (IR text for @fn, out_flags, should_accept)."""
    need_out = (target == "out_ptr") or (access in ("load_out", "store_out"))
    if target == "in_ptr":
        p_in = "ptr readnone %in"
        p_out = "ptr %out"
        p_scalar = "i32 %x"
    elif target == "out_ptr":
        p_in = "ptr %in"
        p_out = "ptr readnone %out"
        p_scalar = "i32 %x"
    else:
        p_in = "ptr %in"
        p_out = "ptr %out"
        p_scalar = "i32 readnone %x"

    params = [p_in]
    out_flags = []
    if need_out:
        params.append(p_out)
        # Use --out-init zero so load_out or untouched out_ptr is well-defined when accepted.
        out_flags = ["--out-param", "1", "--out-bytes", "1", "--out-init", "zero"]
    if target == "non_ptr":
        params.append(p_scalar)

    lines = []
    if alloca == "with_alloca":
        lines.append("  %slot = alloca i8, align 1")
        lines.append("  store i8 3, ptr %slot, align 1")
        lines.append("  %sv = load i8, ptr %slot, align 1")
        base_ret = "%sv"
    else:
        base_ret = "1"

    if access == "none":
        lines.append(f"  ret i8 {base_ret}")
    elif access == "load_in":
        lines.append("  %b = load i8, ptr %in, align 1")
        lines.append("  ret i8 %b")
    elif access == "load_out":
        lines.append("  %b = load i8, ptr %out, align 1")
        lines.append("  ret i8 %b")
    elif access == "store_out":
        lines.append("  store i8 5, ptr %out, align 1")
        lines.append(f"  ret i8 {base_ret}")
    else:
        raise ValueError(f"unknown access {access}")

    if target == "non_ptr":
        should_accept = False
    elif target == "in_ptr":
        should_accept = (access != "load_in")
    else:  # out_ptr
        should_accept = (access not in ("load_out", "store_out"))

    ir = f"define i8 @fn({', '.join(params)}) {{\n" + "\n".join(lines) + "\n}\n"
    return ir, out_flags, should_accept


def test_readnone_pict(td: str) -> None:
    tsv = os.path.join(ROOT, "verification", "pict", "param_readnone.tsv")
    with open(tsv, newline="", encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    assert len(rows) > 0, "empty param_readnone.tsv"

    for i, row in enumerate(rows):
        target = row["TARGET"]
        access = row["ACCESS"]
        alloca = row["ALLOCA"]
        path = row["PATH"]
        label = f"rn_pict[{i}]: target={target} access={access} alloca={alloca} path={path}"

        ir, out_flags, should_accept = make_readnone_ir(target, access, alloca)
        p = os.path.join(td, f"rn_{i}.ll")
        write_ll(p, ir)

        if path == "smt":
            r = run([PEQUIV_CHECK, "--a", p, "fn", "--b", p, "fn", "--bytes", "1"])
            if should_accept:
                assert r.returncode == 0 and "verdict: OracleEqual" in r.stdout, f"{label}: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}"
            else:
                assert r.returncode == 2 and "verdict: Unsupported" in r.stdout and "readnone" in (r.stdout + r.stderr), (
                    f"{label}: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}"
                )
        else:
            oa = os.path.join(td, f"rn_{i}_a.tok")
            ob = os.path.join(td, f"rn_{i}_b.tok")
            rt = run([PEQUIV, "pair-tokens", "--a", p, "fn", "--b", p, "fn", "--out-a", oa, "--out-b", ob] + out_flags)
            if should_accept:
                assert rt.returncode == 0, f"{label} (pair-tokens): rc={rt.returncode} err={rt.stderr!r}"
            else:
                assert rt.returncode == 2 and "readnone" in rt.stderr, (
                    f"{label} (pair-tokens): expected rc=2 readnone, got rc={rt.returncode} err={rt.stderr!r}"
                )
            if HAS_CHECKER:
                rc = run([CHECK_PAIR, p, "fn", p, "fn", "1", "8"] + out_flags)
                if should_accept:
                    assert rc.returncode == 0 and "verdict: Equal (checked)" in rc.stdout, (
                        f"{label} (check-pair): rc={rc.returncode} out={rc.stdout!r} err={rc.stderr!r}"
                    )
                else:
                    assert rc.returncode == 3 and "verdict: Refused" in rc.stdout and "readnone" in rc.stdout, (
                        f"{label} (check-pair): expected rc=3 Refused, got rc={rc.returncode} out={rc.stdout!r} err={rc.stderr!r}"
                    )


def test_issue_regressions(td: str) -> None:
    """Reproduce both reported issues using real clang -O2 -fno-strict-aliasing output."""
    # Regression 1: two-pointer function in checked mode must be Refused (exit 3), not NotEqual (replayed).
    two_ptr_c = """
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>
bool same_clause(const uint8_t *a, const uint8_t *b, size_t n) {
  for (size_t i = 0; i < 4; i++) {
    if (i < n && a[i] != b[i]) return false;
  }
  return true;
}
bool eq_opt(const uint8_t *a, const uint8_t *b, size_t n) {
  (void)a; (void)b; (void)n;
  return false;
}
"""
    two_ptr_ll = os.path.join(td, "two_ptr.ll")
    r = run([CLANG, "-O2", "-fno-strict-aliasing", "-S", "-emit-llvm", "-x", "c", "-", "-o", two_ptr_ll], input=two_ptr_c)
    assert r.returncode == 0, f"clang failed: {r.stderr}"

    # SMT mode: Unsupported (exit 2)
    rs = run([sys.executable, COMPARE, "--mode", "smt", "--a", two_ptr_ll, "same_clause", "--b", two_ptr_ll, "eq_opt", "--bytes", "16"])
    assert rs.returncode == 2 and "verdict: Unsupported" in rs.stdout, f"two_ptr smt: rc={rs.returncode} out={rs.stdout!r} err={rs.stderr!r}"

    # pair-tokens: exit 2
    rt = run([PEQUIV, "pair-tokens", "--a", two_ptr_ll, "same_clause", "--b", two_ptr_ll, "eq_opt",
              "--out-a", os.path.join(td, "tp_a.tok"), "--out-b", os.path.join(td, "tp_b.tok")])
    assert rt.returncode == 2 and "at most one input pointer" in rt.stderr, f"two_ptr pair-tokens: rc={rt.returncode} err={rt.stderr!r}"

    if HAS_CHECKER:
        rc = run([sys.executable, COMPARE, "--mode", "checked", "--a", two_ptr_ll, "same_clause", "--b", two_ptr_ll, "eq_opt", "--bytes", "16"])
        assert rc.returncode == 3 and "verdict: Refused" in rc.stdout and "NotEqual" not in rc.stdout, (
            f"two_ptr checked: expected Refused (rc=3), got rc={rc.returncode} out={rc.stdout!r} err={rc.stderr!r}"
        )

    # Regression 2: --bytes 0 with unused pointer parameter receiving clang -O2 `readnone` attribute.
    rn_c = """
#include <stdint.h>
uint32_t eq_ref(const uint8_t *buf) { (void)buf; return 1u; }
uint32_t eq_opt(const uint8_t *buf) { (void)buf; return 2u - 1u; }
"""
    rn_ll = os.path.join(td, "rn_zero.ll")
    r = run([CLANG, "-O2", "-fno-strict-aliasing", "-S", "-emit-llvm", "-x", "c", "-", "-o", rn_ll], input=rn_c)
    assert r.returncode == 0, f"clang failed: {r.stderr}"
    with open(rn_ll, encoding="utf-8") as f:
        ir_txt = f.read()
    assert "readnone" in ir_txt, f"expected clang -O2 to emit readnone parameter attr:\n{ir_txt}"

    rt2 = run([PEQUIV, "pair-tokens", "--a", rn_ll, "eq_ref", "--b", rn_ll, "eq_opt",
               "--out-a", os.path.join(td, "rn_a.tok"), "--out-b", os.path.join(td, "rn_b.tok")])
    assert rt2.returncode == 0, f"rn_zero pair-tokens failed: rc={rt2.returncode} err={rt2.stderr!r}"

    if HAS_CHECKER:
        rc2 = run([sys.executable, COMPARE, "--mode", "checked", "--a", rn_ll, "eq_ref", "--b", rn_ll, "eq_opt", "--bytes", "0"])
        assert rc2.returncode == 0 and "verdict: Equal (checked)" in rc2.stdout, (
            f"rn_zero checked: expected Equal (checked), got rc={rc2.returncode} out={rc2.stdout!r} err={rc2.stderr!r}"
        )


def test_extra_edge_cases(td: str) -> None:
    """Conflicting parameter attributes, GEP/PHI/memset propagation, and two-ptr with readnone."""
    # 1. Conflicting parameter attributes with `readnone` in both orders (input and output params).
    conflicts = [
        ("in_rn_ro", "define i8 @f(ptr readnone readonly %p) {\n  ret i8 0\n}\n", []),
        ("in_ro_rn", "define i8 @f(ptr readonly readnone %p) {\n  ret i8 0\n}\n", []),
        ("out_rn_ro", "define i8 @f(ptr readnone readonly %out) {\n  ret i8 0\n}\n", ["--out-param", "0", "--out-bytes", "1", "--out-init", "zero"]),
        ("out_ro_rn", "define i8 @f(ptr readonly readnone %out) {\n  ret i8 0\n}\n", ["--out-param", "0", "--out-bytes", "1", "--out-init", "zero"]),
        ("out_rn_wo", "define i8 @f(ptr readnone writeonly %out) {\n  ret i8 0\n}\n", ["--out-param", "0", "--out-bytes", "1", "--out-init", "zero"]),
        ("out_wo_rn", "define i8 @f(ptr writeonly readnone %out) {\n  ret i8 0\n}\n", ["--out-param", "0", "--out-bytes", "1", "--out-init", "zero"]),
        ("out_rn_wr", "define i8 @f(ptr readnone writable %out) {\n  ret i8 0\n}\n", ["--out-param", "0", "--out-bytes", "1", "--out-init", "zero"]),
        ("out_wr_rn", "define i8 @f(ptr writable readnone %out) {\n  ret i8 0\n}\n", ["--out-param", "0", "--out-bytes", "1", "--out-init", "zero"]),
        ("out_rn_init", "define void @f(ptr readnone initializes((0, 1)) %out) {\n  ret void\n}\n", ["--out-param", "0", "--out-bytes", "1", "--out-init", "poison"]),
        ("out_init_rn", "define void @f(ptr initializes((0, 1)) readnone %out) {\n  ret void\n}\n", ["--out-param", "0", "--out-bytes", "1", "--out-init", "poison"]),
    ]
    for name, ir, flags in conflicts:
        p = os.path.join(td, f"{name}.ll")
        write_ll(p, ir)
        r = run([PEQUIV, "tokens", "--fn", p, "f"] + flags)
        assert r.returncode == 2 and "conflicting parameter attributes" in r.stderr, (
            f"conflict {name}: expected rc=2 conflicting parameter attributes, got rc={r.returncode} err={r.stderr!r}"
        )

    # 2. Indirect loads through GEP and PHI from readnone input pointer must be refused.
    gep_in = os.path.join(td, "rn_gep_in.ll")
    write_ll(
        gep_in,
        "define i8 @f(ptr readnone %p) {\n"
        "  %q = getelementptr inbounds i8, ptr %p, i64 1\n"
        "  %r = getelementptr inbounds i8, ptr %q, i64 1\n"
        "  %v = load i8, ptr %r, align 1\n"
        "  ret i8 %v\n"
        "}\n",
    )
    r = run([PEQUIV, "tokens", "--fn", gep_in, "f"])
    assert r.returncode == 2 and "readnone" in r.stderr, f"rn_gep_in: rc={r.returncode} err={r.stderr!r}"

    phi_in = os.path.join(td, "rn_phi_in.ll")
    write_ll(
        phi_in,
        "define i8 @f(ptr readnone %p, i1 %c) {\n"
        "entry:\n"
        "  br i1 %c, label %t, label %e\n"
        "t:\n"
        "  %q = getelementptr inbounds i8, ptr %p, i64 1\n"
        "  br label %m\n"
        "e:\n"
        "  br label %m\n"
        "m:\n"
        "  %ptr = phi ptr [ %q, %t ], [ %p, %e ]\n"
        "  %v = load i8, ptr %ptr, align 1\n"
        "  ret i8 %v\n"
        "}\n",
    )
    r = run([PEQUIV, "tokens", "--fn", phi_in, "f"])
    assert r.returncode == 2 and "readnone" in r.stderr, f"rn_phi_in: rc={r.returncode} err={r.stderr!r}"

    # 3. GEP store and non-zero llvm.memset to readnone output pointer must be refused.
    gep_out = os.path.join(td, "rn_gep_out.ll")
    write_ll(
        gep_out,
        "define void @f(ptr readnone %out) {\n"
        "  %q = getelementptr inbounds i8, ptr %out, i64 1\n"
        "  store i8 1, ptr %q, align 1\n"
        "  ret void\n"
        "}\n",
    )
    r = run([PEQUIV, "tokens", "--fn", gep_out, "f", "--out-param", "0", "--out-bytes", "4", "--out-init", "zero"])
    assert r.returncode == 2 and "readnone" in r.stderr, f"rn_gep_out: rc={r.returncode} err={r.stderr!r}"

    memset_out = os.path.join(td, "rn_memset_out.ll")
    write_ll(
        memset_out,
        "declare void @llvm.memset.p0.i64(ptr nocapture writeonly, i8, i64, i1 immarg)\n"
        "define void @f(ptr readnone %out) {\n"
        "  call void @llvm.memset.p0.i64(ptr align 1 %out, i8 0, i64 4, i1 false)\n"
        "  ret void\n"
        "}\n",
    )
    r = run([PEQUIV, "tokens", "--fn", memset_out, "f", "--out-param", "0", "--out-bytes", "4", "--out-init", "zero"])
    assert r.returncode == 2 and "readnone" in r.stderr, f"rn_memset_out: rc={r.returncode} err={r.stderr!r}"

    # 4. Two input pointers where one is unused `readnone` must still be Refused for pointer count.
    two_one_rn = os.path.join(td, "two_one_rn.ll")
    write_ll(
        two_one_rn,
        "define i8 @f(ptr %a, ptr readnone %b) {\n"
        "  %v = load i8, ptr %a, align 1\n"
        "  ret i8 %v\n"
        "}\n",
    )
    r = run([PEQUIV, "pair-tokens", "--a", two_one_rn, "f", "--b", two_one_rn, "f",
             "--out-a", os.path.join(td, "t2a.tok"), "--out-b", os.path.join(td, "t2b.tok")])
    assert r.returncode == 2 and "at most one input pointer" in r.stderr, f"two_one_rn: rc={r.returncode} err={r.stderr!r}"
    if HAS_CHECKER:
        rc = run([CHECK_PAIR, two_one_rn, "f", two_one_rn, "f", "1", "8"])
        assert rc.returncode == 3 and "verdict: Refused" in rc.stdout and "at most one input pointer" in rc.stdout, (
            f"two_one_rn checked: rc={rc.returncode} out={rc.stdout!r}"
        )


    # 5. Cross-parameter independence: readnone on input ptr + writeonly on output ptr must be accepted.
    cross_ok = os.path.join(td, "cross_rn_wo.ll")
    write_ll(
        cross_ok,
        "define void @f(ptr readnone %in, ptr writeonly %out) {\n"
        "  store i8 42, ptr %out, align 1\n"
        "  ret void\n"
        "}\n",
    )
    r = run([PEQUIV, "tokens", "--fn", cross_ok, "f", "--out-param", "1", "--out-bytes", "1", "--out-init", "poison"])
    assert r.returncode == 0, f"cross_rn_wo: expected rc=0, got rc={r.returncode} err={r.stderr!r}"
    if HAS_CHECKER:
        rc = run([CHECK_PAIR, cross_ok, "f", cross_ok, "f", "0", "8", "--out-param", "1", "--out-bytes", "1", "--out-init", "poison"])
        assert rc.returncode == 0 and "verdict: Equal (checked)" in rc.stdout, (
            f"cross_rn_wo checked: rc={rc.returncode} out={rc.stdout!r}"
        )

    # 6. Plain input load without readnone (!any path in resolve_slots) must stay accepted.
    plain_load = os.path.join(td, "plain_load.ll")
    write_ll(
        plain_load,
        "define i8 @f(ptr %in) {\n"
        "  %v = load i8, ptr %in, align 1\n"
        "  ret i8 %v\n"
        "}\n",
    )
    r = run([PEQUIV, "tokens", "--fn", plain_load, "f"])
    assert r.returncode == 0, f"plain_load: expected rc=0, got rc={r.returncode} err={r.stderr!r}"


def main() -> int:
    if os.environ.get("PEQUIV_REQUIRE_CHECKER") == "1" and not HAS_CHECKER:
        print("FAIL: PEQUIV_REQUIRE_CHECKER=1 but build/pair-checker is missing", file=sys.stderr)
        return 1
    with tempfile.TemporaryDirectory(prefix="pequiv-ptr-rn-") as td:
        test_pointer_contract_pict(td)
        test_readnone_pict(td)
        test_issue_regressions(td)
        test_extra_edge_cases(td)
    print(f"PASS pointer-readnone (checked={'yes' if HAS_CHECKER else 'pair-tokens only'})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
