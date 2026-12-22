#!/usr/bin/env python3
"""Trusted Computing Base (TCB) audit gate for PulseEquiv.

Checks:
  1. F* soundness hygiene: zero `admit`, `assume val`, `assume type`,
     `admit_smt_queries`, `unsafe_coerce`, `magic`, or `--lax` in proof/fstar/*.fst*.
  2. Untrusted driver hygiene: tools/driver.ml only prints `Equal (checked)` after
     `Kern.check` and `NotEqual (replayed)` after `Kern.refute`.
  3. Binary freshness: build/pequiv and build/pair-checker are newer than their sources.
  4. Translator fstar <-> tokens exact round-trip (via F* NBE) on f64 and writable
     output buffer modes (single-chunk, multi-chunk, and --out-init zero).
"""

import glob
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PEQUIV = os.environ.get("PEQUIV", os.path.join(ROOT, "build", "pequiv"))
CHECKER = os.path.join(ROOT, "build", "pair-checker")
SPAN_CHECKER = os.path.join(ROOT, "build", "span-checker")
FSTAR = os.environ.get(
    "FSTAR",
    os.path.expanduser("~/.local/share/toolchains/fstar/current/bin/fstar.exe"),
)
FSTAR_CACHE = os.path.join(ROOT, "build", "fstar-cache")

FORBIDDEN_PATTERNS = [
    ("admit", re.compile(r"\bt?admit\w*")),
    ("assume", re.compile(r"\b_?assume\w*")),
    ("unsafe_coerce", re.compile(r"\bunsafe_coerce\b")),
    ("magic", re.compile(r"\b(?:Obj\.)?magic\w*")),
    ("--lax", re.compile(r"--lax\b")),
    ("--warn_error", re.compile(r"--warn_error\b")),
]


def strip_fstar_comments(text):
    """Strip nested (* ... *) comments and // line comments (preserving string literals)."""
    out = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        if depth == 0 and not in_str and text[i] == '"':
            in_str = True
            out.append(text[i])
            i += 1
        elif in_str:
            if text[i] == "\\" and i + 1 < n:
                out.append(text[i : i + 2])
                i += 2
            elif text[i] == '"':
                in_str = False
                out.append(text[i])
                i += 1
            else:
                out.append(text[i])
                i += 1
        elif text[i : i + 2] == "(*":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "*)":
            depth -= 1
            i += 2
        elif depth == 0 and text[i : i + 2] == "//":
            while i < n and text[i] != "\n":
                i += 1
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            if text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def check_fstar_hygiene(fstar_dir=None, root=ROOT):
    if fstar_dir is None:
        fstar_dir = os.path.join(root, "proof", "fstar")
    files = sorted(
        glob.glob(os.path.join(fstar_dir, "*.fst"))
        + glob.glob(os.path.join(fstar_dir, "*.fsti"))
    )
    require(bool(files), f"no F* files found under {fstar_dir}")
    violations = []
    for path in files:
        with open(path, "r", encoding="utf-8") as f:
            stripped = strip_fstar_comments(f.read())
        for label, pat in FORBIDDEN_PATTERNS:
            for m in pat.finditer(stripped):
                line_no = stripped[: m.start()].count("\n") + 1
                violations.append(f"{os.path.relpath(path, root)}:{line_no}: forbidden '{label}'")
    if violations:
        raise RuntimeError("F* soundness hygiene violations:\n  " + "\n  ".join(violations))
    return len(files)


def check_driver_hygiene():
    driver = os.path.join(ROOT, "tools", "driver.ml")
    with open(driver, "r", encoding="utf-8") as f:
        src = f.read()
    eq_hits = [m.start() for m in re.finditer(r"Equal \(checked\)", src)]
    ne_hits = [m.start() for m in re.finditer(r"NotEqual \(replayed\)", src)]
    require(len(eq_hits) == 1, f"expected exactly 1 'Equal (checked)' site in driver.ml, found {len(eq_hits)}")
    require(len(ne_hits) == 1, f"expected exactly 1 'NotEqual (replayed)' site in driver.ml, found {len(ne_hits)}")
    require("Kern.check " in src, "driver.ml must call Kern.check")
    require("Kern.refute " in src, "driver.ml must call Kern.refute")
    # Verify Equal (checked) is directly in the true branch of `let ok = Kern.check ... in`
    # with no rebinding of `ok` and no intervening `else`.
    require(
        re.search(
            r"let\s+ok\s*=\s*Kern\.check\b[^\n]*\n(?:(?!\blet\b|\belse\b).)*?\bif\s+ok\s+then\s*\(\s*print_endline\s+\"verdict:\s+Equal\s+\(checked\)\";\s*exit\s+0\s*\)",
            src,
            re.S,
        )
        is not None,
        "Equal (checked) in driver.ml is not directly in the true branch of Kern.check",
    )
    # Verify NotEqual (replayed) is inside `if Kern.refute ... then begin ... end`
    # with no `end` or `else` closing the true branch before print_endline.
    require(
        re.search(
            r"if\s+Kern\.refute\b[^\n]*\bthen\s+begin\b(?:(?!\bend\b|\belse\b).)*?print_endline\s+\"verdict:\s+NotEqual\s+\(replayed\)\";\s*exit\s+1\s*\n\s*end\b",
            src,
            re.S,
        )
        is not None,
        "NotEqual (replayed) in driver.ml is not directly in the true branch of Kern.refute",
    )
    span_driver = os.path.join(ROOT, "tools", "span-driver.ml")
    with open(span_driver, "r", encoding="utf-8") as f:
        ssrc = f.read()
    seq_hits = [m.start() for m in re.finditer(r"Equal \(checked, every length\)", ssrc)]
    require(len(seq_hits) == 1, f"expected exactly 1 'Equal (checked, every length)' site in span-driver.ml, found {len(seq_hits)}")
    require(
        re.search(
            r"let\s+ok\s*=\s*Kern\.check\b[^\n]*\n(?:(?!\blet\b|\belse\b).)*?\bif\s+ok\s+then\s*\(\s*print_endline\s+\"verdict:\s+Equal\s+\(checked,\s+every\s+length\)\";\s*exit\s+0\s*\)",
            ssrc,
            re.S,
        )
        is not None,
        "Equal (checked, every length) in span-driver.ml is not directly in the true branch of Kern.check",
    )
    for ml in glob.glob(os.path.join(ROOT, "tools", "*.ml")):
        with open(ml, "r", encoding="utf-8") as f:
            require("Obj.magic" not in f.read(), f"forbidden Obj.magic in {os.path.relpath(ml, ROOT)}")


def check_freshness():
    require(os.path.isfile(PEQUIV), f"missing {PEQUIV}")
    require(os.path.isfile(CHECKER), f"missing {CHECKER}")
    require(os.path.isfile(SPAN_CHECKER), f"missing {SPAN_CHECKER}")
    peq_m = os.path.getmtime(PEQUIV)
    for src in [os.path.join(ROOT, "src", "pequiv.c"), os.path.join(ROOT, "src", "attributes.h")]:
        require(os.path.getmtime(src) <= peq_m, f"{PEQUIV} is older than {src}")
    chk_m = os.path.getmtime(CHECKER)
    fstar_srcs = (
        glob.glob(os.path.join(ROOT, "proof", "fstar", "*.fst"))
        + glob.glob(os.path.join(ROOT, "proof", "fstar", "*.fsti"))
    )
    sources = fstar_srcs + [os.path.join(ROOT, "tools", "driver.ml"), os.path.join(ROOT, "tools", "lrat_trim.ml")]
    for src in sources:
        require(os.path.getmtime(src) <= chk_m, f"{CHECKER} is older than {src}")
    schk_m = os.path.getmtime(SPAN_CHECKER)
    span_sources = fstar_srcs + [
        os.path.join(ROOT, "tools", "span-driver.ml"),
        os.path.join(ROOT, "tools", "lrat_trim.ml"),
        os.path.join(ROOT, "tools", "cert_parse.ml"),
    ]
    for src in span_sources:
        require(os.path.getmtime(src) <= schk_m, f"{SPAN_CHECKER} is older than {src}")


def check_fstar_tokens_roundtrip():
    """Prove via F* NBE that `pequiv tokens` decodes to the exact `pequiv fstar` term on f64 & outbuf."""
    cases = []
    with tempfile.TemporaryDirectory(prefix="pequiv-tcb-") as td:
        multi_ll = os.path.join(td, "multi.ll")
        with open(multi_ll, "w", encoding="utf-8") as f:
            f.write(
                'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n\n'
                "define range(i32 0, 2) i32 @multi(i32 %x, ptr %out) {\n"
                "  store i32 %x, ptr %out, align 1\n"
                "  %p4 = getelementptr inbounds i8, ptr %out, i64 4\n"
                "  store i8 7, ptr %p4, align 1\n"
                "  ret i32 1\n"
                "}\n"
            )
        specs = [
            ("f64_lt", os.path.join(ROOT, "test", "fixtures", "f64-order.ll"), "f64_lt", []),
            ("outbuf_void", os.path.join(ROOT, "test", "fixtures", "outbuf-encode.ll"), "encode_u32_le",
             ["--out-param", "0", "--out-bytes", "4"]),
            ("outbuf_multi_zero", multi_ll, "multi",
             ["--out-param", "1", "--out-bytes", "5", "--out-init", "zero"]),
            ("outbuf_multi_sym", multi_ll, "multi",
             ["--out-param", "1", "--out-bytes", "5", "--out-init", "symbolic"]),
        ]
        for label, ll, fn, extra in specs:
            fstar_out = subprocess.check_output([PEQUIV, "fstar", "--fn", ll, fn] + extra, text=True).strip()
            tok_out = subprocess.check_output([PEQUIV, "tokens", "--fn", ll, fn] + extra, text=True).strip()
            tok_list = "; ".join(tok_out.split())
            cases.append((label, fstar_out, tok_list))

        fst_path = os.path.join(td, "TcbRoundtrip.fst")
        lines = [
            "module TcbRoundtrip",
            "open PEquiv.IR",
            "open PEquiv.Decode",
        ]
        for label, fstar_term, tok_list in cases:
            lines.append(f"let f_{label} : func = {fstar_term}")
            lines.append(f"let t_{label} : list nat = [{tok_list}]")
            lines.append(f"let _ = assert_norm (func_of_tokens t_{label} == Some f_{label})")
        with open(fst_path, "w", encoding="utf-8") as f:
            f.write("\n".join(lines) + "\n")

        r = subprocess.run(
            [
                FSTAR,
                "--use_nbe", "true",
                "--include", os.path.join(ROOT, "proof", "fstar"),
                "--include", FSTAR_CACHE,
                "--already_cached", "PEquiv",
                fst_path,
            ],
            capture_output=True,
            text=True,
        )
        require(r.returncode == 0, f"F* round-trip check failed:\n{r.stdout}\n{r.stderr}")
    return len(cases)


def main():
    n_fst = check_fstar_hygiene()
    check_driver_hygiene()
    check_freshness()
    n_rt = check_fstar_tokens_roundtrip()
    print(f"tcb-audit: OK (fstar_modules={n_fst}, zero_admits=true, driver_ok=true, roundtrip_cases={n_rt})")


if __name__ == "__main__":
    main()
