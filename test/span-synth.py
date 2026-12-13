#!/usr/bin/env python3
"""Tests for tools/span-synth.py (automatic Span certificate synthesis + verification)."""
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SYNTH = os.path.join(ROOT, "tools", "span-synth.py")
EMIT_SPAN = os.path.join(ROOT, "scripts", "emit-span-ir.sh")
SRC = os.path.join(ROOT, "test", "span", "ascii-ptr.c")
FSTAR_CACHE = os.path.join(ROOT, "build", "fstar-cache", "PEquiv.Verdict.Span.fst.checked")


def main() -> int:
    fails = 0
    passed = 0

    with tempfile.TemporaryDirectory(prefix="pequiv-span-synth-test-") as tmp:
        idx_ll = os.path.join(tmp, "idx.ll")
        ptr_ll = os.path.join(tmp, "ptr.ll")
        bad_ll = os.path.join(tmp, "bad.ll")
        for fn, out in [("ascii_index", idx_ll), ("ascii_ptr", ptr_ll), ("ascii_ptr_short", bad_ll)]:
            r = subprocess.run([EMIT_SPAN, "--source", SRC, "--fn", fn, "--target", "arm64-apple-macos14", "-o", out],
                               capture_output=True, text=True)
            if r.returncode != 0:
                print(f"FAIL emit {fn}: {r.stderr}")
                return 1

        # 1. --dry-run synthesizes a valid-looking F* certificate candidate
        r = subprocess.run([sys.executable, SYNTH, "--a", idx_ll, "pequiv_entry", "--b", ptr_ll, "pequiv_entry", "--dry-run"],
                           capture_output=True, text=True)
        if r.returncode == 0 and "let cut_0 : cut =" in r.stdout and "PEquiv.Span.Thm.cert" in r.stdout:
            passed += 1
        else:
            print(f"FAIL dry-run: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}")
            fails += 1

        # 2. Full synthesis + F* LRAT verification when F* cache is present
        if os.path.isfile(FSTAR_CACHE):
            out_cert = os.path.join(tmp, "verified.cert.fst")
            r = subprocess.run(
                [sys.executable, SYNTH, "--a", idx_ll, "pequiv_entry", "--b", ptr_ll, "pequiv_entry", "--out", out_cert],
                capture_output=True, text=True,
            )
            if r.returncode == 0 and "verdict: Equal (checked, every length)" in r.stdout and os.path.isfile(out_cert):
                passed += 1
            else:
                print(f"FAIL verified synth: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}")
                fails += 1

            # 3. Mutant (ascii_ptr_short) must NOT prove Equal and must NOT write --out
            bad_cert = os.path.join(tmp, "bad.cert.fst")
            r = subprocess.run(
                [sys.executable, SYNTH, "--a", idx_ll, "pequiv_entry", "--b", bad_ll, "pequiv_entry", "--out", bad_cert],
                capture_output=True, text=True,
            )
            if r.returncode != 0 and "Equal (checked" not in r.stdout and not os.path.exists(bad_cert):
                passed += 1
            else:
                print(f"FAIL mutant synth: rc={r.returncode} out={r.stdout!r} exists={os.path.exists(bad_cert)}")
                fails += 1

    print(f"span-synth: passed={passed}, failed={fails}")
    return 0 if fails == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
