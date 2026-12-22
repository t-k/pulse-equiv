#!/usr/bin/env python3
"""Record a machine-readable JSON verification report from the existing PulseEquiv CLI.

The verdict and exit code are taken verbatim from `scripts/pequiv-check` (smt mode)
or `tools/check-pair.sh` (checked mode). This wrapper does not widen any guarantee.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from datetime import datetime, timezone

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def git_revision(root: str) -> tuple[str, bool]:
    rev = "unknown"
    dirty = False
    try:
        r = subprocess.run(["git", "-C", root, "rev-parse", "HEAD"], capture_output=True, text=True, check=False)
        if r.returncode == 0:
            rev = r.stdout.strip()
        s = subprocess.run(["git", "-C", root, "status", "--porcelain"], capture_output=True, text=True, check=False)
        if s.returncode == 0:
            dirty = bool(s.stdout.strip())
    except OSError:
        pass
    return rev, dirty


def parse_verdict(output: str) -> str:
    verdict = "Unknown"
    for line in output.splitlines():
        m = re.match(r"^verdict:\s*(.+?)\s*$", line)
        if m:
            verdict = m.group(1)
    return verdict


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Emit JSON verification record for a PulseEquiv check.")
    ap.add_argument("--mode", choices=["smt", "checked"], default="smt")
    ap.add_argument("--a", nargs=2, metavar=("FILE", "FN"), required=True)
    ap.add_argument("--b", nargs=2, metavar=("FILE", "FN"), required=True)
    ap.add_argument("--bytes", type=int, required=True)
    ap.add_argument("--fuel", type=int, default=64, help="Checked-mode fuel (ignored in smt mode)")
    ap.add_argument("--timeout", type=int, default=60, help="SMT-mode timeout in seconds")
    ap.add_argument("--out", help="Write JSON report to this file instead of stdout")
    args = ap.parse_args(argv)

    file_a, fn_a = args.a
    file_b, fn_b = args.b
    def _pick_exe(rel_build, rel_bin):
        p_build = os.path.join(ROOT, rel_build)
        p_bin = os.path.join(ROOT, rel_bin)
        if os.path.isfile(p_build) and os.access(p_build, os.X_OK):
            return p_build
        if os.path.isfile(p_bin) and os.access(p_bin, os.X_OK):
            return p_bin
        return p_build

    default_pequiv = _pick_exe(os.path.join("build", "pequiv"), os.path.join("bin", "pequiv"))
    pequiv_bin = os.environ.get("PEQUIV", default_pequiv)
    pair_checker = _pick_exe(os.path.join("build", "pair-checker"), os.path.join("bin", "pair-checker"))

    # Hash inputs and binaries before running the checker so the record matches what ran.
    sha_a = sha256_file(file_a) if os.path.isfile(file_a) else None
    sha_b = sha256_file(file_b) if os.path.isfile(file_b) else None

    if args.mode == "smt":
        cmd = [
            os.path.join(ROOT, "scripts", "pequiv-check"),
            "--a", file_a, fn_a,
            "--b", file_b, fn_b,
            "--bytes", str(args.bytes),
            "--timeout", str(args.timeout),
        ]
        translator_bin = pequiv_bin
        checker_bin = pequiv_bin
    else:
        cmd = [
            os.path.join(ROOT, "tools", "check-pair.sh"),
            file_a, fn_a,
            file_b, fn_b,
            str(args.bytes),
            str(args.fuel),
        ]
        # tools/check-pair.sh always invokes build/pequiv.
        translator_bin = default_pequiv
        checker_bin = pair_checker

    resolved_translator = translator_bin if os.path.isfile(translator_bin) else shutil.which(translator_bin)
    resolved_checker = checker_bin if os.path.isfile(checker_bin) else shutil.which(checker_bin)
    sha_translator = sha256_file(resolved_translator) if resolved_translator and os.path.isfile(resolved_translator) else None
    sha_checker = sha256_file(resolved_checker) if resolved_checker and os.path.isfile(resolved_checker) else None
    rev, dirty = git_revision(ROOT)

    proc = subprocess.run(cmd, capture_output=True, text=True)
    combined = proc.stdout + (("\n" + proc.stderr) if proc.stderr else "")
    verdict = parse_verdict(proc.stdout)
    is_checked_equal = args.mode == "checked" and proc.returncode == 0 and verdict == "Equal (checked)"

    contract = {"bytes": args.bytes, "alignment": 16, "shared_input_buffer": True}
    if args.mode == "checked":
        contract["fuel"] = args.fuel
        contract["footprint"] = os.environ.get("PEQUIV_FOOTPRINT") or None

    report = {
        "schema_version": 1,
        "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "mode": args.mode,
        "verdict": verdict,
        "checked": is_checked_equal,
        "proof_checked": is_checked_equal,
        "exit_code": proc.returncode,
        "contract": contract,
        "side_a": {
            "file": file_a,
            "function": fn_a,
            "sha256": sha_a,
        },
        "side_b": {
            "file": file_b,
            "function": fn_b,
            "sha256": sha_b,
        },
        "translator_revision": rev,
        "translator_dirty": dirty,
        "translator_sha256": sha_translator,
        "checker_sha256": sha_checker,
        "raw_output": combined.strip(),
    }

    payload = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.out:
        with open(args.out, "w") as f:
            f.write(payload)
    else:
        sys.stdout.write(payload)
    return proc.returncode


if __name__ == "__main__":
    sys.exit(main())
