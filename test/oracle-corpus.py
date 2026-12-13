#!/usr/bin/env python3
"""Batch independent-oracle cross-check over test/cases.tsv (OracleEqual and NotEqual cases).

Runs tools/pequiv-oracle.py (official llvm-as + native clang execution + optional alive-tv)
in parallel across the hand-written fixture corpus, independent of the C translator.
"""
import concurrent.futures
import json
import os
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CASES_TSV = os.path.join(ROOT, "test", "cases.tsv")
ORACLE = os.path.join(ROOT, "tools", "pequiv-oracle.py")
PEQUIV = os.environ.get("PEQUIV", os.path.join(ROOT, "build", "pequiv"))


# Fixtures intentionally containing malformed/unsupported LLVM IR functions alongside valid ones
# cannot pass whole-module `llvm-as` validation.
SKIP_MODULES = {"test/fixtures/unsupported.ll"}


def load_cases():
    cases = []
    with open(CASES_TSV) as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("#"):
                continue
            parts = s.split("\t")
            if len(parts) < 5:
                continue
            name, a_spec, b_spec, nbytes, expected = parts[0], parts[1], parts[2], int(parts[3]), parts[4]
            if expected not in ("OracleEqual", "NotEqual"):
                continue
            if ":" not in a_spec or ":" not in b_spec:
                continue
            file_a, fn_a = a_spec.rsplit(":", 1)
            file_b, fn_b = b_spec.rsplit(":", 1)
            if file_a in SKIP_MODULES or file_b in SKIP_MODULES:
                continue
            cases.append((name, os.path.join(ROOT, file_a), fn_a, os.path.join(ROOT, file_b), fn_b, nbytes, expected))
    return cases


def run_one(case, env):
    name, fa, fna, fb, fnb, nbytes, expected = case
    r = subprocess.run(
        [sys.executable, ORACLE, "--mode", "smt", "--a", fa, fna, "--b", fb, fnb, "--bytes", str(nbytes), "--json"],
        capture_output=True,
        text=True,
        env=env,
    )
    try:
        data = json.loads(r.stdout)
    except json.JSONDecodeError:
        return name, False, f"invalid JSON (rc={r.returncode}): {r.stderr.strip() or r.stdout.strip()}", "error", "error"

    llvm_st = data.get("llvm_as", {}).get("status", "unknown")
    native = data.get("native_oracle", {})
    native_st = native.get("status", "unknown")
    ok = r.returncode == 0 and data.get("verdict") == expected and not data.get("contradictions")
    # For deterministic NotEqual pairs executed natively (without non-deterministic freeze),
    # require native execution to actually observe a mismatch on the witness/boundary inputs.
    if ok and expected == "NotEqual" and native_st == "ok":
        has_freeze = ("freeze " in open(fa).read()) or ("freeze " in open(fb).read())
        if not has_freeze and not native.get("mismatches"):
            ok = False
    detail = "" if ok else f"rc={r.returncode} verdict={data.get('verdict')} expected={expected} native={native_st} mismatches={len(native.get('mismatches', []))} contras={data.get('contradictions')}"
    return name, ok, detail, native_st, llvm_st


def main() -> int:
    t0 = time.monotonic()
    cases = load_cases()
    if not cases:
        sys.stderr.write("oracle-corpus: no eligible cases found in test/cases.tsv\n")
        return 1

    env = dict(os.environ, PEQUIV=PEQUIV)
    jobs = int(os.environ.get("TEST_JOBS", "8"))
    passed = 0
    failed = 0
    native_ok = 0
    native_skipped = 0
    llvm_as_ok = 0

    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, jobs)) as ex:
        futs = [ex.submit(run_one, c, env) for c in cases]
        for fut in concurrent.futures.as_completed(futs):
            name, ok, detail, native_st, llvm_st = fut.result()
            if native_st == "ok":
                native_ok += 1
            elif native_st == "skipped":
                native_skipped += 1
            if llvm_st == "ok":
                llvm_as_ok += 1
            if ok:
                passed += 1
            else:
                failed += 1
                print(f"FAIL oracle {name}: {detail}")

    elapsed = time.monotonic() - t0
    print(
        f"oracle-corpus: {passed}/{len(cases)} passed, {failed} failed "
        f"(llvm_as_ok={llvm_as_ok}, native_ok={native_ok}, native_skipped={native_skipped}, {elapsed:.2f}s)"
    )
    return 0 if failed == 0 and llvm_as_ok == len(cases) and native_ok > 0 else 1


if __name__ == "__main__":
    sys.exit(main())
