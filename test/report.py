#!/usr/bin/env python3
"""Tests for tools/pequiv-report.py."""
import hashlib
import json
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPORT = os.path.join(ROOT, "tools", "pequiv-report.py")
PEQUIV = os.environ.get("PEQUIV", os.path.join(ROOT, "build", "pequiv"))
PAIR_CHECKER = os.path.join(ROOT, "build", "pair-checker")


def sha256(path: str) -> str:
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def run_report(args, env=None):
    merged = dict(os.environ, PEQUIV=PEQUIV)
    if env:
        merged.update(env)
    r = subprocess.run([sys.executable, REPORT] + args, capture_output=True, text=True, env=merged)
    return r.returncode, json.loads(r.stdout)


def main() -> int:
    basic = os.path.join(ROOT, "test", "fixtures", "basic.ll")
    fails = 0
    passed = 0

    # 1. OracleEqual
    rc, rep = run_report(["--mode", "smt", "--a", basic, "ret_b0", "--b", basic, "ret_b0", "--bytes", "1"])
    if (
        rc == 0
        and rep["verdict"] == "OracleEqual"
        and rep["checked"] is False
        and rep["proof_checked"] is False
        and rep["exit_code"] == 0
        and rep["contract"] == {"bytes": 1, "alignment": 16, "shared_input_buffer": True}
        and rep["side_a"]["sha256"] == sha256(basic)
        and rep["side_b"]["sha256"] == sha256(basic)
    ):
        passed += 1
    else:
        print(f"FAIL OracleEqual: rc={rc} rep={rep}")
        fails += 1

    # 2. NotEqual + --out file
    with tempfile.TemporaryDirectory(prefix="pequiv-report-") as tmp:
        out_path = os.path.join(tmp, "out.json")
        ll = os.path.join(tmp, "diff.ll")
        with open(ll, "w") as f:
            f.write(
                'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n'
                "define i8 @f1(ptr %p) {\n  %x = load i8, ptr %p, align 1\n  ret i8 %x\n}\n"
                "define i8 @f2(ptr %p) {\n  %x = load i8, ptr %p, align 1\n  %y = xor i8 %x, 1\n  ret i8 %y\n}\n"
                "define i8 @bad(ptr %p) #0 {\n  ret i8 0\n}\n"
                "attributes #0 = { noreturn }\n"
            )
        r = subprocess.run(
            [sys.executable, REPORT, "--mode", "smt", "--a", ll, "f1", "--b", ll, "f2", "--bytes", "1", "--out", out_path],
            capture_output=True,
            text=True,
            env=dict(os.environ, PEQUIV=PEQUIV),
        )
        rep = json.loads(open(out_path).read())
        if r.returncode == 1 and rep["verdict"] == "NotEqual" and rep["checked"] is False:
            passed += 1
        else:
            print(f"FAIL NotEqual: rc={r.returncode} rep={rep}")
            fails += 1

        # 3. Unsupported
        rc, rep = run_report(["--mode", "smt", "--a", ll, "f1", "--b", ll, "bad", "--bytes", "1"])
        if rc == 2 and rep["verdict"] == "Unsupported" and rep["checked"] is False:
            passed += 1
        else:
            print(f"FAIL Unsupported: rc={rc} rep={rep}")
            fails += 1

        # 4. Unknown (solver crash)
        rc, rep = run_report(
            ["--mode", "smt", "--a", ll, "f1", "--b", ll, "f1", "--bytes", "1"],
            env={"Z3_EXE": "/usr/bin/false"},
        )
        if rc == 3 and rep["verdict"].startswith("Unknown") and rep["checked"] is False:
            passed += 1
        else:
            print(f"FAIL Unknown: rc={rc} rep={rep}")
            fails += 1

        # 5. Checked mode (when pair-checker is built)
        if os.path.isfile(PAIR_CHECKER):
            rc, rep = run_report(["--mode", "checked", "--a", ll, "f1", "--b", ll, "f1", "--bytes", "1", "--fuel", "8"])
            if rc == 0 and rep["verdict"] == "Equal (checked)" and rep["checked"] is True and rep["proof_checked"] is True:
                passed += 1
            else:
                print(f"FAIL checked Equal: rc={rc} rep={rep}")
                fails += 1

            rc, rep = run_report(["--mode", "checked", "--a", ll, "f1", "--b", ll, "f2", "--bytes", "1", "--fuel", "8"])
            if rc == 1 and rep["verdict"] == "NotEqual (replayed)" and rep["checked"] is False:
                passed += 1
            else:
                print(f"FAIL checked NotEqual: rc={rc} rep={rep}")
                fails += 1

    print(f"report: passed={passed}, failed={fails}")
    return 0 if fails == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
