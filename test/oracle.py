#!/usr/bin/env python3
"""Tests for tools/pequiv-oracle.py."""
import json
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ORACLE = os.path.join(ROOT, "tools", "pequiv-oracle.py")
PEQUIV = os.environ.get("PEQUIV", os.path.join(ROOT, "build", "pequiv"))


def run_oracle(args):
    env = dict(os.environ, PEQUIV=PEQUIV)
    return subprocess.run([sys.executable, ORACLE] + args, capture_output=True, text=True, env=env)


def main() -> int:
    fails = 0
    passed = 0

    with tempfile.TemporaryDirectory(prefix="pequiv-oracle-test-") as tmp:
        good = os.path.join(tmp, "good.ll")
        with open(good, "w") as f:
            f.write(
                'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n'
                "define i8 @id(ptr %p) {\n  %x = load i8, ptr %p, align 1\n  ret i8 %x\n}\n"
                "define i8 @id2(ptr %p) {\n  %x = load i8, ptr %p, align 1\n  %y = xor i8 %x, 0\n  ret i8 %y\n}\n"
                "define i8 @flip(ptr %p) {\n  %x = load i8, ptr %p, align 1\n  %y = xor i8 %x, 1\n  ret i8 %y\n}\n"
            )

        # 1. Equal pair: llvm-as ok, native ok with 0 mismatches, exit 0
        r = run_oracle(["--a", good, "id", "--b", good, "id2", "--bytes", "1", "--json"])
        d = json.loads(r.stdout)
        if (
            r.returncode == 0
            and d["verdict"] == "OracleEqual"
            and d["llvm_as"]["status"] == "ok"
            and d["native_oracle"]["status"] == "ok"
            and len(d["native_oracle"]["mismatches"]) == 0
        ):
            passed += 1
        else:
            print(f"FAIL equal oracle: rc={r.returncode} d={d}")
            fails += 1

        # 2. Unequal pair: NotEqual + native confirms mismatch, exit 0 (no contradiction)
        r = run_oracle(["--a", good, "id", "--b", good, "flip", "--bytes", "1", "--json"])
        d = json.loads(r.stdout)
        if (
            r.returncode == 0
            and d["verdict"] == "NotEqual"
            and d["native_oracle"]["status"] == "ok"
            and len(d["native_oracle"]["mismatches"]) >= 1
        ):
            passed += 1
        else:
            print(f"FAIL unequal oracle: rc={r.returncode} d={d}")
            fails += 1

        # 3. Syntactically invalid LLVM IR: llvm-as catches it independently (exit 1)
        bad = os.path.join(tmp, "bad.ll")
        with open(bad, "w") as f:
            f.write("define i8 @broken(ptr %p) { not valid llvm }\n")
        r = run_oracle(["--a", bad, "broken", "--b", good, "id", "--bytes", "1", "--json"])
        d = json.loads(r.stdout)
        if r.returncode == 1 and d["llvm_as"]["status"] == "invalid_ir":
            passed += 1
        else:
            print(f"FAIL invalid ir: rc={r.returncode} d={d}")
            fails += 1

    print(f"oracle: passed={passed}, failed={fails}")
    return 0 if fails == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
