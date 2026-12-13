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
                "define i8 @two_args(ptr %p, i8 %k) {\n  %x = load i8, ptr %p, align 1\n  %y = xor i8 %x, %k\n  ret i8 %y\n}\n"
                "define i8 @cap_two_args(ptr captures(none) %p, i8 %k) {\n  %x = load i8, ptr %p, align 1\n  %y = xor i8 %x, %k\n  ret i8 %y\n}\n"
                "define fastcc i8 @fast_fn(ptr %p) {\n  %x = load i8, ptr %p, align 1\n  ret i8 %x\n}\n"
                "define i8 @aligned16(ptr %p) {\n"
                "  %v = load <16 x i8>, ptr %p, align 16\n"
                "  %r = call i8 @llvm.vector.reduce.xor.v16i8(<16 x i8> %v)\n"
                "  ret i8 %r\n"
                "}\n"
                "declare i8 @llvm.vector.reduce.xor.v16i8(<16 x i8>)\n"
                "@unrelated_global = global ptr @unrelated_fn\n"
                "define internal i8 @unrelated_fn() { ; comment with }\n"
                "  ret i8 0 }\n"
                "define\ti8 @after_tricky(ptr %p) {\n"
                "  %x = load i8, ptr %p, align 1\n"
                "  ret i8 %x\n"
                "}\n"
            )

        # 1. Equal pair: llvm-as ok (or skipped if absent), native ok with 0 mismatches, exit 0
        r = run_oracle(["--a", good, "id", "--b", good, "id2", "--bytes", "1", "--json"])
        d = json.loads(r.stdout)
        if (
            r.returncode == 0
            and d["verdict"] == "OracleEqual"
            and d["llvm_as"]["status"] in ("ok", "skipped")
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

        # 3. Multi-arg (with/without parens in attrs) and fastcc: native oracle must skip
        for fn_skip in ("two_args", "cap_two_args", "fast_fn"):
            r = run_oracle(["--a", good, fn_skip, "--b", good, fn_skip, "--bytes", "1", "--json"])
            d = json.loads(r.stdout)
            if r.returncode == 0 and d["native_oracle"]["status"] == "skipped":
                passed += 1
            else:
                print(f"FAIL {fn_skip} skip: rc={r.returncode} d={d}")
                fails += 1

        # 4. 16-byte aligned load succeeds natively
        r = run_oracle(["--a", good, "aligned16", "--b", good, "aligned16", "--bytes", "16", "--json"])
        d = json.loads(r.stdout)
        if r.returncode == 0 and d["native_oracle"]["status"] == "ok" and len(d["native_oracle"]["mismatches"]) == 0:
            passed += 1
        else:
            print(f"FAIL aligned16 native: rc={r.returncode} d={d}")
            fails += 1

        # 4b. Tricky module with external global, comment '}', single-line '}', and tab after define
        r = run_oracle(["--a", good, "after_tricky", "--b", good, "id", "--bytes", "1", "--json"])
        d = json.loads(r.stdout)
        if r.returncode == 0 and d["native_oracle"]["status"] == "ok" and len(d["native_oracle"]["mismatches"]) == 0:
            passed += 1
        else:
            print(f"FAIL tricky extraction: rc={r.returncode} d={d}")
            fails += 1

        # 5. PulseEquiv Unknown (Z3 crash) must cause non-zero exit
        env_crash = dict(os.environ, PEQUIV=PEQUIV, Z3_EXE="/usr/bin/false")
        r = subprocess.run([sys.executable, ORACLE, "--a", good, "id", "--b", good, "id", "--bytes", "1", "--json"],
                           capture_output=True, text=True, env=env_crash)
        d = json.loads(r.stdout)
        if r.returncode == 1 and len(d["contradictions"]) >= 1:
            passed += 1
        else:
            print(f"FAIL solver crash exit: rc={r.returncode} d={d}")
            fails += 1

        # 6. Syntactically invalid LLVM IR: llvm-as catches it independently (exit 1)
        bad = os.path.join(tmp, "bad.ll")
        with open(bad, "w") as f:
            f.write("define i8 @broken(ptr %p) { not valid llvm }\n")
        r = run_oracle(["--a", bad, "broken", "--b", good, "id", "--bytes", "1", "--json"])
        d = json.loads(r.stdout)
        if r.returncode == 1 and (d["llvm_as"]["status"] == "invalid_ir" or len(d["contradictions"]) >= 1):
            passed += 1
        else:
            print(f"FAIL invalid ir: rc={r.returncode} d={d}")
            fails += 1

    print(f"oracle: passed={passed}, failed={fails}")
    return 0 if fails == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
