#!/usr/bin/env python3
"""Tests for tools/pequiv-explain.py."""
import json
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXPLAIN = os.path.join(ROOT, "tools", "pequiv-explain.py")
PEQUIV = os.environ.get("PEQUIV", os.path.join(ROOT, "build", "pequiv"))


def run_explain(args):
    env = dict(os.environ, PEQUIV=PEQUIV)
    return subprocess.run([sys.executable, EXPLAIN] + args, capture_output=True, text=True, env=env)


def main() -> int:
    fails = 0
    passed = 0

    with tempfile.TemporaryDirectory(prefix="pequiv-explain-") as tmp:
        ll = os.path.join(tmp, "cases.ll")
        with open(ll, "w") as f:
            f.write(
                'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n'
                "declare i32 @llvm.cttz.i32(i32, i1 immarg)\n"
                "define i8 @id(ptr %p) {\n  %x = load i8, ptr %p, align 1\n  ret i8 %x\n}\n"
                "define i8 @flip(ptr %p) {\n  %x = load i8, ptr %p, align 1\n  %y = xor i8 %x, 1\n  ret i8 %y\n}\n"
                "define i32 @zero(ptr %p) {\n  ret i32 0\n}\n"
                "define i32 @ub_noundef(ptr %p) {\n"
                "  %x = add nsw i32 2147483647, 1\n"
                "  %y = call i32 @llvm.cttz.i32(i32 noundef %x, i1 false)\n"
                "  ret i32 0\n"
                "}\n"
            )

        # 1. NotEqual JSON
        r = run_explain(["--a", ll, "id", "--b", ll, "flip", "--bytes", "1", "--json"])
        d = json.loads(r.stdout)
        if r.returncode == 1 and d["verdict"] == "NotEqual" and len(d["input"]["bytes_hex"]) == 1 and d["return_diff"]["xor_hex"] == "0x1":
            passed += 1
        else:
            print(f"FAIL NotEqual json: rc={r.returncode} d={d}")
            fails += 1

        # 2. UndefinedB text + hints
        r = run_explain(["--a", ll, "zero", "--b", ll, "ub_noundef", "--bytes", "1", "--json"])
        d = json.loads(r.stdout)
        if r.returncode == 1 and d["verdict"] == "UndefinedB" and len(d["diagnostic_hints"]) >= 1:
            passed += 1
        else:
            print(f"FAIL UndefinedB hints: rc={r.returncode} d={d}")
            fails += 1

        # 3. OracleEqual text
        r = run_explain(["--a", ll, "id", "--b", ll, "id", "--bytes", "1"])
        if r.returncode == 0 and "verdict: OracleEqual" in r.stdout:
            passed += 1
        else:
            print(f"FAIL OracleEqual text: rc={r.returncode} out={r.stdout!r}")
            fails += 1

        # 4. Static SAT gate-breakdown profiler (--profile-only) identifies heavy udiv/mul hotspots
        heavy = os.path.join(tmp, "heavy.ll")
        with open(heavy, "w") as f:
            f.write(
                'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n'
                "define i64 @divmul(ptr %p, i64 %a, i64 %b) {\n"
                "  %d = udiv i64 %a, %b\n"
                "  %m = mul i64 %a, %b\n"
                "  %r = add i64 %d, %m\n"
                "  ret i64 %r\n"
                "}\n"
            )
        r = run_explain(["--a", heavy, "divmul", "--b", heavy, "divmul", "--profile-only", "--json"])
        d = json.loads(r.stdout)
        top = d["gate_profile"]["top_hotspots"][0]
        if r.returncode == 0 and top["op"] == "div/rem" and top["width"] == 64 and top["estimated_gates"] >= 20000:
            passed += 1
        else:
            print(f"FAIL profile-only: rc={r.returncode} d={d}")
            fails += 1

    print(f"explain: passed={passed}, failed={fails}")
    return 0 if fails == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
