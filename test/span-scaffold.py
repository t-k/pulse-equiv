#!/usr/bin/env python3
"""Tests for tools/span-scaffold.py."""
import json
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCAFFOLD = os.path.join(ROOT, "tools", "span-scaffold.py")


def main() -> int:
    fails = 0
    passed = 0

    with tempfile.TemporaryDirectory(prefix="pequiv-span-scaffold-") as tmp:
        ll = os.path.join(tmp, "loops.ll")
        with open(ll, "w") as f:
            f.write(
                'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n'
                "define i64 @loop_idx(ptr %p, i64 %n) {\n"
                "  br label %hdr\n"
                "hdr:\n"
                "  %i = phi i64 [ 0, %0 ], [ %i1, %hdr ]\n"
                "  %i1 = add i64 %i, 1\n"
                "  %c = icmp ult i64 %i1, %n\n"
                "  br i1 %c, label %hdr, label %done\n"
                "done:\n"
                "  ret i64 %i1\n"
                "}\n"
                "define i64 @loop_ptr(ptr %p, i64 %n) {\n"
                "  br label %hdr\n"
                "hdr:\n"
                "  %q = phi ptr [ %p, %0 ], [ %q1, %hdr ]\n"
                "  %q1 = getelementptr i8, ptr %q, i64 1\n"
                "  %c = icmp ult i64 0, %n\n"
                "  br i1 %c, label %hdr, label %done\n"
                "done:\n"
                "  ret i64 0\n"
                "}\n"
                "define i64 @straight(ptr %p, i64 %n) {\n"
                "  ret i64 %n\n"
                "}\n"
                "define i64 @acyclic_reordered(ptr %p, i64 %n) {\n"
                "  br label %later\n"
                "earlier:\n"
                "  ret i64 %n\n"
                "later:\n"
                "  br label %earlier\n"
                "}\n"
                "define i64 @switch_loop(ptr %p, i64 %n) {\n"
                "entry:\n"
                "  br label %hdr\n"
                "hdr:\n"
                "  %i = phi i64 [ 0, %entry ], [ %i1, %hdr ]\n"
                "  %i1 = add i64 %i, 1\n"
                "  %c = icmp ult i64 %i1, %n\n"
                "  switch i1 %c, label %done [\n"
                "    i1 true, label %hdr\n"
                "  ]\n"
                "done:\n"
                "  ret i64 %i1\n"
                "}\n"
            )

        # 1. --inspect detects both loop headers and phis, marks verified=False
        r = subprocess.run(
            [sys.executable, SCAFFOLD, "--a", ll, "loop_idx", "--b", ll, "loop_ptr", "--inspect"],
            capture_output=True,
            text=True,
        )
        d = json.loads(r.stdout)
        if (
            r.returncode == 0
            and d["verified"] is False
            and len(d["side_a"]["loop_headers"]) == 1
            and d["side_a"]["loop_headers"][0]["phis"] == [{"reg": "i", "ty": "i64"}]
            and d["side_b"]["loop_headers"][0]["phis"] == [{"reg": "q", "ty": "ptr"}]
        ):
            passed += 1
        else:
            print(f"FAIL inspect: rc={r.returncode} d={d}")
            fails += 1

        # 2. Scaffold output contains UNVERIFIED notice, cut_loop, TInt 64, TPtr
        r = subprocess.run(
            [sys.executable, SCAFFOLD, "--a", ll, "loop_idx", "--b", ll, "loop_ptr", "--width", "1"],
            capture_output=True,
            text=True,
        )
        if (
            r.returncode == 0
            and "UNVERIFIED SCAFFOLD" in r.stdout
            and "blk_a = 1; blk_b = 1;" in r.stdout
            and "TInt 64" in r.stdout
            and "TPtr" in r.stdout
            and "width = 1;" in r.stdout
        ):
            passed += 1
        else:
            print(f"FAIL scaffold: rc={r.returncode} out={r.stdout!r}")
            fails += 1

        # 3. Non-loop function returns exit 1
        r = subprocess.run(
            [sys.executable, SCAFFOLD, "--a", ll, "straight", "--b", ll, "loop_ptr"],
            capture_output=True,
            text=True,
        )
        if r.returncode == 1:
            passed += 1
        else:
            print(f"FAIL non-loop: expected rc=1, got {r.returncode}")
            fails += 1

        # 4. Acyclic reordered CFG must NOT be misidentified as a loop
        r = subprocess.run(
            [sys.executable, SCAFFOLD, "--a", ll, "acyclic_reordered", "--b", ll, "loop_ptr", "--inspect"],
            capture_output=True,
            text=True,
        )
        d = json.loads(r.stdout)
        if r.returncode == 1 and len(d["side_a"]["loop_headers"]) == 0:
            passed += 1
        else:
            print(f"FAIL acyclic reordered: rc={r.returncode} d={d}")
            fails += 1

        # 5. Explicit entry: + i1 true switch-case back-edge loop is detected at blk 1
        r = subprocess.run(
            [sys.executable, SCAFFOLD, "--a", ll, "switch_loop", "--b", ll, "loop_ptr", "--inspect"],
            capture_output=True,
            text=True,
        )
        d = json.loads(r.stdout)
        if (
            r.returncode == 0
            and len(d["side_a"]["loop_headers"]) == 1
            and d["side_a"]["loop_headers"][0]["label"] == "hdr"
            and d["side_a"]["loop_headers"][0]["index"] == 1
        ):
            passed += 1
        else:
            print(f"FAIL switch loop: rc={r.returncode} d={d}")
            fails += 1

    print(f"span-scaffold: passed={passed}, failed={fails}")
    return 0 if fails == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
