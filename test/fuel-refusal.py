#!/usr/bin/env python3
"""Tests for checked-mode fuel exhaustion vs outside-fragment refusal messages.

Covers all 13 rows of verification/pict/fuel_refusal.tsv.
"""
import csv
import json
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CHECK_PAIR = os.path.join(ROOT, "tools", "check-pair.sh")
COMPARE = os.path.join(ROOT, "tools", "pequiv-compare.py")
PICT_TSV = os.path.join(ROOT, "verification", "pict", "fuel_refusal.tsv")
PEQUIV = os.environ.get("PEQUIV", os.path.join(ROOT, "build", "pequiv"))
PAIR_CHECKER = os.path.join(ROOT, "build", "pair-checker")

LL_SRC = """\
target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"

declare i24 @llvm.fshl.i24(i24, i24, i24)

define i8 @ok_1blk(ptr %p) {
  %x = load i8, ptr %p, align 1
  ret i8 %x
}

define i8 @ok_4blk(ptr %p) {
  %x = load i8, ptr %p, align 1
  %c = icmp eq i8 %x, 0
  br i1 %c, label %then, label %else
then:
  %t = add i8 %x, 0
  br label %merge
else:
  %e = xor i8 %x, 0
  br label %merge
merge:
  %r = phi i8 [ %t, %then ], [ %e, %else ]
  ret i8 %r
}

define i8 @unsupported(ptr %p) {
  %x = load i8, ptr %p, align 1
  %z = zext i8 %x to i24
  %f = call i24 @llvm.fshl.i24(i24 %z, i24 %z, i24 1)
  %r = trunc i24 %f to i8
  ret i8 %r
}

define i8 @unsupported_blk2(ptr %p) {
  %x = load i8, ptr %p, align 1
  br label %blk2
blk2:
  %z = zext i8 %x to i24
  %f = call i24 @llvm.fshl.i24(i24 %z, i24 %z, i24 1)
  %r = trunc i24 %f to i8
  ret i8 %r
}
"""


def expected_outcome(side_a: str, side_b: str, fuel: int):
    # side_r 0 runs first, then side_r 1.
    for side in (side_a, side_b):
        if fuel == 0:
            return 3, f"Refused (fuel exhausted: {fuel}; try a larger --fuel)"
        if side == "unsupported":
            return 3, "Refused (outside the checked fragment)"
        if side == "ok_4blk" and fuel < 4:
            return 3, f"Refused (fuel exhausted: {fuel}; try a larger --fuel)"
    return 0, "Equal (checked)"


def main() -> int:
    require_checker = os.environ.get("PEQUIV_REQUIRE_CHECKER", "0") == "1"
    if not os.path.isfile(PAIR_CHECKER):
        if require_checker:
            print("FAIL: build/pair-checker is missing (PEQUIV_REQUIRE_CHECKER=1)")
            return 1
        print("fuel-refusal: skipped (build/pair-checker not built)")
        return 0

    env = dict(os.environ, PEQUIV=PEQUIV)
    passed = 0
    fails = 0

    with tempfile.TemporaryDirectory(prefix="pequiv-fuel-refusal-") as tmp:
        ll = os.path.join(tmp, "fuel.ll")
        with open(ll, "w", encoding="utf-8") as f:
            f.write(LL_SRC)

        with open(PICT_TSV, encoding="utf-8") as f:
            rows = list(csv.DictReader(f, delimiter="\t"))
        if not rows:
            print(f"FAIL: PICT table {PICT_TSV} is empty")
            return 1

        for idx, row in enumerate(rows, 1):
            side_a = row["SIDE_A"]
            side_b = row["SIDE_B"]
            fuel = int(row["FUEL"])
            cli = row["CLI"]
            want_rc, want_verdict = expected_outcome(side_a, side_b, fuel)

            if cli == "check_pair":
                cmd = [CHECK_PAIR, ll, side_a, ll, side_b, "1", str(fuel)]
                r = subprocess.run(cmd, capture_output=True, text=True, env=env)
                ok = r.returncode == want_rc and f"verdict: {want_verdict}\n" in r.stdout
            elif cli == "compare_text":
                cmd = [
                    sys.executable, COMPARE,
                    "--mode", "checked",
                    "--a", ll, side_a,
                    "--b", ll, side_b,
                    "--bytes", "1",
                    "--fuel", str(fuel),
                ]
                r = subprocess.run(cmd, capture_output=True, text=True, env=env)
                ok = r.returncode == want_rc and f"verdict: {want_verdict} (" in r.stdout
            elif cli == "compare_json":
                cmd = [
                    sys.executable, COMPARE,
                    "--mode", "checked",
                    "--a", ll, side_a,
                    "--b", ll, side_b,
                    "--bytes", "1",
                    "--fuel", str(fuel),
                    "--json",
                ]
                r = subprocess.run(cmd, capture_output=True, text=True, env=env)
                try:
                    data = json.loads(r.stdout)
                except json.JSONDecodeError:
                    data = None
                ok = (
                    r.returncode == want_rc
                    and isinstance(data, dict)
                    and data.get("verdict") == want_verdict
                    and data.get("exit_code") == want_rc
                    and data.get("checked") is (want_rc == 0)
                    and data.get("contract", {}).get("fuel") == fuel
                )
            else:
                raise ValueError(f"unknown CLI: {cli}")

            if ok:
                passed += 1
            else:
                print(
                    f"FAIL pict[{idx}] ({side_a},{side_b},fuel={fuel},{cli}): "
                    f"want rc={want_rc} verdict={want_verdict!r}, "
                    f"got rc={r.returncode} out={r.stdout!r} err={r.stderr!r}"
                )
                fails += 1

        # Exact boundary checks: 4-block function needs fuel=4 (fuel=3 exhausts, fuel=4 succeeds),
        # and a 2-block function with an unsupported op in block 2 switches from fuel exhaustion
        # at fuel=1 to outside-checked-fragment at fuel=2.
        boundary_cases = [
            ("4blk_fuel3", "ok_4blk", "ok_4blk", 3, 3, "Refused (fuel exhausted: 3; try a larger --fuel)"),
            ("4blk_fuel4", "ok_4blk", "ok_4blk", 4, 0, "Equal (checked)"),
            ("blk2_unsup_fuel1", "unsupported_blk2", "ok_1blk", 1, 3, "Refused (fuel exhausted: 1; try a larger --fuel)"),
            ("blk2_unsup_fuel2", "unsupported_blk2", "ok_1blk", 2, 3, "Refused (outside the checked fragment)"),
        ]
        for label, sa, sb, fuel, want_rc, want_verdict in boundary_cases:
            cmd = [CHECK_PAIR, ll, sa, ll, sb, "1", str(fuel)]
            r = subprocess.run(cmd, capture_output=True, text=True, env=env)
            if r.returncode == want_rc and f"verdict: {want_verdict}\n" in r.stdout:
                passed += 1
            else:
                print(
                    f"FAIL boundary[{label}] ({sa},{sb},fuel={fuel}): "
                    f"want rc={want_rc} verdict={want_verdict!r}, "
                    f"got rc={r.returncode} out={r.stdout!r} err={r.stderr!r}"
                )
                fails += 1

    print(f"fuel-refusal: passed={passed}, failed={fails}")
    return 0 if fails == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
