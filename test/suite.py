#!/usr/bin/env python3
"""Tests for tools/pequiv-suite.py, covering verification/pict/suite.tsv and error paths."""
import csv
import json
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SUITE = os.path.join(ROOT, "tools", "pequiv-suite.py")
PICT_TSV = os.path.join(ROOT, "verification", "pict", "suite.tsv")
PEQUIV = os.environ.get("PEQUIV", os.path.join(ROOT, "build", "pequiv"))
PAIR_CHECKER = os.path.join(ROOT, "build", "pair-checker")


def run_suite(args):
    env = dict(os.environ, PEQUIV=PEQUIV)
    return subprocess.run([sys.executable, SUITE] + args, capture_output=True, text=True, env=env)


def main() -> int:
    fails = 0
    passed = 0
    has_checked = os.path.isfile(PAIR_CHECKER)

    with tempfile.TemporaryDirectory(prefix="pequiv-suite-test-") as tmp:
        hdr = os.path.join(tmp, "kern.h")
        with open(hdr, "w") as f:
            f.write(
                "#include <stdint.h>\n"
                "#include <stddef.h>\n"
                "static inline size_t test_scan(const uint8_t *p) {\n"
                "#ifdef USE_ALT\n"
                "  return (size_t)(p[0] ^ 0U);\n"
                "#else\n"
                "  return (size_t)p[0];\n"
                "#endif\n"
                "}\n"
            )
        src = os.path.join(tmp, "fn.c")
        with open(src, "w") as f:
            f.write(
                "#include <stdint.h>\n"
                "uint8_t impl_fn(const uint8_t *p) { return p[0]; }\n"
                "uint8_t spec_fn(const uint8_t *p) { return (uint8_t)(p[0] ^ 0U); }\n"
            )

        # 1. PICT matrix (9 rows)
        with open(PICT_TSV) as f:
            rows = list(csv.DictReader(f, delimiter="\t"))

        for idx, row in enumerate(rows, 1):
            mode = row["MODE"]
            bkind = row["BUILD_KIND"]
            mut_kind = row["MUTATION"]
            outcome = row["OUTCOME"]

            if mode == "checked" and not has_checked:
                continue

            if bkind == "header":
                build_a = {"kind": "header", "header": "kern.h", "fn": "test_scan", "target": "arm64-apple-macos14"}
                build_b = {
                    "kind": "header",
                    "header": "kern.h",
                    "fn": "test_scan",
                    "target": "arm64-apple-macos14",
                    "defines": ["USE_ALT"],
                }
                fn_a = fn_b = "pequiv_entry"
                if mut_kind == "valid":
                    build_b["mutate"] = {"find": "p[0] ^ 0U", "replace": "p[0] ^ 1U"}
                elif mut_kind == "noop":
                    build_b["mutate"] = {"find": "NON_EXISTENT_TOKEN", "replace": "X"}
            else:
                build_a = {"kind": "source", "source": "fn.c", "target": "arm64-apple-macos14"}
                build_b = {"kind": "source", "source": "fn.c", "target": "arm64-apple-macos14"}
                fn_a, fn_b = "impl_fn", "spec_fn"
                if mut_kind == "valid":
                    build_b["mutate"] = {"find": "p[0] ^ 0U", "replace": "p[0] ^ 1U"}
                elif mut_kind == "noop":
                    build_b["mutate"] = {"find": "NON_EXISTENT_TOKEN", "replace": "X"}

            equal_v = "OracleEqual" if mode == "smt" else "Equal (checked)"
            neq_v = "NotEqual" if mode == "smt" else "NotEqual (replayed)"
            actual_v = neq_v if mut_kind == "valid" else equal_v
            expect_v = actual_v if outcome == "match" else (neq_v if actual_v == equal_v else equal_v)

            manifest = {
                "schema_version": 1,
                "suite": f"pict-{idx}",
                "base_dir": ".",
                "builds": {"a": build_a, "b": build_b},
                "checks": [
                    {
                        "name": f"case-{idx}",
                        "mode": mode,
                        "a": {"build": "a", "fn": fn_a},
                        "b": {"build": "b", "fn": fn_b},
                        "bytes": 1,
                        "fuel": 8,
                        "expect": expect_v,
                    }
                ],
            }
            mpath = os.path.join(tmp, f"m_{idx}.json")
            rpath = os.path.join(tmp, f"r_{idx}.json")
            with open(mpath, "w") as f:
                json.dump(manifest, f)

            r = run_suite([mpath, "--report", rpath, "--quiet"])
            want_rc = 0 if outcome == "match" else 1
            rep = json.loads(open(rpath).read())
            if r.returncode == want_rc and rep["ok"] == (want_rc == 0):
                passed += 1
            else:
                print(
                    f"FAIL pict[{idx}] ({mode},{bkind},{mut_kind},{outcome}): "
                    f"want rc={want_rc}, got rc={r.returncode} ok={rep['ok']} err={r.stderr.strip()}"
                )
                fails += 1

        # 2. Empty checks must fail (exit 1)
        m_empty = os.path.join(tmp, "empty.json")
        with open(m_empty, "w") as f:
            json.dump({"schema_version": 1, "builds": {}, "checks": []}, f)
        r = run_suite([m_empty])
        if r.returncode == 1:
            passed += 1
        else:
            print(f"FAIL empty checks: expected rc=1, got {r.returncode}")
            fails += 1

        # 3. Unknown build reference must fail (exit 1)
        m_unk = os.path.join(tmp, "unk.json")
        with open(m_unk, "w") as f:
            json.dump(
                {
                    "schema_version": 1,
                    "builds": {},
                    "checks": [
                        {
                            "name": "badref",
                            "mode": "smt",
                            "a": {"build": "missing"},
                            "b": {"build": "missing"},
                            "bytes": 1,
                            "expect": "OracleEqual",
                        }
                    ],
                },
                f,
            )
        r = run_suite([m_unk])
        if r.returncode == 1:
            passed += 1
        else:
            print(f"FAIL unknown build: expected rc=1, got {r.returncode}")
            fails += 1

    print(f"suite: passed={passed}, failed={fails}")
    return 0 if fails == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
