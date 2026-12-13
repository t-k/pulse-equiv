#!/usr/bin/env python3
"""Tests for tools/pequiv-suite.py, covering verification/pict/suite.tsv and review regressions."""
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
        os.makedirs(os.path.join(tmp, "sub"), exist_ok=True)
        with open(os.path.join(tmp, "dep.h"), "w") as f:
            f.write("#define DEP_XOR 0U\n")
        with open(os.path.join(tmp, "sub", "helper.h"), "w") as f:
            f.write("static inline uint8_t helper_xor(uint8_t x) { return (uint8_t)(x ^ 0U); }\n")
        with open(os.path.join(tmp, "kern.h"), "w") as f:
            f.write(
                '#include <stdint.h>\n'
                '#include <stddef.h>\n'
                '#include "dep.h"\n'
                '#include "sub/helper.h"\n'
                "static inline size_t test_scan(const uint8_t *p) {\n"
                "#ifdef USE_ALT\n"
                "  return (size_t)(helper_xor(p[0]) ^ DEP_XOR);\n"
                "#else\n"
                "  return (size_t)p[0];\n"
                "#endif\n"
                "}\n"
            )
        with open(os.path.join(tmp, "fn.c"), "w") as f:
            f.write(
                '#include <stdint.h>\n'
                '#include "dep.h"\n'
                "uint8_t impl_fn(const uint8_t *p) { return p[0]; }\n"
                "uint8_t spec_fn(const uint8_t *p) { return (uint8_t)(p[0] ^ DEP_XOR); }\n"
            )

        # 1. PICT matrix (9 rows) with strict assertions on verdict, exit_code, error, summary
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
                    build_b["mutate"] = {"find": "helper_xor(p[0]) ^ DEP_XOR", "replace": "helper_xor(p[0]) ^ 1U"}
                elif mut_kind == "noop":
                    build_b["mutate"] = {"find": "NON_EXISTENT_TOKEN", "replace": "X"}
            else:
                build_a = {"kind": "source", "source": "fn.c", "target": "arm64-apple-macos14"}
                build_b = {"kind": "source", "source": "fn.c", "target": "arm64-apple-macos14"}
                fn_a, fn_b = "impl_fn", "spec_fn"
                if mut_kind == "valid":
                    build_b["mutate"] = {"find": "p[0] ^ DEP_XOR", "replace": "p[0] ^ 1U"}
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
            ok = r.returncode == want_rc and rep["ok"] == (want_rc == 0)
            if mut_kind == "noop":
                ok = ok and rep["error"] is not None and rep["summary"]["not_run"] == 1
            else:
                ok = (
                    ok
                    and rep["error"] is None
                    and rep["summary"]["executed"] == 1
                    and rep["checks"][0]["verdict"] == actual_v
                    and rep["checks"][0]["exit_code"] == (0 if actual_v == equal_v else 1)
                )
            if ok:
                passed += 1
            else:
                print(
                    f"FAIL pict[{idx}] ({mode},{bkind},{mut_kind},{outcome}): "
                    f"want rc={want_rc}, got rc={r.returncode} rep={rep}"
                )
                fails += 1

        # 2. Sibling & subdir quoted-include mutations actually change compiled IR and verdict
        for mut_file, find, rep_txt, tag in [
            ("dep.h", "DEP_XOR 0U", "DEP_XOR 1U", "sibling-dep"),
            ("sub/helper.h", "x ^ 0U", "x ^ 1U", "subdir-helper"),
        ]:
            m_inc = os.path.join(tmp, f"m_{tag}.json")
            with open(m_inc, "w") as f:
                json.dump(
                    {
                        "schema_version": 1,
                        "suite": tag,
                        "base_dir": ".",
                        "builds": {
                            "orig": {"kind": "header", "header": "kern.h", "fn": "test_scan", "target": "arm64-apple-macos14"},
                            "mut": {
                                "kind": "header",
                                "header": "kern.h",
                                "fn": "test_scan",
                                "target": "arm64-apple-macos14",
                                "defines": ["USE_ALT"],
                                "mutate": {"file": mut_file, "find": find, "replace": rep_txt},
                            },
                        },
                        "checks": [
                            {
                                "name": tag,
                                "mode": "smt",
                                "a": {"build": "orig"},
                                "b": {"build": "mut"},
                                "bytes": 1,
                                "expect": "NotEqual",
                            }
                        ],
                    },
                    f,
                )
            r = run_suite([m_inc, "--quiet"])
            if r.returncode == 0:
                passed += 1
            else:
                print(f"FAIL {tag}: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}")
                fails += 1

        # 3. Empty expect / empty expect_prefix must fail
        m_empty_exp = os.path.join(tmp, "m_empty_exp.json")
        r_empty_exp = os.path.join(tmp, "r_empty_exp.json")
        with open(m_empty_exp, "w") as f:
            json.dump(
                {
                    "schema_version": 1,
                    "base_dir": ".",
                    "builds": {"a": {"kind": "source", "source": "fn.c", "target": "arm64-apple-macos14"}},
                    "checks": [
                        {
                            "name": "empty-expect",
                            "mode": "smt",
                            "a": {"build": "a", "fn": "impl_fn"},
                            "b": {"build": "a", "fn": "spec_fn"},
                            "bytes": 1,
                            "expect": "",
                            "expect_prefix": True,
                        }
                    ],
                },
                f,
            )
        r = run_suite([m_empty_exp, "--report", r_empty_exp, "--quiet"])
        rep = json.loads(open(r_empty_exp).read())
        if r.returncode == 1 and rep["ok"] is False and rep["summary"]["failed"] == 1:
            passed += 1
        else:
            print(f"FAIL empty expect: rc={r.returncode} rep={rep}")
            fails += 1

        # 4. Path-traversal build name cannot write outside scratch dir; extra_flags is rejected
        escaped_path = os.path.join(tmp, "escaped.ll")
        m_trav = os.path.join(tmp, "m_trav.json")
        with open(m_trav, "w") as f:
            json.dump(
                {
                    "schema_version": 1,
                    "base_dir": ".",
                    "builds": {
                        "../escaped": {"kind": "source", "source": "fn.c", "target": "arm64-apple-macos14"},
                    },
                    "checks": [
                        {
                            "name": "trav",
                            "mode": "smt",
                            "a": {"build": "../escaped", "fn": "impl_fn"},
                            "b": {"build": "../escaped", "fn": "spec_fn"},
                            "bytes": 1,
                            "expect": "OracleEqual",
                        }
                    ],
                },
                f,
            )
        r = run_suite([m_trav, "--quiet"])
        if r.returncode == 0 and not os.path.exists(escaped_path):
            passed += 1
        else:
            print(f"FAIL traversal safety: rc={r.returncode} escaped_exists={os.path.exists(escaped_path)}")
            fails += 1

        m_ef = os.path.join(tmp, "m_ef.json")
        with open(m_ef, "w") as f:
            json.dump(
                {
                    "schema_version": 1,
                    "base_dir": ".",
                    "builds": {
                        "a": {"kind": "source", "source": "fn.c", "target": "arm64-apple-macos14", "extra_flags": ["-o", escaped_path]},
                    },
                    "checks": [
                        {
                            "name": "ef",
                            "mode": "smt",
                            "a": {"build": "a", "fn": "impl_fn"},
                            "b": {"build": "a", "fn": "spec_fn"},
                            "bytes": 1,
                            "expect": "OracleEqual",
                        }
                    ],
                },
                f,
            )
        r = run_suite([m_ef, "--quiet"])
        if r.returncode == 1 and not os.path.exists(escaped_path):
            passed += 1
        else:
            print(f"FAIL extra_flags reject: rc={r.returncode}")
            fails += 1

        # 5. Stale ok=true report is overwritten atomically on empty checks / unknown build
        stale_report = os.path.join(tmp, "stale.json")
        for bad_manifest, label in [
            ({"schema_version": 1, "builds": {}, "checks": []}, "empty-checks"),
            (
                {
                    "schema_version": 1,
                    "builds": {},
                    "checks": [
                        {"name": "badref", "mode": "smt", "a": {"build": "missing"}, "b": {"build": "missing"}, "bytes": 1, "expect": "OracleEqual"}
                    ],
                },
                "unknown-build",
            ),
        ]:
            with open(stale_report, "w") as f:
                json.dump({"ok": True}, f)
            mp = os.path.join(tmp, f"{label}.json")
            with open(mp, "w") as f:
                json.dump(bad_manifest, f)
            r = run_suite([mp, "--report", stale_report, "--quiet"])
            rep = json.loads(open(stale_report).read())
            if r.returncode == 1 and rep["ok"] is False and rep["error"] is not None:
                passed += 1
            else:
                print(f"FAIL {label} stale overwrite: rc={r.returncode} rep={rep}")
                fails += 1

    print(f"suite: passed={passed}, failed={fails}")
    return 0 if fails == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
