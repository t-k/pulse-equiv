#!/usr/bin/env python3
"""Tests for tools/pequiv-compare.py, covering verification/pict/compare.tsv."""
import csv
import json
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
COMPARE = os.path.join(ROOT, "tools", "pequiv-compare.py")
PICT_TSV = os.path.join(ROOT, "verification", "pict", "compare.tsv")
CONTRACT_EXIT_PICT_TSV = os.path.join(ROOT, "verification", "pict", "compare_contract_exit.tsv")
PEQUIV = os.environ.get("PEQUIV", os.path.join(ROOT, "build", "pequiv"))
PAIR_CHECKER = os.path.join(ROOT, "build", "pair-checker")


def run_compare(args):
    env = dict(os.environ, PEQUIV=PEQUIV)
    return subprocess.run([sys.executable, COMPARE] + args, capture_output=True, text=True, env=env)


def main() -> int:
    fails = 0
    passed = 0
    skipped = 0
    has_checked = os.path.isfile(PAIR_CHECKER)

    with tempfile.TemporaryDirectory(prefix="pequiv-compare-test-") as tmp:
        ll = os.path.join(tmp, "pair.ll")
        with open(ll, "w") as f:
            f.write(
                'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n'
                "define i8 @id(ptr %p) {\n  %x = load i8, ptr %p, align 1\n  ret i8 %x\n}\n"
                "define i8 @id2(ptr %p) {\n  %x = load i8, ptr %p, align 1\n  %y = xor i8 %x, 0\n  ret i8 %y\n}\n"
                "define i8 @flip(ptr %p) {\n  %x = load i8, ptr %p, align 1\n  %y = xor i8 %x, 1\n  ret i8 %y\n}\n"
            )
        src = os.path.join(tmp, "pair.c")
        with open(src, "w") as f:
            f.write(
                "#include <stdint.h>\n"
                "uint8_t fn_id(const uint8_t *p) { return p[0]; }\n"
                "uint8_t fn_id2(const uint8_t *p) { return (uint8_t)(p[0] ^ 0U); }\n"
                "uint8_t fn_flip(const uint8_t *p) { return (uint8_t)(p[0] ^ 1U); }\n"
            )
        hdr = os.path.join(tmp, "pair.h")
        with open(hdr, "w") as f:
            f.write(
                "#include <stdint.h>\n"
                "#include <stddef.h>\n"
                "static inline size_t scan_hdr(const uint8_t *p) {\n"
                "#ifdef MAKE_DIFF\n"
                "  return (size_t)(p[0] ^ 1U);\n"
                "#else\n"
                "  return (size_t)p[0];\n"
                "#endif\n"
                "}\n"
            )

        # 1. PICT matrix (7 rows)
        with open(PICT_TSV) as f:
            rows = list(csv.DictReader(f, delimiter="\t"))

        for idx, row in enumerate(rows, 1):
            inp = row["INPUT"]
            mode = row["MODE"]
            rel = row["REL"]
            rep_mode = row["REPORT"]

            if mode == "checked" and not has_checked:
                skipped += 1
                continue

            args = ["--mode", mode, "--bytes", "1", "--fuel", "8"]
            if inp == "ll":
                args += ["--a", ll, "id", "--b", ll, "id2" if rel == "equal" else "flip"]
            elif inp == "source":
                args += ["--a", src, "fn_id", "--b", src, "fn_id2" if rel == "equal" else "fn_flip"]
            else:
                args += ["--header", hdr, "--fn", "scan_hdr"]
                if rel == "diff":
                    args += ["--define-b", "MAKE_DIFF"]

            rep_path = os.path.join(tmp, f"rep_{idx}.json")
            if rep_mode == "json":
                args += ["--report", rep_path]

            r = run_compare(args)
            want_rc = 0 if rel == "equal" else 1
            want_v = ("OracleEqual" if mode == "smt" else "Equal (checked)") if rel == "equal" else (
                "NotEqual" if mode == "smt" else "NotEqual (replayed)"
            )
            ok = r.returncode == want_rc and f"verdict: {want_v}" in r.stdout
            if rel == "diff":
                ok = ok and "witness.bytes (1):" in r.stdout
            if rep_mode == "json":
                d = json.loads(open(rep_path).read())
                ok = (
                    ok
                    and d["verdict"] == want_v
                    and d["exit_code"] == want_rc
                    and d["checked"] == (mode == "checked" and rel == "equal")
                )
                if inp == "header":
                    ok = ok and d["side_a"].get("header_function") == "scan_hdr"
            if ok:
                passed += 1
            else:
                print(f"FAIL pict[{idx}] ({inp},{mode},{rel},{rep_mode}): rc={r.returncode} out={r.stdout!r} err={r.stderr!r}")
                fails += 1

        # 2. --oracle cross-check + --json output on equal pair
        r = run_compare(["--mode", "smt", "--a", src, "fn_id", "--b", src, "fn_id2", "--bytes", "1", "--oracle", "--json"])
        d = json.loads(r.stdout)
        if r.returncode == 0 and d["verdict"] == "OracleEqual" and d["oracle"]["contradictions"] == []:
            passed += 1
        else:
            print(f"FAIL oracle+json: rc={r.returncode} d={d}")
            fails += 1

        # 3. Conflicting flags (--header + --a) fail with rc=4 and overwrite stale report
        stale = os.path.join(tmp, "stale.json")
        with open(stale, "w") as f:
            json.dump({"verdict": "Equal (checked)", "checked": True}, f)
        r = run_compare(["--header", hdr, "--fn", "scan_hdr", "--a", ll, "id", "--b", ll, "id", "--bytes", "1", "--report", stale])
        d = json.loads(open(stale).read())
        if r.returncode == 4 and d["verdict"] == "Error" and d["checked"] is False:
            passed += 1
        else:
            print(f"FAIL conflict error report: rc={r.returncode} d={d}")
            fails += 1

        # 4. Argparse error (--bytes invalid) must also overwrite stale report and exit 4
        with open(stale, "w") as f:
            json.dump({"verdict": "Equal (checked)", "checked": True}, f)
        r = run_compare(["--a", ll, "id", "--b", ll, "id", "--bytes", "notanint", "--report", stale])
        d = json.loads(open(stale).read())
        if r.returncode == 4 and d["verdict"] == "Error" and d["checked"] is False:
            passed += 1
        else:
            print(f"FAIL argparse error report: rc={r.returncode} d={d}")
            fails += 1

        # 5. --report colliding with an input file must fail with rc=4 without modifying the input
        orig_ll = open(ll).read()
        r = run_compare(["--mode", "smt", "--a", ll, "id", "--b", ll, "id2", "--bytes", "1", "--report", ll])
        if r.returncode == 4 and open(ll).read() == orig_ll:
            passed += 1
        else:
            print(f"FAIL report collision guard: rc={r.returncode}")
            fails += 1

        # 6. Release archive layout (bin/pequiv without build/) works with PEQUIV unset
        import shutil
        rel = os.path.join(tmp, "release-pkg")
        os.makedirs(os.path.join(rel, "bin"), exist_ok=True)
        shutil.copy2(PEQUIV, os.path.join(rel, "bin", "pequiv"))
        shutil.copytree(os.path.join(ROOT, "scripts"), os.path.join(rel, "scripts"))
        shutil.copytree(os.path.join(ROOT, "tools"), os.path.join(rel, "tools"))
        clean_env = {k: v for k, v in os.environ.items() if k != "PEQUIV"}
        r = subprocess.run(
            [sys.executable, os.path.join(rel, "tools", "pequiv-compare.py"),
             "--mode", "smt", "--a", ll, "id", "--b", ll, "id2", "--bytes", "1", "--json"],
            capture_output=True, text=True, env=clean_env,
        )
        d = json.loads(r.stdout) if r.stdout.strip().startswith("{") else {}
        if r.returncode == 0 and d.get("verdict") == "OracleEqual" and d.get("contract", {}).get("shared_input_buffer") is True:
            passed += 1
        else:
            print(f"FAIL release archive layout: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}")
            fails += 1

        # 7. PICT matrix: exit-code normalization on missing verdict + output-buffer contract JSON
        out_ll = os.path.join(tmp, "outbuf.ll")
        with open(out_ll, "w") as f:
            f.write(
                'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n'
                "define void @out_eq_a(ptr %p, ptr %out) {\n"
                "  %x = load i8, ptr %p, align 1\n"
                "  store i8 %x, ptr %out, align 1\n"
                "  ret void\n"
                "}\n"
                "define void @out_eq_b(ptr %p, ptr %out) {\n"
                "  %x = load i8, ptr %p, align 1\n"
                "  %y = xor i8 %x, 0\n"
                "  store i8 %y, ptr %out, align 1\n"
                "  ret void\n"
                "}\n"
                "define void @out_diff(ptr %p, ptr %out) {\n"
                "  %x = load i8, ptr %p, align 1\n"
                "  %y = xor i8 %x, 1\n"
                "  store i8 %y, ptr %out, align 1\n"
                "  ret void\n"
                "}\n"
            )

        stub_pkgs = {}
        for stub_rc in (0, 1, 127):
            spkg = os.path.join(tmp, f"stub-pkg-{stub_rc}")
            os.makedirs(os.path.join(spkg, "bin"), exist_ok=True)
            os.makedirs(os.path.join(spkg, "scripts"), exist_ok=True)
            os.makedirs(os.path.join(spkg, "tools"), exist_ok=True)
            shutil.copy2(PEQUIV, os.path.join(spkg, "bin", "pequiv"))
            shutil.copy2(COMPARE, os.path.join(spkg, "tools", "pequiv-compare.py"))
            for rel_stub in (os.path.join("tools", "check-pair.sh"), os.path.join("scripts", "pequiv-check")):
                p = os.path.join(spkg, rel_stub)
                with open(p, "w") as sf:
                    sf.write(f"#!/bin/sh\necho 'simulated launcher failure rc={stub_rc}' >&2\nexit {stub_rc}\n")
                os.chmod(p, 0o755)
            stub_pkgs[stub_rc] = os.path.join(spkg, "tools", "pequiv-compare.py")

        with open(CONTRACT_EXIT_PICT_TSV) as f:
            ce_rows = list(csv.DictReader(f, delimiter="\t"))

        for idx, row in enumerate(ce_rows, 1):
            mode = row["MODE"]
            out_contract = row["OUT_CONTRACT"]
            outcome = row["OUTCOME"]
            output_fmt = row["OUTPUT"]

            is_stub = outcome.startswith("missing_verdict_rc")
            if not is_stub and mode == "checked" and not has_checked:
                skipped += 1
                continue

            if out_contract == "none":
                fn_a = "id"
                fn_b = "id2" if outcome != "diff" else "flip"
                src_ll = ll
            else:
                fn_a = "out_eq_a"
                fn_b = "out_eq_b" if outcome != "diff" else "out_diff"
                src_ll = out_ll

            args = ["--mode", mode, "--a", src_ll, fn_a, "--b", src_ll, fn_b, "--bytes", "1", "--fuel", "8"]
            if out_contract != "none":
                args += ["--out-param", "1", "--out-bytes", "1"]
                if out_contract != "default_init":
                    args += ["--out-init", out_contract]

            rep_path = os.path.join(tmp, f"ce_rep_{idx}.json")
            if output_fmt == "json":
                args += ["--json"]
            elif output_fmt == "report":
                args += ["--report", rep_path]

            if is_stub:
                stub_rc = int(outcome.removeprefix("missing_verdict_rc"))
                r = subprocess.run([sys.executable, stub_pkgs[stub_rc]] + args, capture_output=True, text=True, env=clean_env)
                want_rc = 4
                want_v = "Error"
            else:
                r = run_compare(args)
                want_rc = 0 if outcome == "equal" else 1
                want_v = ("OracleEqual" if mode == "smt" else "Equal (checked)") if outcome == "equal" else (
                    "NotEqual" if mode == "smt" else "NotEqual (replayed)"
                )

            ok = r.returncode == want_rc
            rec = None
            if output_fmt == "json":
                try:
                    rec = json.loads(r.stdout)
                except json.JSONDecodeError:
                    ok = False
            elif output_fmt == "report":
                ok = ok and f"verdict: {want_v}" in r.stdout
                if os.path.isfile(rep_path):
                    rec = json.loads(open(rep_path).read())
                else:
                    ok = False
            else:
                ok = ok and f"verdict: {want_v}" in r.stdout

            if rec is not None:
                c = rec.get("contract", {})
                ok = (
                    ok
                    and rec.get("verdict") == want_v
                    and rec.get("exit_code") == want_rc
                    and rec.get("checked") == (not is_stub and mode == "checked" and outcome == "equal")
                )
                if out_contract == "none":
                    ok = ok and "out_param" not in c and "out_bytes" not in c and "out_init" not in c
                else:
                    want_init = "poison" if out_contract == "default_init" else out_contract
                    ok = (
                        ok
                        and c.get("out_param") == 1
                        and c.get("out_bytes") == 1
                        and c.get("out_init") == want_init
                    )

            if ok:
                passed += 1
            else:
                print(
                    f"FAIL ce_pict[{idx}] ({mode},{out_contract},{outcome},{output_fmt}): "
                    f"rc={r.returncode} want_rc={want_rc} out={r.stdout!r} err={r.stderr!r}"
                )
                fails += 1

        # 8. C compile failure still preserves validated output-buffer contract in JSON and --report
        bad_c = os.path.join(tmp, "broken.c")
        with open(bad_c, "w") as f:
            f.write("this is not valid C syntax {{{;\n")
        bad_rep = os.path.join(tmp, "broken_rep.json")
        r = run_compare([
            "--mode", "checked", "--a", bad_c, "f", "--b", bad_c, "f",
            "--bytes", "4", "--out-param", "1", "--out-bytes", "8", "--out-init", "zero",
            "--json", "--report", bad_rep,
        ])
        d_stdout = json.loads(r.stdout) if r.stdout.strip().startswith("{") else {}
        d_file = json.loads(open(bad_rep).read()) if os.path.isfile(bad_rep) else {}
        c_ok = (
            r.returncode == 4
            and d_stdout.get("verdict") == "Error"
            and d_stdout.get("exit_code") == 4
            and d_stdout.get("contract", {}).get("out_param") == 1
            and d_stdout.get("contract", {}).get("out_bytes") == 8
            and d_stdout.get("contract", {}).get("out_init") == "zero"
            and d_file.get("contract") == d_stdout.get("contract")
        )
        if c_ok:
            passed += 1
        else:
            print(f"FAIL compile-error contract preservation: rc={r.returncode} d={d_stdout}")
            fails += 1

    print(f"compare: passed={passed}, failed={fails}, skipped={skipped}")
    return 0 if fails == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
