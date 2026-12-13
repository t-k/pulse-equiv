#!/usr/bin/env python3
"""Tests for attribute handling, vector freeze refusal on SMT, and Z3 failure handling.

Covers:
  - All PICT-generated rows in verification/pict/attributes.tsv
  - P0-1: noreturn in attribute group must be refused on both SMT and checked paths
  - P0-2: noundef on call argument/result must be refused on both SMT and checked paths
  - P1-1: vector freeze must be refused on SMT path (accepted on checked path)
  - P1-2: Z3 non-zero exit / empty output / second-phase failure must return Unknown (exit 3)
"""
import csv
import glob
import os
import shutil
import stat
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PEQUIV = os.environ.get("PEQUIV", os.path.join(ROOT, "build", "pequiv"))
PEQUIV_CHECK = os.path.join(ROOT, "scripts", "pequiv-check")
CHECK_PAIR = os.path.join(ROOT, "tools", "check-pair.sh")
PAIR_CHECKER = os.path.join(ROOT, "build", "pair-checker")
PICT_TSV = os.path.join(ROOT, "verification", "pict", "attributes.tsv")
LLVM_AS = (
    shutil.which("llvm-as")
    or next(
        (
            p
            for p in ["/opt/homebrew/opt/llvm/bin/llvm-as"]
            + sorted(glob.glob("/opt/homebrew/opt/llvm*/bin/llvm-as"), reverse=True)
            if os.path.exists(p)
        ),
        "",
    )
)


def make_pict_ir(kind: str, loc: str, load: str) -> tuple[str, bool]:
    """Return (llvm_ir_text, should_accept)."""
    if load == "has_load":
        body_load = "  %b = load i8, ptr %p, align 1\n  %r = zext i8 %b to i32\n"
        ret_val = "%r"
    else:
        body_load = ""
        ret_val = "0"

    fn_tail = ""
    extra_defs = ""
    call_line = ""
    should_accept = False

    if loc == "fn_inline":
        if kind == "harmless_inline":
            fn_tail = " nounwind"
            should_accept = True
        elif kind == "noreturn":
            fn_tail = " noreturn"
            should_accept = False
        elif kind == "memory_none":
            fn_tail = " memory(none)"
            should_accept = (load == "no_load")
        elif kind == "memory_write":
            fn_tail = " memory(argmem: write)"
            should_accept = False
        elif kind == "unknown_attr":
            fn_tail = " convergent"
            should_accept = False
        else:
            raise ValueError(f"unexpected {kind} at {loc}")
    elif loc == "fn_group":
        fn_tail = " #0"
        if kind == "harmless_group":
            extra_defs = "attributes #0 = { nounwind willreturn memory(argmem: read) }\n"
            should_accept = True
        elif kind == "noreturn":
            extra_defs = "attributes #0 = { noreturn }\n"
            should_accept = False
        elif kind == "memory_none":
            extra_defs = "attributes #0 = { memory(none) }\n"
            should_accept = (load == "no_load")
        elif kind == "memory_write":
            extra_defs = "attributes #0 = { memory(argmem: write) }\n"
            should_accept = False
        elif kind == "quoted_known":
            extra_defs = 'attributes #0 = { "frame-pointer"="non-leaf" "no-trapping-math"="true" }\n'
            should_accept = True
        elif kind == "quoted_unknown":
            extra_defs = 'attributes #0 = { "custom-semantics"="1" }\n'
            should_accept = False
        elif kind == "unknown_attr":
            extra_defs = "attributes #0 = { convergent }\n"
            should_accept = False
        elif kind == "undef_group":
            fn_tail = " #99"
            extra_defs = ""
            should_accept = False
        else:
            raise ValueError(f"unexpected {kind} at {loc}")
    elif loc == "call_site":
        if kind == "harmless_group":
            call_line = "  %c = call i32 @llvm.cttz.i32(i32 1, i1 false) #0\n"
            extra_defs = "declare i32 @llvm.cttz.i32(i32, i1 immarg)\nattributes #0 = { nounwind willreturn }\n"
            should_accept = True
        elif kind == "noundef_call_arg":
            call_line = "  %c = call i32 @llvm.cttz.i32(i32 noundef 1, i1 false)\n"
            extra_defs = "declare i32 @llvm.cttz.i32(i32, i1 immarg)\n"
            should_accept = True
        elif kind == "noundef_call_ret":
            call_line = "  %c = call noundef i32 @llvm.cttz.i32(i32 1, i1 false)\n"
            extra_defs = "declare i32 @llvm.cttz.i32(i32, i1 immarg)\n"
            should_accept = True
        elif kind == "call_group_noreturn":
            call_line = "  %c = call i32 @llvm.cttz.i32(i32 1, i1 false) #0\n"
            extra_defs = "declare i32 @llvm.cttz.i32(i32, i1 immarg)\nattributes #0 = { noreturn }\n"
            should_accept = False
        else:
            raise ValueError(f"unexpected {kind} at {loc}")
    else:
        raise ValueError(f"unknown loc {loc}")

    ir = (
        'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n'
        f"define i32 @test_fn(ptr %p){fn_tail} {{\n"
        f"{body_load}"
        f"{call_line}"
        f"  ret i32 {ret_val}\n"
        "}\n"
        "define i32 @ref_fn(ptr %p) {\n"
        f"{body_load}"
        f"  ret i32 {ret_val}\n"
        "}\n"
        f"{extra_defs}"
    )
    return ir, should_accept


def run_cmd(cmd, env=None):
    return subprocess.run(cmd, capture_output=True, text=True, env=env)


def main() -> int:
    fails = 0
    passed = 0

    with tempfile.TemporaryDirectory(prefix="pequiv-attrs-") as tmp:
        # 1. PICT matrix
        with open(PICT_TSV) as f:
            rows = list(csv.DictReader(f, delimiter="\t"))

        for idx, row in enumerate(rows, 1):
            kind = row["KIND"]
            loc = row["LOC"]
            load = row["LOAD"]
            path = row["PATH"]
            ir, should_accept = make_pict_ir(kind, loc, load)
            ll = os.path.join(tmp, f"pict_{idx}.ll")
            with open(ll, "w") as out:
                out.write(ir)

            # Verify valid LLVM syntax when llvm-as is available (except undef_group which LLVM rejects too).
            if kind != "undef_group" and os.path.exists(LLVM_AS):
                bc = os.path.join(tmp, f"pict_{idx}.bc")
                r = run_cmd([LLVM_AS, ll, "-o", bc])
                if r.returncode != 0:
                    print(f"FAIL pict[{idx}] ({kind},{loc},{load},{path}): invalid LLVM IR: {r.stderr.strip()}")
                    fails += 1
                    continue

            if path == "smt":
                r = run_cmd([PEQUIV, "emit", "--a", ll, "test_fn", "--b", ll, "ref_fn", "--bytes", "1"])
            else:
                r = run_cmd([PEQUIV, "tokens", "--fn", ll, "test_fn"])

            want_rc = 0 if should_accept else 2
            if r.returncode == want_rc:
                if path == "checked" and should_accept and kind in ("noundef_call_arg", "noundef_call_ret"):
                    if " 23 0 " not in r.stdout:
                        print(f"FAIL pict[{idx}] ({kind}): tokens missing INoundef tag '23 0': {r.stdout.strip()}")
                        fails += 1
                        continue
                    rf = run_cmd([PEQUIV, "fstar", "--fn", ll, "test_fn"])
                    if rf.returncode != 0 or "INoundef " not in rf.stdout:
                        print(f"FAIL pict[{idx}] ({kind}): fstar missing INoundef: rc={rf.returncode}")
                        fails += 1
                        continue
                passed += 1
            else:
                print(
                    f"FAIL pict[{idx}] ({kind},{loc},{load},{path}): "
                    f"expected rc={want_rc}, got rc={r.returncode}\n"
                    f"  stderr: {r.stderr.strip()}"
                )
                fails += 1

        # 2. P0-1 exact repro: noreturn returning 0 vs plain returning 0
        p0_1 = os.path.join(tmp, "p0_noreturn.ll")
        with open(p0_1, "w") as f:
            f.write(
                'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n'
                "define i32 @plain(ptr %p) {\n  ret i32 0\n}\n"
                "define i32 @badret(ptr %p) #0 {\n  ret i32 0\n}\n"
                "attributes #0 = { noreturn }\n"
            )
        env = dict(os.environ, PEQUIV=PEQUIV)
        r = run_cmd([PEQUIV_CHECK, "--a", p0_1, "plain", "--b", p0_1, "badret", "--bytes", "1"], env=env)
        if r.returncode == 2 and "verdict: Unsupported" in r.stdout:
            passed += 1
        else:
            print(f"FAIL P0-1 (SMT): expected rc=2 Unsupported, got rc={r.returncode} out={r.stdout!r}")
            fails += 1

        r = run_cmd([PEQUIV, "tokens", "--fn", p0_1, "badret"])
        if r.returncode == 2:
            passed += 1
        else:
            print(f"FAIL P0-1 (tokens): expected rc=2, got rc={r.returncode}")
            fails += 1

        # 3. P0-2 exact repro: poison passed to noundef intrinsic arg (and noundef result)
        p0_2 = os.path.join(tmp, "p0_noundef.ll")
        with open(p0_2, "w") as f:
            f.write(
                'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n'
                "declare i32 @llvm.cttz.i32(i32, i1 immarg)\n"
                "define i32 @plain(ptr %p) {\n  ret i32 0\n}\n"
                "define i32 @badarg(ptr %p) {\n"
                "  %x = add nsw i32 2147483647, 1\n"
                "  %y = call i32 @llvm.cttz.i32(i32 noundef %x, i1 false)\n"
                "  ret i32 0\n"
                "}\n"
                "define i32 @badres(ptr %p) {\n"
                "  %y = call noundef i32 @llvm.cttz.i32(i32 0, i1 true)\n"
                "  ret i32 0\n"
                "}\n"
                "declare i32 @llvm.ucmp.i32.i64(i64, i64)\n"
                "define i32 @baducmp(ptr %p) {\n"
                "  %x = add nsw i64 9223372036854775807, 1\n"
                "  %y = call i32 @llvm.ucmp.i32.i64(i64 noundef 1, i64 noundef %x)\n"
                "  ret i32 0\n"
                "}\n"
            )
        for fn_bad, label in [("badarg", "P0-2 arg"), ("badres", "P0-2 ret"), ("baducmp", "P0-2 ucmp arg2")]:
            r = run_cmd([PEQUIV_CHECK, "--a", p0_2, "plain", "--b", p0_2, fn_bad, "--bytes", "1"], env=env)
            if r.returncode == 1 and "verdict: UndefinedB" in r.stdout:
                passed += 1
            else:
                print(f"FAIL {label} (SMT): expected rc=1 UndefinedB, got rc={r.returncode} out={r.stdout!r}")
                fails += 1

            if os.path.exists(PAIR_CHECKER):
                r = run_cmd([CHECK_PAIR, p0_2, "plain", p0_2, fn_bad, "1", "8"], env=env)
                if r.returncode == 1 and "verdict: NotEqual (replayed)" in r.stdout:
                    passed += 1
                else:
                    print(f"FAIL {label} (checked): expected rc=1 NotEqual (replayed), got rc={r.returncode} out={r.stdout!r}")
                    fails += 1

        # 4. P1-1 exact repro: vector freeze with partial poison
        p1_1 = os.path.join(tmp, "p1_vec_freeze.ll")
        with open(p1_1, "w") as f:
            f.write(
                'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n'
                "define i8 @zero(ptr %p) {\n  ret i8 0\n}\n"
                "define i8 @vec(ptr %p) {\n"
                "  %x = add nsw <2 x i8> <i8 0, i8 127>, <i8 0, i8 1>\n"
                "  %v = freeze <2 x i8> %x\n"
                "  %w = bitcast <2 x i8> %v to i16\n"
                "  %r = trunc i16 %w to i8\n"
                "  ret i8 %r\n"
                "}\n"
            )
        r = run_cmd([PEQUIV_CHECK, "--a", p1_1, "vec", "--b", p1_1, "zero", "--bytes", "1"], env=env)
        if r.returncode == 2 and "verdict: Unsupported" in r.stdout:
            passed += 1
        else:
            print(f"FAIL P1-1 (SMT): expected rc=2 Unsupported, got rc={r.returncode} out={r.stdout!r}")
            fails += 1

        # Checked path still accepts vector freeze and proves Equal (checked)
        if os.path.exists(PAIR_CHECKER):
            r = run_cmd([CHECK_PAIR, p1_1, "vec", p1_1, "zero", "1", "8"], env=env)
            if r.returncode == 0 and "verdict: Equal (checked)" in r.stdout:
                passed += 1
            else:
                print(f"FAIL P1-1 (checked): expected rc=0 Equal (checked), got rc={r.returncode} out={r.stdout!r}")
                fails += 1

        # 5. P1-2 exact repro: Z3 non-zero exit / empty output / second-phase failure
        basic = os.path.join(ROOT, "test", "fixtures", "basic.ll")
        env_false = dict(env, Z3_EXE="/usr/bin/false")
        r = run_cmd([PEQUIV_CHECK, "--a", basic, "ret_b0", "--b", basic, "ret_b0", "--bytes", "1"], env=env_false)
        if r.returncode == 3 and "verdict: Unknown" in r.stdout:
            passed += 1
        else:
            print(f"FAIL P1-2 (Z3=/usr/bin/false): expected rc=3 Unknown, got rc={r.returncode} out={r.stdout!r}")
            fails += 1

        # Fake Z3 that succeeds with 'sat' on 1st call, then exits 1 on 2nd (witness) call
        fake_z3 = os.path.join(tmp, "fake_z3_second_fail.sh")
        marker = os.path.join(tmp, "z3_called")
        with open(fake_z3, "w") as f:
            f.write(
                "#!/bin/sh\n"
                f'if [ ! -f "{marker}" ]; then\n'
                f'  touch "{marker}"\n'
                "  printf 'unsat\\nunsat\\nsat\\n'\n"
                "  exit 0\n"
                "fi\n"
                "exit 1\n"
            )
        os.chmod(fake_z3, os.stat(fake_z3).st_mode | stat.S_IXUSR)
        env_fake = dict(env, Z3_EXE=fake_z3)
        r = run_cmd([PEQUIV_CHECK, "--a", basic, "ret_b0", "--b", basic, "ret_b0", "--bytes", "1"], env=env_fake)
        if r.returncode == 3 and "verdict: Unknown" in r.stdout:
            passed += 1
        else:
            print(f"FAIL P1-2 (2nd call fails): expected rc=3 Unknown, got rc={r.returncode} out={r.stdout!r}")
            fails += 1

        # Fake Z3 that prints 'unsat\nunsat\nunsat\n' but exits non-zero (must still be Unknown)
        fake_z3_rc = os.path.join(tmp, "fake_z3_nonzero_unsat.sh")
        with open(fake_z3_rc, "w") as f:
            f.write("#!/bin/sh\nprintf 'unsat\\nunsat\\nunsat\\n'\nexit 139\n")
        os.chmod(fake_z3_rc, os.stat(fake_z3_rc).st_mode | stat.S_IXUSR)
        env_fake_rc = dict(env, Z3_EXE=fake_z3_rc)
        r = run_cmd([PEQUIV_CHECK, "--a", basic, "ret_b0", "--b", basic, "ret_b0", "--bytes", "1"], env=env_fake_rc)
        if r.returncode == 3 and "verdict: Unknown" in r.stdout:
            passed += 1
        else:
            print(f"FAIL P1-2 (nonzero with unsat): expected rc=3 Unknown, got rc={r.returncode} out={r.stdout!r}")
            fails += 1

        # 6. Review round-1 regressions:
        # 6a. cttz argument combining noundef + range must be refused (Unsupported)
        p_nr = os.path.join(tmp, "cttz_noundef_range.ll")
        with open(p_nr, "w") as f:
            f.write(
                'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n'
                "declare i32 @llvm.cttz.i32(i32, i1 immarg)\n"
                "define i32 @plain(ptr %p) {\n  ret i32 0\n}\n"
                "define i32 @combo(ptr %p) {\n"
                "  %y = call i32 @llvm.cttz.i32(i32 noundef range(i32 1, 3) 0, i1 false)\n"
                "  ret i32 0\n"
                "}\n"
            )
        r = run_cmd([PEQUIV_CHECK, "--a", p_nr, "plain", "--b", p_nr, "combo", "--bytes", "1"], env=env)
        if r.returncode == 2 and "verdict: Unsupported" in r.stdout:
            passed += 1
        else:
            print(f"FAIL cttz noundef+range: expected rc=2 Unsupported, got rc={r.returncode} out={r.stdout!r}")
            fails += 1

        # 6b. Call-site memory(none) must NOT forbid loads in caller; fn-level memory(none) MUST forbid them
        p_cm = os.path.join(tmp, "call_mem_none.ll")
        with open(p_cm, "w") as f:
            f.write(
                'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n'
                "declare i32 @llvm.cttz.i32(i32, i1 immarg)\n"
                'define i32 @caller_ok(ptr %p) "frame-pointer"="non-leaf" {\n'
                "  %b = load i8, ptr %p, align 1\n"
                "  %z = zext i8 %b to i32\n"
                "  %c = call i32 @llvm.cttz.i32(i32 %z, i1 false) #0\n"
                "  ret i32 %c\n"
                "}\n"
                "define i32 @caller_bad(ptr %p) #0 {\n"
                "  %b = load i8, ptr %p, align 1\n"
                "  %z = zext i8 %b to i32\n"
                "  ret i32 %z\n"
                "}\n"
                "  attributes #0 = { memory(none) }\n"
            )
        r = run_cmd([PEQUIV, "tokens", "--fn", p_cm, "caller_ok"])
        if r.returncode == 0:
            passed += 1
        else:
            print(f"FAIL call-site memory(none) with caller load: expected rc=0, got rc={r.returncode} err={r.stderr!r}")
            fails += 1
        r = run_cmd([PEQUIV, "tokens", "--fn", p_cm, "caller_bad"])
        if r.returncode == 2:
            passed += 1
        else:
            print(f"FAIL fn-level memory(none) with load: expected rc=2, got rc={r.returncode}")
            fails += 1

        # 6c. Incomplete witness (sat only, no bytes) -> Unknown (exit 3)
        fake_z3_sat_only = os.path.join(tmp, "fake_z3_sat_only.sh")
        m2 = os.path.join(tmp, "z3_called_2")
        with open(fake_z3_sat_only, "w") as f:
            f.write(
                "#!/bin/sh\n"
                f'if [ ! -f "{m2}" ]; then\n'
                f'  touch "{m2}"\n'
                "  printf 'unsat\\nunsat\\nsat\\n'\n"
                "  exit 0\n"
                "fi\n"
                "printf 'sat\\n'\n"
                "exit 0\n"
            )
        os.chmod(fake_z3_sat_only, os.stat(fake_z3_sat_only).st_mode | stat.S_IXUSR)
        r = run_cmd([PEQUIV_CHECK, "--a", basic, "ret_b0", "--b", basic, "ret_b0", "--bytes", "1"],
                    env=dict(env, Z3_EXE=fake_z3_sat_only))
        if r.returncode == 3 and "verdict: Unknown" in r.stdout:
            passed += 1
        else:
            print(f"FAIL incomplete witness: expected rc=3 Unknown, got rc={r.returncode} out={r.stdout!r}")
            fails += 1

        # 6d. Many (error ...) lines must not SIGPIPE before printing Unknown (exit 3)
        fake_z3_many_err = os.path.join(tmp, "fake_z3_many_err.sh")
        with open(fake_z3_many_err, "w") as f:
            f.write('#!/bin/sh\ni=0; while [ "$i" -lt 2000 ]; do echo "(error \\"boom\\")"; i=$((i+1)); done\nexit 0\n')
        os.chmod(fake_z3_many_err, os.stat(fake_z3_many_err).st_mode | stat.S_IXUSR)
        r = run_cmd([PEQUIV_CHECK, "--a", basic, "ret_b0", "--b", basic, "ret_b0", "--bytes", "1"],
                    env=dict(env, Z3_EXE=fake_z3_many_err))
        if r.returncode == 3 and "verdict: Unknown" in r.stdout:
            passed += 1
        else:
            print(f"FAIL many errors SIGPIPE: expected rc=3 Unknown, got rc={r.returncode} out={r.stdout!r}")
            fails += 1

        # 6e. Duplicate m0 / missing m1 on --bytes 2 -> Unknown (exit 3)
        fake_z3_dup = os.path.join(tmp, "fake_z3_dup.sh")
        m3 = os.path.join(tmp, "z3_called_3")
        with open(fake_z3_dup, "w") as f:
            f.write(
                "#!/bin/sh\n"
                f'if [ ! -f "{m3}" ]; then\n'
                f'  touch "{m3}"\n'
                "  printf 'unsat\\nunsat\\nsat\\n'\n"
                "  exit 0\n"
                "fi\n"
                "printf 'sat\\n((m0 #x00) (m0 #x01) (|A.ret| #x00) (|B.ret| #x01))\\n'\n"
                "exit 0\n"
            )
        os.chmod(fake_z3_dup, os.stat(fake_z3_dup).st_mode | stat.S_IXUSR)
        r = run_cmd([PEQUIV_CHECK, "--a", basic, "ret_b0", "--b", basic, "ret_b0", "--bytes", "2"],
                    env=dict(env, Z3_EXE=fake_z3_dup))
        if r.returncode == 3 and "verdict: Unknown" in r.stdout:
            passed += 1
        else:
            print(f"FAIL dup witness byte: expected rc=3 Unknown, got rc={r.returncode} out={r.stdout!r}")
            fails += 1

        # 6f. !tbaa metadata must be refused (conflicting TBAA tags on overlapping loads are UB in LLVM)
        tbaa_ll = os.path.join(tmp, "tbaa_ub.ll")
        zero_ll = os.path.join(tmp, "zero32.ll")
        with open(tbaa_ll, "w") as f:
            f.write(
                'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n'
                "define i32 @two_type_loads(ptr %p) {\n"
                "  %a = load i32, ptr %p, align 1, !tbaa !3\n"
                "  %b = load i32, ptr %p, align 1, !tbaa !4\n"
                "  %r = xor i32 %a, %b\n"
                "  ret i32 %r\n"
                "}\n"
                '!0 = !{!"root"}\n'
                '!1 = !{!"typeA", !0}\n'
                '!2 = !{!"typeB", !0}\n'
                "!3 = !{!1, !1, i64 0}\n"
                "!4 = !{!2, !2, i64 0}\n"
            )
        with open(zero_ll, "w") as f:
            f.write(
                'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"\n'
                "define i32 @two_type_loads(ptr %p) {\n"
                "  ret i32 0\n"
                "}\n"
            )
        r = run_cmd([PEQUIV_CHECK, "--a", tbaa_ll, "two_type_loads", "--b", zero_ll, "two_type_loads", "--bytes", "4"], env=env)
        if r.returncode == 2 and "verdict: Unsupported" in r.stdout and "!tbaa" in r.stdout:
            passed += 1
        else:
            print(f"FAIL tbaa SMT refusal: expected rc=2 Unsupported, got rc={r.returncode} out={r.stdout!r} err={r.stderr!r}")
            fails += 1
        r = run_cmd([PEQUIV, "tokens", "--fn", tbaa_ll, "two_type_loads"], env=env)
        if r.returncode == 2 and "!tbaa" in r.stderr:
            passed += 1
        else:
            print(f"FAIL tbaa tokens refusal: expected rc=2, got rc={r.returncode} err={r.stderr!r}")
            fails += 1

    print(f"attributes: passed={passed}, failed={fails}")
    return 0 if fails == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
