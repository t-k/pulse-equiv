#!/usr/bin/env python3
"""Unit tests for tools/tcb-audit.py F* soundness hygiene patterns."""

import importlib.util
import os
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TCB_AUDIT_PATH = os.path.join(ROOT, "tools", "tcb-audit.py")

spec = importlib.util.spec_from_file_location("tcb_audit", TCB_AUDIT_PATH)
tcb_audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tcb_audit)


def main() -> int:
    fails = 0
    passed = 0

    # 1. Clean module (including forbidden words inside comments) must pass
    with tempfile.TemporaryDirectory(prefix="pequiv-tcb-test-") as td:
        with open(os.path.join(td, "Clean.fst"), "w", encoding="utf-8") as f:
            f.write(
                "module Clean\n"
                "(* assume False; admit (); admit1; admitP; tadmit (); magic (); Obj.magic; --lax *)\n"
                "// assume Ax : False\n"
                "let ok (x:int) : int = x + 1\n"
            )
        try:
            n = tcb_audit.check_fstar_hygiene(fstar_dir=td, root=td)
            if n == 1:
                passed += 1
            else:
                print(f"FAIL clean module: expected 1 file, got {n}")
                fails += 1
        except Exception as exc:
            print(f"FAIL clean module raised unexpectedly: {exc}")
            fails += 1

    # 2. Each forbidden construct must be caught individually
    bad_cases = [
        ("admit_call", "let f () = admit ()\n"),
        ("admit1", "let f x = admit1 x\n"),
        ("admitP", "let f () = admitP True\n"),
        ("admitted_attr", "[@@admitted]\nlet f (x:int) : Lemma False = ()\n"),
        ("admit_termination", "[@@admit_termination]\nlet rec f (x:int) : int = f x\n"),
        ("admit_all", "let f () = admit_all ()\n"),
        ("admit_except", '#set-options "--admit_except Foo.bar"\n'),
        ("tadmit", "let f () = tadmit ()\n"),
        ("tadmit_t", "let f () = tadmit_t ()\n"),
        ("assume_paren", "let f () = assume (1 == 2)\n"),
        ("assume_false", "let f () = assume False\n"),
        ("assume_axiom", "assume Ax : False\n"),
        ("assume_val", "assume val bad : int\n"),
        ("assume_type", "assume type bad_t\n"),
        ("underscore_assume", "let f () = _assume False\n"),
        ("admit_smt_queries", '#set-options "--admit_smt_queries true"\n'),
        ("unsafe_coerce", "let f x = unsafe_coerce x\n"),
        ("magic_call", "let f () = magic ()\n"),
        ("magic_dump", "let f () = magic_dump ()\n"),
        ("obj_magic", "let f x = Obj.magic x\n"),
        ("lax_flag", '#set-options "--lax"\n'),
        ("warn_error_flag", '#set-options "--warn_error -296"\n'),
    ]

    for label, body in bad_cases:
        with tempfile.TemporaryDirectory(prefix=f"pequiv-tcb-bad-{label}-") as td:
            with open(os.path.join(td, "Bad.fst"), "w", encoding="utf-8") as f:
                f.write("module Bad\n" + body)
            try:
                tcb_audit.check_fstar_hygiene(fstar_dir=td, root=td)
                print(f"FAIL {label}: check_fstar_hygiene did NOT reject {body.strip()!r}")
                fails += 1
            except RuntimeError:
                passed += 1

    # 3. Also caught in .fsti interface files
    with tempfile.TemporaryDirectory(prefix="pequiv-tcb-fsti-") as td:
        with open(os.path.join(td, "Bad.fsti"), "w", encoding="utf-8") as f:
            f.write("module Bad\nassume Ax : False\n")
        try:
            tcb_audit.check_fstar_hygiene(fstar_dir=td, root=td)
            print("FAIL fsti: check_fstar_hygiene did NOT reject .fsti assume")
            fails += 1
        except RuntimeError:
            passed += 1

    print(f"tcb-audit-test: passed={passed}, failed={fails}")
    return 0 if fails == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
