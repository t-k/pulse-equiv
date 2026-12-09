#!/usr/bin/env python3
"""Check that a proof depends on a definition: break the definition, expect
the target module to stop verifying.

usage: fstar-break.py MODULE_TO_EDIT TARGET_MODULE OLD NEW

Works in a private copy of proof/fstar and of the checked-file cache, and runs
F* from inside the copy: F* looks in the current directory before --include,
so running it from proof/fstar would silently use the unedited file.
Exit status 0 when the target fails to verify (or runs out of time), 1 when
it still verifies.
"""
import os, shutil, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FSTAR = os.environ.get("FSTAR", os.path.expanduser("~/.local/share/toolchains/fstar/current/bin/fstar.exe"))
LIMIT = int(os.environ.get("BREAK_TIMEOUT", "420"))

def main():
    edit, target, old, new = sys.argv[1:5]
    work = tempfile.mkdtemp(prefix="pequiv-break-")
    try:
        proof = os.path.join(ROOT, "proof/fstar")
        for name in os.listdir(proof):
            if name.endswith(".fst"):
                shutil.copy(os.path.join(proof, name), work)
        cache = os.path.join(work, "cache")
        shutil.copytree(os.path.join(ROOT, "build/fstar-cache"), cache)
        path = os.path.join(work, "PEquiv.%s.fst" % edit)
        text = open(path).read()
        if text.count(old) != 1:
            print("fstar-break: OLD must occur exactly once in %s (found %d)" % (edit, text.count(old)))
            return 2
        open(path, "w").write(text.replace(old, new))
        order = open(os.path.join(ROOT, "Makefile")).read().split("FSTAR_MODULES =")[1].split("\n")[0].split()
        for module in order[order.index(edit):order.index(target) + 1]:
            try:
                run = subprocess.run([FSTAR, "--cache_dir", "cache", "--cache_checked_modules",
                                      "PEquiv.%s.fst" % module], cwd=work, capture_output=True, text=True, timeout=LIMIT)
            except subprocess.TimeoutExpired:
                print("fstar-break: %s did not verify within %ds after the edit (counted as broken)" % (module, LIMIT))
                return 0
            if run.returncode != 0:
                print("fstar-break: %s no longer verifies" % module)
                return 0
        print("fstar-break: %s STILL VERIFIES after editing %s" % (target, edit))
        return 1
    finally:
        shutil.rmtree(work, ignore_errors=True)

if __name__ == "__main__":
    sys.exit(main())
