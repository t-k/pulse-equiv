#!/usr/bin/env python3
"""The number lists of `pequiv tokens` against the terms of `pequiv fstar`, through F* alone.

For every function of the diff-fstar corpus, PEquiv.Decode.func_of_tokens must turn the list into
exactly the term (assert_norm), and the list with one more number must not decode. This is the
decoding half of test/diff-fstar.py without the semantics runs, so it takes seconds; it is the
Layer 2 test of the mutation run on PEquiv.Decode. F* works on a copy of build/fstar-cache and
rechecks PEquiv.Decode whenever its source differs from the checked file, so a changed decoder is
the one that runs and build/fstar-cache is left as it was (checked at the end).
"""
import concurrent.futures
import importlib.util
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PEQUIV = os.environ.get("PEQUIV", os.path.join(ROOT, "build/pequiv"))
FSTAR = os.environ.get("FSTAR", os.path.expanduser("~/.local/share/toolchains/fstar/current/bin/fstar.exe"))
JOBS = int(os.environ.get("TEST_JOBS", "8"))
PER_MODULE = 40

spec = importlib.util.spec_from_file_location("diff_fstar", os.path.join(ROOT, "test/diff-fstar.py"))
diff_fstar = importlib.util.module_from_spec(spec)
spec.loader.exec_module(diff_fstar)


def translate(path, fn):
    full = os.path.join(ROOT, path)
    term = subprocess.run([PEQUIV, "fstar", "--fn", full, fn], capture_output=True, text=True)
    tokens = subprocess.run([PEQUIV, "tokens", "--fn", full, fn], capture_output=True, text=True)
    if (term.returncode == 0) != (tokens.returncode == 0):
        raise SystemExit("pequiv tokens and pequiv fstar disagree on accepting %s @%s" % (path, fn))
    if term.returncode != 0:
        return None
    if not re.fullmatch(r"[0-9]+(\s+[0-9]+)*\s*", tokens.stdout):
        raise SystemExit("pequiv tokens wrote something other than numbers for %s @%s" % (path, fn))
    return term.stdout, tokens.stdout.split()


FORMS = """module PEquivDecode.Forms
open PEquiv.IR
module D = PEquiv.Decode

let all_flags : flags = { nuw = true; nsw = true; exact = true; disjoint = true; nneg = true; samesign = true }

let forms : func = {
  params = [TInt 8; TVec 4 16; TPtr];
  ret_range = Some (1, 5);
  blocks = [
    { phis = [];
      body = [
        IBin 3 Mul all_flags (TInt 8) (OReg 0) (OInt 7);
        ICmp 4 Sle no_flags (TInt 8) (OReg 3) OPoison;
        ICast 5 Trunc ({ no_flags with nuw = true }) (TInt 8) (OReg 3) (TInt 4);
        IBitcast 6 (TVec 4 16) (OVec [1; 2; 3; 4]) (TInt 64);
        ISelect 7 (TInt 1) (OReg 4) (TInt 8) (OReg 3) (OInt 0);
        ILoad 8 (TInt 16) (OReg 2) 1;
        IGep 9 true (OReg 2) 12;
        IGepV 10 false true (OReg 2) (TInt 8) (OReg 0);
        ICttz 11 (TInt 8) (OReg 0) true (Some (0, 9)) None;
        IFreeze 12 (TInt 8) (OReg 0);
        IReduce 13 RSMin (TVec 4 16) (OReg 1);
        IUn 14 (Abs true) (TInt 8) (OReg 0);
        IUn 15 Ctpop (TInt 8) (OReg 0);
        IFsh 16 false (TInt 8) (OReg 0) (OReg 3) (OInt 3);
        ICmp3 17 true (TInt 8) (OReg 0) (OReg 3) (TInt 2);
        ICrc 19 2197175160 (TInt 32) (OReg 0) (TInt 8) (OReg 3) 8;
        IDiv 20 true false true (TInt 8) (OReg 0) (OInt 3);
        IRange 21 (TInt 8) (OReg 0) (Some (1, 9));
        ITbl 22 (TVec 16 8) [OReg 1; OVec [1; 2]] (OReg 3);
        IAlloca 23 30 16 false;
        ILife 30 true;
        ISlotGep 24 30 true false (OReg 23) (TInt 8) (OReg 0);
        IStore 30 (TInt 16) (OInt 5) (OReg 24) 1;
        ISlotLoad 25 30 (TInt 16) (OReg 24) 1];
      term = TSwitch 8 (OReg 0) 1 [(2, 1); (5, 2)] };
    { phis = [{ phi_dst = 18; phi_ty = TInt 8; phi_in = [(0, OReg 3); (0, OInt 9)] }];
      body = [];
      term = TBr 2 };
    { phis = []; body = []; term = TCondBr (OReg 4) 3 1 };
    { phis = []; body = []; term = TRet (TInt 8) (OReg 3) } ] }

let forms_tokens : list nat = [
  3; 0; 8; 1; 4; 16; 2;
  1; 1; 5;
  4;
  0;
  24;
  0; 3; 2; 1; 1; 1; 1; 1; 1; 0; 8; 0; 0; 1; 7;
  1; 4; 9; 0; 0; 0; 0; 0; 0; 0; 8; 0; 3; 3;
  2; 5; 2; 1; 0; 0; 0; 0; 0; 0; 8; 0; 3; 0; 4;
  3; 6; 1; 4; 16; 2; 4; 1; 2; 3; 4; 0; 64;
  4; 7; 0; 1; 0; 4; 0; 8; 0; 3; 1; 0;
  5; 8; 0; 16; 0; 2; 1;
  6; 9; 1; 0; 2; 12;
  7; 10; 0; 1; 0; 2; 0; 8; 0; 0;
  8; 11; 0; 8; 0; 0; 1; 1; 0; 9; 0;
  9; 12; 0; 8; 0; 0;
  10; 13; 7; 1; 4; 16; 0; 1;
  11; 14; 2; 1; 0; 8; 0; 0;
  11; 15; 1; 0; 8; 0; 0;
  12; 16; 0; 0; 8; 0; 0; 0; 3; 1; 3;
  13; 17; 1; 0; 8; 0; 0; 0; 3; 0; 2;
  14; 19; 2197175160; 0; 32; 0; 0; 0; 8; 0; 3; 8;
  15; 20; 1; 0; 1; 0; 8; 0; 0; 1; 3;
  16; 21; 0; 8; 0; 0; 1; 1; 9;
  17; 22; 1; 16; 8; 2; 0; 1; 2; 2; 1; 2; 0; 3;
  18; 23; 30; 16; 0;
  19; 30; 1;
  20; 24; 30; 1; 0; 0; 23; 0; 8; 0; 0;
  22; 30; 0; 16; 1; 5; 0; 24; 1;
  21; 25; 30; 0; 16; 0; 24; 1;
  3; 8; 0; 0; 1; 2; 2; 1; 5; 2;
  1; 18; 0; 8; 2; 0; 0; 3; 0; 1; 9;
  0;
  1; 2;
  0; 0; 2; 0; 4; 3; 1;
  0; 0; 0; 0; 8; 0; 3]

let _ = assert_norm (D.func_of_tokens forms_tokens = Some forms)
let _ = assert_norm (D.func_of_tokens (forms_tokens @ [0]) = None)
let _ = assert_norm (D.instr_ 5 [5; 8; 0; 16; 0; 2] = None)

(* Tags and values outside the layout are refused. *)
let _ = assert_norm (D.bool_ [2] = None)
let _ = assert_norm (D.pos_ [0] = None)
let _ = assert_norm (D.nat_ [] = None)
let _ = assert_norm (D.ty_ [3] = None)
let _ = assert_norm (D.ty_ [0; 0] = None)
let _ = assert_norm (D.ty_ [1; 4; 0] = None)
let _ = assert_norm (D.binop_of 17 = None)
let _ = assert_norm (D.pred_of 10 = None)
let _ = assert_norm (D.redop_of 8 = None)
let _ = assert_norm (D.castop_of 3 = None)
let _ = assert_norm (D.unop_ [3] = None)
let _ = assert_norm (D.unop_ [2; 2] = None)
let _ = assert_norm (D.operand_ 1 [4] = None)
let _ = assert_norm (D.operand_ 1 [3] = Some (OPoison, []))
let _ = assert_norm (D.operand_ 1 [2; 2; 5] = None)
let _ = assert_norm (D.range_ [2] = None)
let _ = assert_norm (D.instr_ 5 [23; 0] = None)
let _ = assert_norm (D.instr_ 5 [18; 23; 30; 16; 2] = None)
let _ = assert_norm (D.instr_ 5 [19; 30; 2] = None)
let _ = assert_norm (D.instr_ 5 [20; 24; 30; 1; 0; 0; 23; 3; 8; 0; 0] = None)
let _ = assert_norm (D.instr_ 5 [21; 25; 30; 0; 16; 0; 24] = None)
let _ = assert_norm (D.instr_ 5 [22; 30; 0; 16; 1; 5; 0; 24] = None)
let _ = assert_norm (D.instr_ 5 [17; 0; 1; 16; 8; 2; 0; 1; 0; 3] = None)
let _ = assert_norm (D.instr_ 5 [17; 0; 1; 16; 8; 1; 4; 0; 3] = None)
let _ = assert_norm (D.instr_ 5 [16; 0; 0; 8; 0; 0; 2] = None)
let _ = assert_norm (D.instr_ 5 [15; 0; 1; 0; 2; 0; 8; 0; 0; 1; 3] = None)
let _ = assert_norm (D.instr_ 5 [14; 0; 7; 0; 32; 0; 0; 0; 8; 0; 3] = None)
let _ = assert_norm (D.terminator_ 5 [4] = None)
let _ = assert_norm (D.terminator_ 5 [3; 0; 0; 0; 0; 0] = None)
let _ = assert_norm (D.func_of_tokens [] = None)
"""


def cache_state():
    """The name, size and modification time of every file in build/fstar-cache."""
    base = os.path.join(ROOT, "build/fstar-cache")
    return {name: (os.stat(os.path.join(base, name)).st_size, os.stat(os.path.join(base, name)).st_mtime_ns)
            for name in os.listdir(base)}


def main():
    before = cache_state()
    status = check()
    # The check runs inside mutation campaigns while make and other checks use build/fstar-cache;
    # writing a mutant's checked file there breaks them, so it is an error here.
    changed = sorted(name for name in set(before) | set(cache_state())
                     if before.get(name) != cache_state().get(name))
    if changed:
        print("decode-check: build/fstar-cache changed: %s" % ", ".join(changed))
        return 1
    return status


def check():
    functions = sorted({(path, fn) for path, fn, _ in diff_fstar.corpus()})
    items = [(target, translate(*target)) for target in functions]
    items = [(target, item) for target, item in items if item is not None]
    work = tempfile.mkdtemp(prefix="pequiv-decode-")
    # F* writes a checked file it rebuilds next to the stale one it found, also when that one came
    # through --include, so it gets a copy of build/fstar-cache (an APFS clone where cp -c works)
    # as its only cache.
    cache = os.path.join(work, "cache")
    if subprocess.run(["cp", "-c", "-R", os.path.join(ROOT, "build/fstar-cache"), cache],
                      capture_output=True).returncode != 0:
        shutil.rmtree(cache, ignore_errors=True)
        shutil.copytree(os.path.join(ROOT, "build/fstar-cache"), cache)
    # PEQUIV_DECODE_FILE (the mutation run's $TMT_MUTANT_FILE) replaces PEquiv.Decode in a copy of
    # the proof directory; the other modules keep their checked files, whose digests still match.
    proof = os.path.join(ROOT, "proof/fstar")
    replacement = os.environ.get("PEQUIV_DECODE_FILE")
    if replacement:
        proof = os.path.join(work, "proof")
        shutil.copytree(os.path.join(ROOT, "proof/fstar"), proof)
        shutil.copyfile(replacement, os.path.join(proof, "PEquiv.Decode.fst"))
    modules = []
    for start in range(0, len(items), PER_MODULE):
        name = "PEquivDecode.T%d" % (start // PER_MODULE)
        lines = ["module " + name, "open PEquiv.IR", "module D = PEquiv.Decode"]
        for k, ((path, fn), (term, tokens)) in enumerate(items[start:start + PER_MODULE]):
            lines.append("(* %s @%s *)" % (path, fn))
            lines.append("let f%d : func =" % k)
            lines.append(term)
            lines.append("let _ = assert_norm (D.func_of_tokens [%s] = Some f%d)" % ("; ".join(tokens), k))
            lines.append("let _ = assert_norm (D.func_of_tokens [%s; 0] = None)" % "; ".join(tokens))
        path = os.path.join(work, name + ".fst")
        with open(path, "w") as handle:
            handle.write("\n".join(lines) + "\n")
        modules.append(path)

    # Every constructor of PEquiv.IR, including those the translator does not write (poison
    # constants), in one hand-written function, and the tags each decoder must refuse.
    forms = os.path.join(work, "PEquivDecode.Forms.fst")
    with open(forms, "w") as handle:
        handle.write(FORMS)
    modules.append(forms)

    def verify(module_path):
        done = subprocess.run([FSTAR, "--use_nbe", "true", "--include", proof, "--cache_dir", cache,
                               module_path], capture_output=True, text=True)
        return done.returncode == 0 and "Verified module" in done.stdout, done.stdout + done.stderr

    # PEquiv.Decode first, from its source, so that the parallel runs below do not all check it.
    first = subprocess.run([FSTAR, "--include", proof, "--cache_dir", cache,
                            "--cache_checked_modules", os.path.join(proof, "PEquiv.Decode.fst")],
                           capture_output=True, text=True)
    if first.returncode != 0:
        print(first.stdout + first.stderr)
        print("decode-check: PEquiv.Decode does not verify")
        return 1
    failures = 0
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for path, (ok, log) in zip(modules, pool.map(verify, modules)):
            if not ok:
                failures += 1
                print("FAIL %s" % path)
                print("  " + "\n  ".join(log.strip().splitlines()[:8]))
    print("decode-check: %d functions in %d modules, %d failing modules" % (len(items), len(modules), failures))
    shutil.rmtree(work, ignore_errors=True)
    return 1 if failures or len(items) < int(os.environ.get("DECODE_MIN_FUNCTIONS", "0")) else 0


if __name__ == "__main__":
    sys.exit(main())
