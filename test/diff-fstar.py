#!/usr/bin/env python3
"""Differential check: the C translator (through Z3) against the F* semantics.

For each function in the corpus and each concrete input, Z3 evaluates the
translator's formulas and the F* normaliser evaluates PEquiv.Sem.run on the
term printed by `pequiv fstar`. Both must agree on "defined or not" and, when
defined, on the returned value. The number list of `pequiv tokens`, which the
checked path reads, must decode (PEquiv.Decode.func_of_tokens) to that term. A function the translator refuses is skipped
and counted; a function with no defined input at all is reported, because it
would compare nothing but "undefined".
"""
import concurrent.futures
import os
import random
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PEQUIV = os.environ.get("PEQUIV", os.path.join(ROOT, "build/pequiv"))
Z3 = os.environ.get("Z3_EXE", "z3")
FSTAR = os.environ.get("FSTAR", os.path.expanduser("~/.local/share/toolchains/fstar/current/bin/fstar.exe"))
WORK = os.path.join(ROOT, "build/diff-fstar")
JOBS = int(os.environ.get("TEST_JOBS", "8"))
INPUTS_PER_FUNCTION = 14
LARGE_BUFFER = 256
PROOF = os.environ.get("PEQUIV_PROOF_DIR", os.path.join(ROOT, "proof/fstar"))


def corpus():
    """(file, function, bytes) triples: hand-written cases, generated operator pairs, real kernels."""
    seen, out = set(), []

    def add(path, fn, size):
        key = (path, fn, size)
        if os.path.exists(os.path.join(ROOT, path)) and key not in seen:
            seen.add(key)
            out.append(key)

    with open(os.path.join(ROOT, "test/cases.tsv")) as cases:
        for line in cases:
            fields = line.rstrip("\n").split("\t")
            if line.startswith("#") or len(fields) < 5:
                continue
            for side in fields[1:3]:
                path, _, fn = side.rpartition(":")
                if fields[3].isdigit():
                    add(path, fn, int(fields[3]))
    for sub, prefix, fn, size in (("build/test", "binop_", "f", 32), ("build/test", "intr3_", "f", 48),
                                  ("build/e2e", "", "pequiv_entry", 16)):
        folder = os.path.join(ROOT, sub)
        if os.path.isdir(folder):
            for name in sorted(os.listdir(folder)):
                if name.endswith(".ll") and name.startswith(prefix):
                    add(os.path.join(sub, name), fn, size)
    return out


def make_inputs(rng, ir_text, size, int_widths):
    """Byte buffers biased toward the constants the function compares against."""
    alphabet = {0, 1, 127, 128, 255}
    for text in re.findall(r"(?<![%@\w.])-?\d+", ir_text):
        value = int(text)
        for near in (value - 1, value, value + 1):
            alphabet.add(near & 0xFF)
    alphabet = sorted(alphabet)
    if size > LARGE_BUFFER:
        # Long buffers are written run-length encoded; keep them few and mostly constant.
        tail = [rng.choice(alphabet) for _ in range(4)]
        buffers = [[0] * size, [255] * (size - 4) + tail, [rng.choice(alphabet)] * (size - 4) + tail[::-1]]
        return [(buf, [0 for _ in int_widths]) for buf in buffers]
    buffers = [[0] * size, [255] * size, [128] * size, [127] * size, [i & 0xFF for i in range(size)]]
    while len(buffers) < INPUTS_PER_FUNCTION - 3:
        common = rng.choice(alphabet)
        buffers.append([rng.choice(alphabet) if rng.random() < 0.25 else common for _ in range(size)])
    while len(buffers) < INPUTS_PER_FUNCTION:
        buffers.append([rng.randrange(256) for _ in range(size)])
    edge = lambda w: rng.choice([0, 1, (1 << w) - 1, 1 << (w - 1), (1 << (w - 1)) - 1, rng.randrange(1 << w)])
    return [(buf, [edge(w) for w in int_widths]) for buf in buffers]


def fstar_bytes(buf):
    """An F* list expression; runs of eight or more equal bytes become `replicate`."""
    parts, i = [], 0
    while i < len(buf):
        j = i
        while j < len(buf) and buf[j] == buf[i]:
            j += 1
        if j - i >= 8:
            parts.append("replicate %d %d" % (j - i, buf[i]))
        else:
            parts.append("[%s]" % "; ".join(str(buf[i]) for _ in range(j - i)))
        i = j
    return "(" + " @ ".join(parts) + ")" if parts else "[]"


def z3_results(prefix, inputs, int_arg_index):
    script = [prefix]
    for buf, ints in inputs:
        script.append("(push)")
        for i, byte in enumerate(buf):
            script.append("(assert (= m%d (_ bv%d 8)))" % (i, byte))
        for index, value in zip(int_arg_index, ints):
            script.append("(assert (= |arg.%d| (_ bv%d %d)))" % (index[0], value, index[1]))
        script.append("(check-sat)\n(get-value (|A.ret| |A.undefined|))\n(pop)")
    done = subprocess.run([Z3, "-in", "-T:120"], input="\n".join(script), capture_output=True, text=True)
    if "(error" in done.stdout or done.stdout.count("sat") < len(inputs):
        raise RuntimeError("z3 failed: " + done.stdout[:400])
    rets = re.findall(r"\|A\.ret\| (#x[0-9a-f]+|#b[01]+)", done.stdout)
    undefined = re.findall(r"\|A\.undefined\| (true|false)", done.stdout)
    if len(rets) != len(inputs) or len(undefined) != len(inputs):
        raise RuntimeError("cannot read z3 output: " + done.stdout[:400])
    values = [int(r[2:], 16 if r[1] == "x" else 2) for r in rets]
    return [None if u == "true" else v for v, u in zip(values, undefined)]


def prepare(index, target, rng):
    path, fn, size = target
    full = os.path.join(ROOT, path)
    term = subprocess.run([PEQUIV, "fstar", "--fn", full, fn], capture_output=True, text=True)
    smt = subprocess.run([PEQUIV, "emit", "--a", full, fn, "--b", full, fn, "--bytes", str(size)],
                         capture_output=True, text=True)
    tokens = subprocess.run([PEQUIV, "tokens", "--fn", full, fn], capture_output=True, text=True)
    if (tokens.returncode == 0) != (term.returncode == 0):
        raise SystemExit("pequiv tokens and pequiv fstar disagree on accepting %s @%s" % (path, fn))
    if term.returncode != 0 or smt.returncode != 0:
        return None
    if tokens.returncode != 0 or not re.fullmatch(r"[0-9]+(\s+[0-9]+)*\s*", tokens.stdout):
        raise SystemExit("pequiv tokens failed on %s @%s: %s" % (path, fn, tokens.stderr.strip()))
    params = re.search(r"params = \[(.*?)\];", term.stdout).group(1)
    kinds = [p.strip() for p in params.split(";") if p.strip()]
    int_arg_index = [(i, int(k.strip("()").split()[1])) for i, k in enumerate(kinds) if k != "TPtr"]
    with open(full) as handle:
        body = re.search(r"define[^\n]*@" + re.escape(fn) + r"\(.*?\n}", handle.read(), re.S).group(0)
    inputs = make_inputs(rng, body, size, [w for _, w in int_arg_index])
    expected = z3_results(smt.stdout.split("(push)")[0], inputs, int_arg_index)
    fuel = term.stdout.count("term = ") + 1
    module = "PEquivDiff.T%d" % index
    lines = ["(* %s @%s, %d bytes *)" % (path, fn, size), "module " + module, "open FStar.List.Tot", "open PEquiv.IR", "open PEquiv.Sem",
             "let f : func =", term.stdout,
             "let orc : oracle = fun _ -> 0",
             # The checked path reads the number list (PEquiv.Decode); it must denote the same term.
             "let _ = assert_norm (PEquiv.Decode.func_of_tokens [%s] = Some f)" % "; ".join(tokens.stdout.split()),
             "let value_of (o:outcome) : option nat = match o with | Ret (VInt (Some x)) -> Some x | _ -> None",
             "let well_formed (o:outcome) : bool = not (Stuck? o) && not (Timeout? o)"]
    for (buf, ints), want in zip(inputs, expected):
        ints = list(ints)
        args = "; ".join("VPtr (Some 0)" if k == "TPtr" else "VInt (Some %d)" % ints.pop(0) for k in kinds)
        run = "run f %s orc %d [%s]" % (fstar_bytes(buf), fuel, args)
        want_text = "None" if want is None else "Some %d" % want
        lines.append("let _ = assert_norm (well_formed (%s) /\\ value_of (%s) == %s)" % (run, run, want_text))
    out = os.path.join(WORK, module + ".fst")
    with open(out, "w") as handle:
        handle.write("\n".join(lines) + "\n")
    return out, sum(1 for e in expected if e is not None), len(expected)


def verify(module_path):
    # assert_norm runs on the NBE normaliser: one 280-instruction kernel with 14 inputs takes
    # 2.4 s there and more than 5 minutes on the default one.
    done = subprocess.run([FSTAR, "--use_nbe", "true", "--include", PROOF, "--cache_dir",
                           os.environ.get("PEQUIV_FSTAR_CACHE", os.path.join(ROOT, "build/fstar-cache")), module_path], capture_output=True, text=True)
    return done.returncode == 0 and "Verified module" in done.stdout, done.stdout + done.stderr


def main():
    os.makedirs(WORK, exist_ok=True)
    for old in os.listdir(WORK):
        os.remove(os.path.join(WORK, old))
    rng = random.Random(20261209)
    targets = corpus()
    # DIFF_ONLY=<substring of the file path> narrows the run while working on one feature; the
    # random inputs then differ from a full run's, which draws from one generator in corpus order.
    only = os.environ.get("DIFF_ONLY")
    if only:
        targets = [target for target in targets if only in target[0]]
    prepared, skipped, defined, total, never_defined = [], 0, 0, 0, []
    for index, target in enumerate(targets):
        item = prepare(index, target, rng)
        if item is None:
            skipped += 1
            continue
        prepared.append((target, item[0]))
        defined += item[1]
        total += item[2]
        if item[1] == 0:
            never_defined.append(target)
    failures = []
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for (target, path), (ok, log) in zip(prepared, pool.map(verify, [p for _, p in prepared])):
            if not ok:
                failures.append((target, path, log))
    for target, path, log in failures:
        print("MISMATCH %s @%s (%d bytes): %s" % (target + (path,)))
        print("  " + "\n  ".join(log.strip().splitlines()[:12]))
    for target in never_defined:
        print("note: no defined input for %s @%s (%d bytes)" % target)
    print("diff-fstar: %d functions compared, %d refused by the translator, %d inputs (%d defined), %d mismatching functions"
          % (len(prepared), skipped, total, defined, len(failures)))
    minimum = int(os.environ.get("DIFF_MIN_FUNCTIONS", "0"))
    return 1 if failures or len(prepared) < minimum else 0


if __name__ == "__main__":
    sys.exit(main())
