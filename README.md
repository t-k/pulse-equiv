# PulseEquiv

Equivalence checking for pairs of LLVM IR functions, built for the F* / Pulse / C-with-PAL projects next to this repository (`fireemu-fstar`, `pulsetok`, `pulsec`, `targeted-mutation-c`).

Those projects prove that a NEON kernel, an SSE2 kernel and a scalar reference agree by hand-writing an SMT-LIB file that restates the C. Nothing ties the restatement to the code, and it has already drifted once (`pulsec/verification/smt/verify_analyzer_simd.smt2` lacks stop conditions that `an_simd_body_run` has). PulseEquiv removes the restatement: it compiles the shipped header with clang and compares the resulting IR.

## Status

Milestone 1 of 4. What exists today:

- `pequiv` translates two functions from a strict subset of textual LLVM IR into one QF_BV script.
- `pequiv-check` runs Z3 on it and prints a verdict with a counterexample.
- Eight real kernels (four from `pulsetok`, four from `fireemu-fstar`) are checked NEON = scalar, SSE2 = scalar and NEON = SSE2, and five edits of the shipped header are each classified as expected.

What does not exist yet: the F* semantics and the verified checker. Until then the positive verdict is named `OracleEqual`, because it trusts this translator and Z3.

## Use

```sh
make
scripts/emit-ir.sh --header ../pulsetok/native/runtime/ptok_simd.h --fn ptok_simd_first_non_ascii16 \
  --target arm64-apple-macos14 -o build/neon.ll
scripts/emit-ir.sh --header ../pulsetok/native/runtime/ptok_simd.h --fn ptok_simd_first_non_ascii16 \
  --target arm64-apple-macos14 --define PTOK_SCALAR_SCANS -o build/scalar.ll
scripts/pequiv-check --a build/neon.ll pequiv_entry --b build/scalar.ll pequiv_entry --bytes 16
```

| Verdict | Exit | Meaning |
|---|---|---|
| `OracleEqual` | 0 | For every input in the contract, neither function does anything undefined and the return values agree. |
| `NotEqual` | 1 | Both are defined on some input and return different values. The input bytes are printed. |
| `UndefinedA`, `UndefinedB` | 1 | That function can read outside the contract, branch on poison, or return poison. |
| `Unsupported` | 2 | The IR uses something outside the accepted subset. Nothing is skipped silently. |
| `Unknown` | 3 | Z3 timed out. |

The contract is: the single pointer parameter addresses `--bytes N` readable, initialized bytes, shared by both functions. Integer parameters are shared symbolic inputs.

## Accepted IR

- Types: `i1`..`i64`, fixed vectors of up to 64 lanes, `ptr` (one parameter, constant offsets only).
- Instructions: `add sub mul and or xor shl lshr ashr`, `icmp`, `zext sext trunc bitcast`, `select`, `load` (align 1), `getelementptr` (constant index), `phi`, `freeze`, `llvm.cttz` on scalars, `llvm.vector.reduce.{add,and,or,xor,umax,umin,smax,smin}` on integer vectors, `br`, `switch`, `ret`.
- Poison: `nuw nsw exact disjoint nneg samesign`, oversized shifts, `cttz` with zero-is-poison, and `range` on returns, call results and call arguments are all tracked. A poison value is fine as long as it is not observed (an unselected `select` arm, for example).
- Control flow must be acyclic. clang unrolls the fixed 16-iteration scalar loops at `-O2`.
- Little-endian only. Loops, stores, `undef`, other intrinsics and unknown attributes are refused.

## What a verdict covers

- The claim is about the IR pair. Extending it to the C source or to the shipped binary trusts clang's front end, optimizer and back end. `emit-ir.sh` appends the compiler version, target, header hash and flags to each IR file.
- Undefined behaviour that the C front end already resolved is invisible. On AArch64 clang emits a count-trailing-zeros that is defined at zero, so removing the zero guard from the NEON kernel yields equal IR; on x86 the same edit is reported as `UndefinedA`. Both are in `test/e2e-consumers.sh`.
- On the Z3 path, vector poison is one flag per value, not per lane. This can only turn an equal verdict into an undefined one: masking a poison lane off with a vector `select` and then reducing is reported as `UndefinedA`. The checked path tracks poison per lane and proves the same pair equal (`test/e2e-checked.sh`).
- Two functions that each `freeze` a poison value are not equal to each other, because the frozen values are independent.

## Tests

```sh
make test            # 139 hand-written cases + 48 pairs generated from a PICT table
make test-asan       # the same under ASan + UBSan
make test-consumers  # real kernels from ../pulsetok, ../fireemu-fstar and ../pulsec, plus header mutations
```

## F* core

`proof/fstar` holds the definition every verdict is meant to be measured against.

- `PEquiv.IR`: the accepted IR as a syntax tree.
- `PEquiv.Sem`: executable semantics with per-lane poison, undefined behaviour, freeze, loops (bounded by fuel).
- `PEquiv.Equiv`: what "equivalent" means: for every buffer, argument list and freeze choice, both functions terminate with the same fully defined value.
- `PEquiv.Circuit`: Boolean circuits with sharing, and word operations (add, subtract, bitwise, equality, select) each proved against the arithmetic it stands for.

`make -j8 verify-fstar` checks them; each module is a make target that depends on the modules it names (`tools/fstar-deps.py`), so independent modules run in parallel and an edit re-checks only what depends on it. `pequiv fstar --fn FILE FUNCTION` prints a parsed function as a term of `PEquiv.IR.func`, and `make test-diff-fstar` runs the translator (through Z3) and the F* semantics on the same functions and concrete inputs and requires the same result.

`OracleEqual` (the Z3 path) trusts the translator's SMT encoding and Z3. The differential check is evidence that the encoding and the F* semantics agree, not a proof. The checked path below does not use the SMT encoding.

## Roadmap

1. M1 (done): automatic comparison from real C, Z3 as an unverified oracle.
2. M2 (done): core IR semantics in F*, bit-blasting to circuits and CNF, and a checker with a soundness theorem that connects the two functions and the contract to the CNF, so a correct UNSAT proof of the wrong formula cannot yield `Equal (checked)`.
3. M3: one arbitrary-length loop (`span_is_pure_ascii` in `pulsetok`) from the 16-byte lemma, with initial, preserved, early-exit, tail and progress obligations tied to the real CFG.
4. Later: target intrinsics (`llvm.aarch64.neon.tbl1`, `llvm.aarch64.crc32cx`), rewrite-based preprocessing, function contracts.

## The checked path

`tools/check-pair.sh A.ll FN_A B.ll FN_B BYTES FUEL` answers with a verdict whose positive case is backed by a theorem:

- `PEquiv.Verdict.check_sound`: if `check n fa fb fuel proof` returns true, then `PEquiv.Equiv.equivalent fa fb n`.
- `check` builds both symbolic runs (`PEquiv.Sym.*`), the miter over the merging executor (`PEquiv.Sym.Front`, `PEquiv.Miter`; inputs and the assignment for a concrete world in `PEquiv.Inputs`), the clauses (`PEquiv.Cnf`) and replays the solver's LRAT proof (`PEquiv.Lrat`). All of it is proved in F* and extracted to OCaml.
- Outside the trusted base: the SAT solver (CaDiCaL), its proof file, the LRAT parser and the driver (`tools/driver.ml`). A solver that lies is rejected (`test/fake-solver-unsat.sh`).
- Inside the trusted base: the F* semantics, the translation from `.ll` text to the F* `func` value (`pequiv fstar`), F* and its extraction, the OCaml compiler.

Verdicts: `Equal (checked)`, `NotEqual (replayed)` (the solver's assignment was run through the F* semantics by `PEquiv.Refute.refutes`, whose theorem `refutes_sound` gives non-equivalence; the witness bytes are printed), `Refused` (an instruction outside the checked fragment), `Unknown` (proof rejected, solver failure or time limit).

Not in the checked fragment yet: `mul`, `shl nuw/nsw`, `lshr/ashr exact`, vector `select` on a scalar condition, poison constants, vector return values. Control flow that joins is merged: the executor (`PEquiv.Sym.Front`) keeps a frontier of guarded states, merges the states waiting at the same block and runs each block once. `FUEL` bounds the number of blocks executed per function after merging.

`make test-e2e-checked` runs the consumer kernels through this path. It needs OCaml 5.3.0 in the opam switch `pequiv`.
