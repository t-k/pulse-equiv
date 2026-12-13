# PulseEquiv

Equivalence checking for pairs of LLVM IR functions, built for the F* / Pulse / C-with-PAL projects next to this repository (`fireemu-fstar`, `pulsetok`, `pulsec`, `targeted-mutation-c`).

Those projects prove that a NEON kernel, an SSE2 kernel and a scalar reference agree by hand-writing an SMT-LIB file that restates the C. Nothing ties the restatement to the code, and it has already drifted once (`pulsec/verification/smt/verify_analyzer_simd.smt2` lacks stop conditions that `an_simd_body_run` has). PulseEquiv removes the restatement: it compiles the shipped header with clang and compares the resulting IR.

## Status

- The Z3 path (`pequiv-check`, verdict `OracleEqual`) compares fixed-size kernels quickly and trusts the translator and Z3.
- The checked path (`tools/check-pair.sh`, verdict `Equal (checked)`) compares fixed-size kernels with a theorem behind the positive answer.
- Span mode (`tools/check-span.sh`, verdict `Equal (checked, every length)`) compares two `(ptr, i64 length)` functions with loops for every buffer length, given a certificate of cut points and invariants.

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

- Types: `i1`..`i128`, fixed vectors of up to 64 lanes, `ptr` (one parameter; the SMT path takes constant offsets only, the checked path also variable offsets, pointer phis and pointer comparisons). A constant must fit its type (as an unsigned or a negative signed value); LLVM would truncate a larger one, the translator refuses it. Span mode keeps live registers of at most 64 bits.
- Instructions: `add sub mul and or xor shl lshr ashr`, `udiv sdiv urem srem` on scalars (`PEquiv.Sem.div_scalar`, checked against 4,030 native results in `PEquiv.Sem.TestDiv`, made by `test/gen-div-rows.c`), `icmp` (on pointers: `eq ne ugt uge ult ule` without `samesign`, checked path only), `zext sext trunc bitcast`, `select`, `load` (align up to 16: a load at an offset that is not a multiple of its alignment is undefined, which matches LLVM whenever the buffer starts at an address aligned to the largest alignment the loads promise; `malloc` gives 16), `getelementptr` over `i8`, `i16`, `i32`, `i64` and `i128` (constant index; the checked path also takes a variable index, sign-extended to 64 bits and scaled by the element size with the instruction's `inbounds`/`nusw`/`nuw` promises; `i24` and other padded types are refused), `phi`, `freeze`, `llvm.cttz` on scalars, `llvm.{umax,umin,smax,smin}` and `llvm.{uadd,usub,sadd,ssub}.sat` on scalars and integer vectors, `llvm.vector.reduce.{add,and,or,xor,umax,umin,smax,smin}` on integer vectors, `llvm.bswap`, `llvm.ctpop` and `llvm.abs` on scalars and integer vectors, `llvm.fshl`/`llvm.fshr` and `llvm.ucmp`/`llvm.scmp` on scalars (the checked path takes funnel shifts at power-of-two widths only), the CRC instructions `llvm.aarch64.crc32{b,h,w,x}`, `llvm.aarch64.crc32c{b,h,w,x}` and `llvm.x86.sse42.crc32.{32.8,32.16,32.32,64.64}` (checked path only; `PEquiv.Sem.crc_scalar`, checked against 1,672 arm64 and 836 x86_64 native results in `PEquiv.Sem.TestCrc`, made by `test/gen-crc-rows.c`), the NEON table lookups `llvm.aarch64.neon.tbl{1,2,3,4}.v16i8` and `llvm.aarch64.neon.tbl{1,2,3,4}.v8i8` (`PEquiv.Sem.tbl_lanes`, checked against 192 native calls covering every index value for each table count and lane count in `PEquiv.Sem.TestTbl`, made by `test/gen-tbl-rows.c`, and against the 17 PICT rows of `verification/pict/tbl.tsv` that place poison in each operand; a poison lane in any operand poisons the whole result, since LLVM treats the call as opaque), `br`, `switch`, `ret`. The checked path (`pequiv tokens`, `tools/check-pair.sh`) also takes functions with integer parameters only (at most 64 bits each; wider values come through memory), which range over every value of their width; `scripts/emit-fn-ir.sh` compiles a C file for that, and `test/specs/` holds C specifications that replace hand-written SMT formulas (the saturating add of fireemu-fstar against its 128-bit definition, its 128-bit clock compare, checked add and checked sub against native 128-bit arithmetic, its retry step, runner frame-prefix step and outbox admission check against arithmetic that cannot wrap, its HTTP/2 frame header writer and reader against RFC 9113, its storage precondition, resumable-upload and Content-Range steps against 128-bit arithmetic, its B-tree key prefix against the zero-padded lexicographic order, its cron next_from, Vixie day match and Groc ordinal day match, its write-stream token packing, sequence window and extremum tie rule, its CEL four-valued `or`/`and`/`not` against their tables and the laws its SMT file states, its CEL checked division, remainder and negation against the magnitudes of the operands, its align-up fast path against the `%` definition, its regular expressions' 256-bit ASCII class lookup against the bits of two 128-bit halves, setting a bit of that class (on a local copy of the words) against the lookup or-ed with the new member, and its `(?i)` class building for one character against ASCII lower case, and its CRC32C update with the arm64 instructions against its byte loop; pulsetok's UTF-8 step against its Pulse-extracted decoder, its packed BPE heap key against the lexicographic order its 8-byte letter scan against a byte loop and its image checksum with the arm64 instructions against its byte loop; pulsec's identifier scanner on NEON and SSE2 against a byte loop over `[A-Za-z0-9_$]`, and its analyzer body scanner (NEON nibble tables through TBL, SSE2 compares) against its scalar build in all four configurations; all in `test/e2e-checked.sh`).
- Undefined behaviour: a division by zero or by poison, and a signed division of the smallest value or poison by -1, even when the result is not used (as in LLVM and Alive2).
- Poison: `nuw nsw exact disjoint nneg samesign`, oversized shifts, `cttz` with zero-is-poison, `abs` with is-int-min-poison, and `range` on returns, call results and call arguments are all tracked (a range on the scalar result of an intrinsic other than `cttz` becomes its own step after the call, `PEquiv.IR.IRange`; a range on a vector result is refused). A poison value is fine as long as it is not observed (an unselected `select` arm, for example).
- Control flow must be acyclic. clang unrolls the fixed 16-iteration scalar loops at `-O2`.
- Local objects (checked path only): `alloca` of `iN` or `[n x iN]` with N in 8, 16, 32, 64, 128, up to 1024 bytes, in the entry block; `store` into it and `load` from it (align up to the object's own), `getelementptr` from it as above, and `llvm.lifetime.start`/`llvm.lifetime.end` naming the alloca itself with its size (`PEquiv.IR.IAlloca`). The bytes start poison; a store writes the value's bytes least significant first, a byte with a poison bit being poison; a load of a poison byte is poison (per lane for vectors). An object that has `llvm.lifetime.start` is dead until then; a store to a dead object is undefined, a load from it gives poison, and each marker leaves every byte poison. Reading or writing outside the object or at an offset that is not a multiple of the access's alignment is undefined. Where this model differs from LangRef it is on the undefined side (poison for LangRef's undefined value of fresh memory), so an `Equal (checked)` is still sound for LLVM.
- Which object a pointer addresses is decided by the translator, statically (`resolve_slots` in `src/pequiv.c`): a pointer into a local object becomes a 64-bit offset in the F* IR and may reach only a `getelementptr` base, the pointer of a `load` or `store`, and the lifetime markers. Comparing, merging (`phi`), storing or passing such a pointer, an access that promises more alignment than the object has, a store into the input buffer and an `alloca` outside the entry block are refused. The SMT path refuses local objects.
- Little-endian only. Loops, stores into the input buffer, `undef`, other intrinsics and unknown attributes are refused.

## What a verdict covers

- The claim is about the IR pair. Extending it to the C source or to the shipped binary trusts clang's front end, optimizer and back end. `emit-ir.sh` appends the compiler version, target, header hash and flags to each IR file.
- Undefined behaviour that the C front end already resolved is invisible. On AArch64 clang emits a count-trailing-zeros that is defined at zero, so removing the zero guard from the NEON kernel yields equal IR; on x86 the same edit is reported as `UndefinedA`. Both are in `test/e2e-consumers.sh`.
- On the Z3 path, vector poison is one flag per value, not per lane. This can only turn an equal verdict into an undefined one: masking a poison lane off with a vector `select` and then reducing is reported as `UndefinedA`. The checked path tracks poison per lane and proves the same pair equal (`test/e2e-checked.sh`).
- Two functions that each `freeze` a poison value are not equal to each other, because the frozen values are independent.

## Tests

```sh
make test            # hand-written cases, PICT pairs, attributes, and companion tool suites
make test-asan       # the same under ASan + UBSan
make test-consumers  # real kernels from ../pulsetok, ../fireemu-fstar and ../pulsec, plus header mutations
make test-fuzz-smoke # 10s libFuzzer + ASan + UBSan smoke over src/pequiv.c seeded with test/fixtures/*.ll
make test-oracle     # independent llvm-as + native clang cross-check across test/cases.tsv
```

## F* core

`proof/fstar` holds the definition every verdict is meant to be measured against.

- `PEquiv.IR`: the accepted IR as a syntax tree.
- `PEquiv.Sem`: executable semantics with per-lane poison, undefined behaviour, freeze, loops (bounded by fuel), and local objects whose state is kept in the environment (`fresh_cell`, `slot_state`, `store_at`; `PEquiv.Sem.TestSlot` pins it down by evaluation).
- `PEquiv.Equiv`: what "equivalent" means: for every buffer, argument list and freeze choice, both functions terminate with the same fully defined value.
- `PEquiv.Circuit`: Boolean circuits with sharing, and word operations (add, subtract, bitwise, equality, select) each proved against the arithmetic it stands for.

`make -j8 verify-fstar` checks them; each module is a make target that depends on the modules it names (`tools/fstar-deps.py`), so independent modules run in parallel and an edit re-checks only what depends on it. `pequiv fstar --fn FILE FUNCTION` prints a parsed function as a term of `PEquiv.IR.func`, and `make test-diff-fstar` runs the translator (through Z3) and the F* semantics on the same functions and concrete inputs and requires the same result.

`OracleEqual` (the Z3 path) trusts the translator's SMT encoding and Z3. The differential check is evidence that the encoding and the F* semantics agree, not a proof. The checked path below does not use the SMT encoding.

## Roadmap

1. M1 (done): automatic comparison from real C, Z3 as an unverified oracle.
2. M2 (done): core IR semantics in F*, bit-blasting to circuits and CNF, and a checker with a soundness theorem that connects the two functions and the contract to the CNF, so a correct UNSAT proof of the wrong formula cannot yield `Equal (checked)`.
3. M3 (done for hand-written certificates): loops of any length, checked against a certificate of cut points and invariants (span mode below). `span_is_pure_ascii` in `pulsetok` is proved NEON = scalar and SSE2 = scalar for every length.
4. Target intrinsics: the CRC32/CRC32C instructions of arm64 and x86 (checked path only) and the NEON table lookups TBL1-TBL4 are done. Later: TBX, `extractelement`, the structure-returning `vld1q_u8_x2` loads, rewrite-based preprocessing, function contracts.

## The checked path

`tools/check-pair.sh A.ll FN_A B.ll FN_B BYTES FUEL` answers with a verdict whose positive case is backed by a theorem:

- `PEquiv.Verdict.check_sound`: if `check n fa fb fuel proof` returns true, then `PEquiv.Equiv.equivalent fa fb n`.
- The translator writes each function as a list of natural numbers (`pequiv tokens`), and `PEquiv.Decode.func_of_tokens`, a total F* function, reads it into `fa` and `fb`. `PEquiv.Verdict.Tokens.check_sound` restates the theorem for the decoded pair. The checker is extracted and compiled once (`make build/pair-checker`), and each pair is data at run time; `test/diff-fstar.py` checks on the whole corpus that the list decodes to the term `pequiv fstar` prints.
- `check` builds both symbolic runs (`PEquiv.Sym.*`; local objects in `PEquiv.Sym.Slot`, where a load picks the bytes at the pointer's offset with one comparison per position and a store writes them the same way, each defined under a literal that holds exactly when the access fits, is aligned and, for a store, the object is alive), the miter over the merging executor (`PEquiv.Sym.Front`, `PEquiv.Miter`; inputs and the assignment for a concrete world in `PEquiv.Inputs`), the clauses (`PEquiv.Cnf`) and replays the solver's LRAT proof (`PEquiv.Lrat`). All of it is proved in F* and extracted to OCaml.
- Outside the trusted base: the SAT solver (CaDiCaL, run by `tools/solver-portfolio.pl`), its proof file, the LRAT parser and the rest of the driver (`tools/driver.ml`). A solver that lies is rejected (`test/fake-solver-unsat.sh`).
- Inside the trusted base: the F* semantics, the translation from `.ll` text to the number list (`pequiv tokens`; its meaning is `PEquiv.Decode`; this includes the static choice of the object each pointer addresses and the refusals listed under Accepted IR), the driver's reading of the list (`read_tokens`, which refuses anything but digits, spaces and newlines), F* and its extraction, the OCaml compiler.

Verdicts: `Equal (checked)`, `NotEqual (replayed)` (the solver's assignment was run through the F* semantics by `PEquiv.Refute.refutes`, whose theorem `refutes_sound` gives non-equivalence; the witness bytes are printed; an assignment on which a side is outside the subset, such as a comparison of pointers past the end, is not a witness, since the semantics says nothing there), `Refused` (an instruction outside the checked fragment, or a solver's assignment that takes a side outside the subset), `Unknown` (proof rejected, solver failure or time limit).

Not in the checked fragment yet: funnel shifts at widths that are not powers of two, integer parameters wider than 64 bits, vector `select` on a scalar condition, poison constants, vector return values. `mul` is a shift-and-add circuit over the bits of the second operand (`PEquiv.Circuit.Mul`; `nuw` and `nsw` compare a double-width product): a constant factor costs one adder per set bit, so small constants such as 10 are quick, but `x * -1` at i32 or a product of two variables wider than 8 bits does not finish within the time limit (`PEQUIV_TIME_LIMIT`, 300 s by default; the run is then `Unknown` and the solver is stopped with the checker). Division is a restoring divider (`PEquiv.Circuit.Div`: one subtract-and-select per dividend bit); the signed forms divide the magnitudes and negate the quotient or remainder (`PEquiv.Sym.Div`), and the executor continues only under a literal that holds exactly when the division is defined, so a pair where A can divide by zero is reported, not assumed away. The same division on both sides is shared (see below), a constant divisor against a shift is immediate, a 64-bit `srem` against the `urem` of the magnitudes with the sign put back takes about 1 s, `x / 10` at 16 bits against its multiply-and-shift form takes 4 s, but at 32 bits it does not finish within 300 s, and neither does a 64-bit division against the same division done on 128 bits, nor a 64-bit remainder against `a - (a / b) * b` (a multiplier against the divider). Control flow that joins is merged: the executor (`PEquiv.Sym.Front`) keeps a frontier of guarded states, merges the states waiting at the same block and runs each block once. `FUEL` bounds the number of blocks executed per function after merging.

Structural hashing: `PEquiv.Circuit` keeps its AND and XOR gates in tables keyed by their inputs (`PEquiv.Trie`, binary tries over the literal numbers), so a gate asked for twice is one node, and a XOR of negated inputs is the same node negated. The tables carry their invariant in the circuit type (each entry names the gate it points to, whose inputs lie below it), so every builder lemma holds unchanged; `PEquiv.Circuit.Test` checks by evaluation that the tables are used. Two sides that compute the same thing the same way then share their nodes. Before, CaDiCaL did not show two copies of one 64-bit `urem` of magnitudes equal within 120 s (its congruence closure merged about 2,500 of the 34,000 gates; Kissat took 0.5 s); with hashing the circuit has half the variables and the pair takes 1.3 s, the CEL remainder pairs 14 to 22 s (alone and in the suite under load) instead of more than 300 s, and the cron pairs about 9 s instead of 24 to 31 s. Building the circuits takes about twice as long (0.38 s for 34,000 gates).

The solver: by default `tools/check-pair.sh` runs `tools/solver-portfolio.pl`, which starts CaDiCaL's default configuration and, when it has not answered after 60 s (`PEQUIV_PORTFOLIO_DELAY`), its `--unsat` configuration next to it; the first answer wins and the other is stopped. Neither configuration is best everywhere: before hashing, `--unsat` took 4.6 s on the 64-bit remainder of magnitudes that the default left unanswered after 150 s, but made the CRC and cron pairs 10 to 30 s slower, so it only joins pairs that are already slow. `PEQUIV_SOLVER` names a single solver command instead. `test/solver-portfolio.sh` (part of `make test`) checks the race with scripted solvers, including that no solver outlives a time limit.

`make test-e2e-checked` runs the consumer kernels through this path. It needs OCaml 5.3.0 in the opam switch `pequiv`. `tools/check-pair.sh` refuses to run when `build/pair-checker` is missing or older than a proof module or the driver. A pair takes about 0.2 to 0.7 s plus the solver (it took about 3 s when every pair was extracted and compiled on its own); the 216 cases of `make test-e2e-checked` took about 24 s on 8 jobs (111 s before), with the same verdicts; with the CEL, frame-prefix and `mul` cases and the time-limit check it is 244 cases in about 57 s under load, and with the CRC cases 262 cases in 20 to 33 s.

The CRC pairs compare the shipped hardware build with the shipped byte loop on 1, 8 and 9 bytes; every longer input is a sequence of these steps on the same state. A length that is not a constant is refused: after the 8-byte loop the byte loop starts at a merged index, the bound checks of its loads no longer fold to a constant, and the merged executor unrolls it until `FUEL` runs out. The 8-byte step takes about 6 s and the 9-byte case 9 to 15 s on an idle machine, nearly all in CaDiCaL (about 2,200 to 2,600 variables of mostly xor gates). The hard part is that the two sides group the same xor chains differently: folding a literal against its complement halved the fireemu circuit (4,383 to 2,335 variables) but left the solver time where it was (6.6 s before, 6.8 s after, CaDiCaL alone, interleaved).

## Span mode

`tools/check-span.sh A.ll FN_A B.ll FN_B CERT.fst` compares two functions of type `(ptr, i64) -> ...` for every buffer length below 2^63:

- `PEquiv.Verdict.Span.check_span_sound`: if `check_span fa fb cert proofs` returns true, then `PEquiv.Equiv.Span.equivalent_span fa fb`: for every initialized buffer of length `n < 2^63` passed as `(buffer, n)` and every way of resolving `freeze`, both functions return the same defined value.
- The certificate (`PEquiv.Span.Thm.cert`, see `test/span/*.cert.fst`) lists cut points: a pair of blocks, the live registers of each side, an invariant written as a straight-line IR program over the length and those registers, a rank that must decrease, the register that gives the window origin, and the window width. Nothing in it is trusted: a wrong certificate gives `Unknown` or `Refused`.
- The checker builds one obligation for the entry and one per cut. Each starts from fresh values that satisfy the invariant, runs both sides until every path has returned or reached a cut, and asks that the returns agree or the reached cut's invariant hold with a smaller rank. Each obligation is a separate CNF with its own LRAT proof. `PEquiv.Span.Thm` turns the obligations into the theorem by strong induction on the rank.
- Memory in an obligation is a window of `width` symbolic bytes at the origin; a read outside it makes the obligation fail to build.
- Live registers may be pointers. An invariant reads a pointer's offset in the buffer with `IBitcast TPtr r (TInt 64)`; this form is not LLVM IR (the translator refuses casts that involve pointers), so it only occurs in certificates. `test/span/ascii-index-ptr.cert.fst` relates an index loop to a pointer loop that stops at the end pointer.
- The driver keeps only the proof steps the empty clause depends on (`tools/lrat_trim.ml`, untrusted).

Verdicts: `Equal (checked, every length)`, `Unknown` (an obligation is satisfiable: the invariant is too weak or the functions differ; the driver prints the length, live values and window of the assignment), `Refused` (an obligation could not be built).

`make test-span-checked` builds `span_is_pure_ascii` from `../pulsetok` four ways (`scripts/emit-span-ir.sh`) and runs the cases of the PICT table `test/span/span.cases.tsv`: both pairs, five edits of the SIMD source, three edits of each certificate, and a lying solver; every edit must keep the pair from coming out Equal. The 27 cases take about 50 s with 8 jobs on an Apple M-series machine; NEON = scalar alone takes about 35 s (SAT 18 s for the 16-byte loop with CaDiCaL's `--unsat` preset, proof check 10 s).

## Companion tools

These wrappers delegate verdicts to the existing CLIs (`scripts/pequiv-check`, `tools/check-pair.sh`, `tools/check-span.sh`) and do not widen any soundness guarantee:

- `tools/pequiv-report.py`: runs `smt` or `checked` mode and emits a machine-readable JSON verification record (verdict, contract, input/checker SHA-256, translator revision).
- `tools/pequiv-explain.py`: formats counterexamples (`bytes`, scalar arguments, return bit-diffs), diagnostic UB hints from the IR, and SAT gate-breakdown complexity profiles (`--profile`, `--profile-only`, or automatic on `Unknown`).
- `tools/pequiv-oracle.py`: independently cross-checks inputs with `llvm-as`, native `clang` execution on boundary/witness vectors, and optional `alive-tv` when installed.
- `tools/span-scaffold.py`: inspects loop headers and `phi` nodes in two functions and outputs an **unverified** `.cert.fst` scaffold to be completed and verified with `tools/check-span.sh`.
- `tools/span-synth.py`: synthesizes candidate span-mode `.cert.fst` certificates (including 1-cut index/pointer loops and 2-cut 16-byte SIMD + 1-byte tail loops) and verifies them via `tools/check-span.sh`, writing `--out` only when `Equal (checked, every length)` succeeds (`make test-span-synth`).
- `tools/pequiv-suite.py`: runs a declarative JSON suite manifest (fresh IR builds, optional source mutations, parallel `smt` / `checked` / `span` checks, writable output buffers, SHA-256 verdict caching via `--cache-dir`, PR Markdown summary via `--markdown`, and a machine-readable JSON summary report).
- `tools/pequiv-compare.py`: one-command frontend that accepts C headers (`--header FILE --fn FN`), C sources (`.c`), or LLVM IR (`.ll`), compiles fresh IR when needed, runs `smt` or `checked` mode (including `--out-param`/`--out-bytes`/`--out-init`), formats any counterexample, and optionally cross-checks with `tools/pequiv-oracle.py` (`--oracle`) or writes an atomic JSON report (`--report`).
- `tools/tcb-audit.py`: audits the Trusted Computing Base (`make test-tcb`): verifies zero `admit`/`assume val`/`--lax` across `proof/fstar/`, verifies `tools/driver.ml` verdict gating, checks binary freshness, and proves `pequiv tokens` decodes to the exact `pequiv fstar` term via F* NBE.

## IEEE 754 binary64 (`double`) and writable output buffers

- **IEEE 754 `double` and `fcmp`**: `double` values, hex/decimal float constants, `bitcast double <-> i64`, `load`/`store`/`select`/`phi` on `double`, and all 16 `fcmp` predicates (`false`, `oeq`..`ord`, `ueq`..`uno`, `true`; fast-math flags refused) are modelled on both the SMT and F* checked paths (`PEquiv.Sym.F64`, 2,304 hardware-verified rows in `PEquiv.Sem.TestF64`, `make test-f64`). Padded `f64` data layouts (alignment > 64 bits) and escaped data layouts are refused, and `tools/check-pair.sh` / `tools/check-span.sh` compare canonical IR type signatures (`pequiv sig`) so `double` and `i64` cannot be equated.
- **Writable output buffers (checked path)**: `tools/check-pair.sh A.ll FN_A B.ll FN_B BYTES FUEL --out-param K --out-bytes M [--out-init poison|zero|symbolic]` verifies functions that write into a disjoint, 16-byte-aligned output pointer parameter `K` of `M` bytes (1..64), including `void`-returning and `range(...)`-returning functions (`make test-outbuf`). Under `--out-init poison` (default), every byte in `0..M-1` must be initialized before return; under `--out-init zero`, bytes start zero-initialized; under `--out-init symbolic`, bytes are universally quantified over all 2^(8*M) arbitrary initial values (proving conditional writes never clobber caller data).
- **Checked arithmetic intrinsics**: `llvm.{u,s}{add,sub,mul}.with.overflow.iN` paired with `extractvalue { iN, i1 } %p, 0|1` (emitted by `clang -O2` for `__builtin_*_overflow` / C23 `<stdckdint.h>` and Rust `checked_*`) are lowered on both the SMT and F* checked paths (`make test-ovf`).

## Recent hardening

- Function attributes and attribute groups (`attributes #N = { ... }`, including call-site `#N` trailers) are validated in `src/attributes.h`; unmodelled contracts such as `noreturn`, unknown attributes, undefined/duplicate groups, `memory(none)` on functions that load from argument pointers, `memory(argmem: read)` / `readonly` on functions that store to an output buffer, and `writeonly` on functions that load from an output buffer are refused (`Unsupported`).
- `noundef` on call arguments and call results is modelled as `PEquiv.IR.INoundef` (immediate UB if any lane is poison) on both the SMT and checked paths.
- Vector `freeze` is refused on the SMT path (which tracks one poison bit per vector) and remains supported with per-lane poison on the checked path.
- `scripts/pequiv-check` checks the exit code and answer syntax of both Z3 invocations so solver crashes always yield `verdict: Unknown` with exit status 3 (modelled in `verification/tla/SolverCheck.tla`).
- `make test-fuzz-smoke` (libFuzzer + ASan/UBSan) and `make test-tfuzz-smoke` (`../targeted-fuzzing` `libtf_fuzzer.a` + ASan/UBSan) fuzz the C translator across default, SMT, and writable-output-buffer modes; `make test-oracle` cross-checks `test/cases.tsv` against `llvm-as` and native `clang` execution; `make test-e2e-checked` regenerates `build/e2e` via `e2e-ir` before running the checked suite.

## License

MIT License (see `LICENSE`).
