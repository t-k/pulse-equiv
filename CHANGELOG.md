# Changelog

All notable changes to PulseEquiv are documented in this file.
The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [0.10.2] - 2026-12-22

### Fixed
- **Suite cache soundness & freshness (`tools/pequiv-suite.py`, `tools/pequiv-compare.py`, `tools/pequiv-report.py`)**:
  - Included `PEQUIV_FOOTPRINT` in checked-mode cache keys so a cached `Equal (checked)` verdict computed without footprint enforcement can never be reused when `PEQUIV_FOOTPRINT=lhs-implied` or `window` is enabled; recorded `contract.footprint` (`null` when unset/empty) consistently across `pequiv-suite.py`, `pequiv-compare.py`, and `pequiv-report.py`.
  - Included Z3 binary SHA-256 and `z3 --version` in SMT-mode cache keys (resolving bare executable names via `PATH` only, never executing a CWD `./z3` file, and passing the resolved path via `Z3_EXE` to `scripts/pequiv-check`).
  - Added `tools/driver.ml` and recursive `proof/fstar/*.fsti` hashing plus checker executability/freshness checks before returning cached `checked`/`span` verdicts.
- **TCB audit gate hardening (`tools/tcb-audit.py`, `Makefile`)**: widened forbidden F\* patterns to catch `assume` (including `assume (...)`, `assume False`, `assume Ax : ...`, `_assume`), `admit1`, `admitP`, `[@@admitted]`, `[@@admit_termination]`, `admit_all`, `tadmit`/`tadmit_t`, `magic`/`magic_dump`, `--admit_except`, and `--warn_error`, added `--report_assumes error` to `verify-fstar` in `Makefile`, and added `test/tcb-audit-test.py`.
- **Self-loop helper call inlining (`src/pequiv.c`)**: `lower_inline_calls` now rewrites `phi` incoming labels in the pre-call prefix block (`orig_lbl -> cont_lbl`), allowing internal/private helper calls inside self-looping basic blocks to be proved in checked mode.
- **Explicit entry block labels (`src/pequiv.c`)**: `parse_module_fn` now accepts explicit entry block labels (`entry:`, `start:`, etc.) instead of rejecting them as an empty implicit `%0` block, while still rejecting genuinely empty entry blocks and checking explicit entry labels for collisions with `returned` parameters.
- **Checker freshness false positives & `make test` stability (`tools/check-pair.sh`, `tools/check-span.sh`, `test/shell-abort.sh`, `Makefile`)**: restricted `find` freshness checks to `-type f` (`*.fst`/`*.fsti` under `proof/fstar` and driver `.ml` files) so directory mtime updates or editor temp files do not trigger false staleness; `test/shell-abort.sh` skips missing/stale checkers in `make test` and enforces them via `PEQUIV_REQUIRE_CHECKER=1` in `make test-checked`.

### Changed
- **Inliner peak memory reduction (`src/pequiv.c`)**: `parse_module_fn` now grows `fn->ins` and `fn->blocks` dynamically from small initial capacities (64 / 16) up to `MAX_INSTRUCTIONS` / `MAX_BLOCKS` (with index-based `open_switch_idx`), reducing peak memory for 64 inlined calls from ~916 MB to ~19 MB.
- **Pinned CI/Release OCaml opam package versions (`.github/workflows/ci.yml`, `.github/workflows/release.yml`)**: pinned `zarith=1.14` and companion OCaml libraries installed during checker builds.

## [0.10.1] - 2026-12-22

### Changed
- **DAG topological block scheduling in `PEquiv.Sym.Front` (`topo_rank_opt`)**: when the CFG reachable from block 0 is acyclic, checked-mode symbolic execution (`srunm_r`) now schedules frontier blocks by Kahn topological rank (using tail-recursive `PEquiv.Trie` helpers in $O((V + E) \log V)$) instead of raw block numbering, ensuring merge points wait until all predecessor paths have run. Cyclic CFGs (including self-loops) keep the original block numbering, and if topological execution runs out of fuel or hits an unsupported instruction after merging path-local constants, `srunm_r` automatically retries from the initial state in the original block order. Eliminates repeated slow-path re-execution on non-topological `clang -O2` DAGs (reducing `pulsec` `pequiv_custard_trivia_from16` from 640,019 vars / 2,086,421 clauses / 272.59s–300s timeout to 154,647 vars / 500,394 clauses, completing `Equal (checked)` within 300s even under concurrent load) without changing IR tokens, Span certificates, or the F\* soundness theorem.

## [0.10.0] - 2026-12-18

### Added
- **Packed struct constant byte LUT parsing (`try_parse_const_global`)**: accepts non-interposable (`internal`/`private`) constant packed structs of `[Ni x i8]` and `i8` fields (`<{ [123 x i8] c"...", [133 x i8] zeroinitializer }>`, mixed packed structs, and whole-struct `zeroinitializer`) up to 256 total bytes as emitted by `clang -O2` for zero-tailed 256-byte lookup tables, while refusing unpacked structs, non-`i8` fields, field-type/count mismatches, and oversized (`> 256` bytes) tables.
- **Calling convention support (`ccc`/`fastcc`/`coldcc`) and same-module `internal`/`private` helper inlining (`lower_inline_calls`)**: parses `ccc`/`fastcc`/`coldcc` on both `define` and `call`/`tail call`/`notail call` instructions (rejecting calling-convention mismatches and non-`ccc` calls to LLVM intrinsics) and safely inlines non-recursive, bounded-depth same-module `internal`/`private` helper calls with collision-proof alpha-renaming, caller block splitting and successor `phi` rewriting, multi-return `phi` merging, and strict preservation of `noundef`, `range`, `memory(...)`, `readonly`, `readnone`, `noalias`, and `tail call` + `alloca` UB contracts without changing the F\* TCB.

## [0.9.2] - 2026-12-17

### Changed
- **16-bit widening multiply narrowing & canonical operand ordering (`lower_dot` + `lower_narrow_mul`)**: narrows `OP_DOT` (`@llvm.aarch64.neon.{sdot,udot}.*`) and general widening 8-bit multiplies (`mul [nsw] iN (sext i8 -> iN), (sext i8 -> iN)` when `!nuw`, and `mul [nsw][nuw] iN (zext [nneg] i8 -> iN), (zext [nneg] i8 -> iN)` for `N > 16`) to bit-exact `i16` multiplies followed by `sext`/`zext`, and canonically orders commutative `OP_MUL` operands by input-buffer offset. Eliminates 60s SAT bit-blasting timeouts when proving Clang `-O2` scalar C loops (`mul nsw i32 %b, %a`) against ARM64 NEON `vdot_s32` / `vdotq_s32` (`dot4`: 1.1s checked, `dot8`: 12.2s checked, `dot16`: 51.6s checked) without changing the F\* TCB.

### Fixed
- **Deterministic `solver-portfolio.sh` `both-fail` test**: uses `delay=30` so the second solver starts strictly after the first fails, eliminating a scheduling race between concurrent zero-delay failing solvers.

## [0.9.1] - 2026-12-17

### Fixed
- **macOS runner NEON E2E portability in `test/dot.py`**: replaced `vaddvq_{s,u}32` / `vaddv_{s,u}32` with `vpaddq_{s,u}32` / `vpadd_{s,u}32` + `vget{q}_lane_{s,u}32` in the Clang ARM64 NEON E2E test so older Apple Clang toolchains on GitHub Actions `macos-latest` runners do not emit legacy `@llvm.aarch64.neon.saddv` intrinsics.

## [0.9.0] - 2026-12-17

### Added
- **ARMv8.2-A NEON `@llvm.aarch64.neon.{sdot,udot}.*` dot-product lowering**: supports `@llvm.aarch64.neon.sdot.v4i32.v16i8`, `@llvm.aarch64.neon.udot.v4i32.v16i8`, `@llvm.aarch64.neon.sdot.v2i32.v8i8`, and `@llvm.aarch64.neon.udot.v2i32.v8i8` (`vdotq_s32` / `vdotq_u32` / `vdot_s32` / `vdot_u32`) on both SMT and F\* checked paths via little-endian `<4L x i8>` -> `<L x i32>` bitcast, byte-lane shift/trunc, `sext`/`zext` to `i32`, and wrap-around multiply-accumulate lowering, preserving all 3 argument and return `noundef` UB contracts and lane-independent poison propagation in the F\* semantics. Enables sub-second F\* LRAT verification of `llama.cpp` Q8_0 16-byte and 32-byte `vdotq_s32` dot-product kernels without changing the F\* TCB.

## [0.8.0] - 2026-12-17

### Added
- **Pointer parameter `nofree` attribute support**: accepts the `nofree` parameter attribute emitted by `rustc --emit=llvm-ir` (for both read-only input pointers and writable output pointers) on both SMT and F\* checked paths, while refusing `nofree` on non-pointer parameters (`i32`/`i64`/`double`, etc.). Sound because the accepted IR subset has no deallocation instructions or external calls.
- **Trailing `!guid !N` function metadata support**: accepts ThinLTO `!guid !<digits>` metadata attachments placed after all function attributes immediately before `{` on `define` headers, while refusing misplaced attributes after `!guid !N`, malformed metadata nodes, and `!guid` inside attribute groups.

## [0.7.0] - 2026-12-17

### Added
- **ARM64 NEON `@llvm.aarch64.neon.addp.*` pairwise addition lowering**: supports `@llvm.aarch64.neon.addp.{v8i8,v16i8,v4i16,v8i16,v2i32,v4i32,v2i64}` (`vpaddq_u8` / `vpadd_u8` / `vpaddq_u16` / `vpaddq_u32` / `vpaddq_u64`) on both SMT and F\* checked paths via even/odd `shufflevector` + wrap-around `add` lowering (using `tbl2` for `<16 x i8>`), preserving argument and return `noundef` UB contracts. Enables F\* LRAT verification of `simdjson` ARM64 NEON `to_bitmask()` idioms (16-byte 3-stage and 64-byte 4-stage `vpaddq_u8` chains) without changing the F\* TCB.
- **Constant-lane `extractelement` lowering (`<= 128` bits)**: supports `extractelement <N x iW> <vec>, iK <const_idx>` up to 128 bits on both SMT and F\* checked paths (used by NEON `vgetq_lane_u16` / `vgetq_lane_u64` in `to_bitmask()`), refusing non-constant or out-of-range indices and vectors wider than 128 bits.

## [0.6.5] - 2026-12-17

### Fixed
- **Linux release tarball glibc portability (`<= GLIBC_2.39`)**: `.github/workflows/release.yml` now builds `linux-x86_64` releases on `ubuntu-24.04` (glibc 2.39) instead of `ubuntu-latest` (Ubuntu 26.04 / glibc 2.42), asserts `readelf --version-info` requires `<= GLIBC_2.39` across `pequiv`, `pair-checker`, `span-checker`, and bundled `libgmp.so`, verifies both checkers resolve bundled `lib/libgmp.so`, and re-verifies the unpacked tarball inside a clean `debian:13-slim` (glibc 2.41) container before publishing.
- **`pequiv-compare.py` exit code on launcher/verdict failure**: when the underlying checker emits 0 or multiple `verdict:` lines (for example, dynamic-loader failure on startup), `tools/pequiv-compare.py` now always exits with code `4` (`verdict: Error`) instead of forwarding the child exit code and colliding with `1` (`NotEqual (replayed)`).
- **`pequiv-compare.py` output-buffer contract JSON recording**: `--out-param`, `--out-bytes`, and `--out-init` (defaulting to `"poison"`) are now validated before IR emission and recorded in the `contract` object of `--json` / `--report` output using the same schema as `tools/pequiv-suite.py`.
- **Minimal Linux `sha256sum` fallback**: `scripts/emit-ir.sh`, `scripts/emit-fn-ir.sh`, and `scripts/emit-span-ir.sh` now fall back to `sha256sum` via stdin redirection when `shasum` is absent.

### Changed
- **CI and Release Checked/Span/TCB verification gates**: `.github/workflows/ci.yml` now runs a dedicated `F* / Checked / Span / TCB` job (`make test-checked`) alongside the fast `C / Python / SMT / Oracle / Fuzz` job, and `.github/workflows/release.yml` gates publication on `make test-checked` plus non-trivial unpacked tarball smoke tests (`test/smoke-release-tarball.sh`, covering SMT/Checked distinct pairs, counterexample replay, output-buffer contract JSON, non-empty LRAT bundle prove/replay, and 2-cut 16-byte SIMD Span verification).

## [0.6.2] - 2026-12-16

### Fixed
- **Release checker OCaml ABI portability**: `Makefile` and `.github/workflows/release.yml` now support `FSTAR_ML_SRC` to compile F\*'s official `Prims.ml` and `FStar_List_Tot_Base.ml` from the SHA-256-verified `fstar-v2026.11.15-src.tar.gz` archive instead of linking prebuilt `fstar.lib` `.cmi`/`.cmxa` files, avoiding OCaml `Stdlib` interface hash mismatches on Linux release runners.

## [0.6.1] - 2026-12-16

### Fixed
- **F\* `PEquiv.Inputs.orc_word` Z3 rlimit stability**: added `#push-options "--z3rlimit 20"` and `assert (x / 1 == x)` in `proof/fstar/PEquiv.Inputs.fst` so clean-cache F\* verification of all 60 modules succeeds deterministically under Z3 5.4.1 on both Linux and macOS release runners.

## [0.6.0] - 2026-12-16

### Added
- **AVX-512 `vpternlog` intrinsic lowering**: supports `@llvm.x86.avx512.pternlog.{d,q}.{128,256,512}` (`<4 x i32>`, `<8 x i32>`, `<16 x i32>`, `<2 x i64>`, `<4 x i64>`, `<8 x i64>`) on both SMT and F\* checked paths via Shannon-expanded vector bitwise lowering, preserving `noundef` and poison propagation for all 3 operands even when simplified formulas drop an operand, and rejecting non-constant or out-of-range (`> 255`) immediates. Also adds `avx512f` and `avx512vl` to the allowlisted `--isa` flags in `scripts/emit-ir.sh`, `scripts/emit-fn-ir.sh`, and `tools/pequiv-suite.py`.
- **Non-uniform constant-mask `shufflevector` lowering**: supports arbitrary constant-mask `shufflevector` instructions (including NEON `vzip1q_u8`/`vzip2q_u8` interleaves for 16B→32B hex encoding, reversals, concatenations, slices, and single-operand shuffles with an unreferenced `poison`/`undef` peer) on both SMT and F\* checked paths. `<16 x i8>` -> `<8|16 x i8>` shuffles lower directly to a single `tbl1`/`tbl2` instruction; general `<= 128`-bit shuffles lower via grouped shift/mask/or bitcasts.
- **Bundled `pair-checker` and `span-checker` in release tarballs**: `linux-x86_64` and `macos-arm64` GitHub Release archives now include precompiled F\*-extracted `bin/pair-checker` and `bin/span-checker` binaries alongside a bundled LGPL-3.0 `lib/libgmp.*` shared library (relative `$ORIGIN/../lib` / `@loader_path/../lib` lookup, `THIRD_PARTY_LICENSES/` notices included), enabling solver-free `pequiv-bundle.py` replay on clean CI runners without installing F\*, OCaml, or GMP.
- **Consistent `bin/` checker fallback across all tools**: `tools/pequiv-bundle.py`, `tools/pequiv-compare.py`, `tools/pequiv-report.py`, `tools/pequiv-suite.py`, `tools/check-pair.sh`, and `tools/check-span.sh` now uniformly select executable `build/` binaries first and fall back to `bin/` in unpacked release tarballs, and `pequiv-bundle.py` snapshots bundled sibling `lib/libgmp.*` libraries into its private workdir.

## [0.5.0] - 2026-12-16

### Added
- **`returned` parameter attribute support**: accepts the `returned` parameter attribute emitted by `clang -O1`/`-O2`/`-O3` on both SMT and F\* checked paths after statically verifying that the function is non-`void`, at most one parameter carries `returned`, its type matches the return type, no parameter/instruction/explicit block label collides with the parameter name (normalizing numeric local identifiers), and every `ret` instruction in the function directly returns that parameter. Functions whose `ret` returns another value or expression are refused (`Unsupported` / `Refused`) so no UB contract is silently dropped.
- **Solver-free proof bundle tool (`tools/pequiv-bundle.py`)**: adds `prove-pair`/`replay-pair` (`pequiv-bundle-v1`) and `prove-span`/`replay-span` (`pequiv-span-bundle-v1`) to archive and independently replay F\*-checked LRAT proof bundles without re-running the SAT solver.
- **F\*-verified `PEquiv.Footprint` gate & `capabilities --json`**: adds `PEquiv.Footprint` (`footprint_ok` in `build/pair-checker`) and `pequiv capabilities --json` for machine-readable translator/checker capability reporting.
- **F\*-verified R1 directional refinement spec (`PEquiv.Refine`)**: adds the formal directional refinement specification module in `proof/fstar/PEquiv.Refine.fst`.

## [0.4.1] - 2026-12-13

### Fixed
- **Checked-mode multi-pointer input refusal**: `resolve_slots` now rejects functions taking more than one non-output pointer parameter (`functions may take at most one input pointer parameter, found N`), so `--mode checked` (`tools/check-pair.sh` / `tools/pequiv-compare.py`) reports `verdict: Refused` (exit 3) instead of aliasing both pointer arguments to the single input buffer and reporting a spurious `NotEqual (replayed)` (or unsound `Equal (checked)`). Zero-input-pointer scalar/output-only functions and single-input + `--out-param` functions remain accepted.
- **`readnone` parameter attribute support**: accepts the `readnone` parameter attribute emitted by `clang -O2` for unused pointer parameters (such as `--bytes 0` wrappers) on both SMT and F\* checked paths, while refusing non-pointer `readnone` parameters, conflicting parameter attributes (`readonly` / `writeonly` / `writable` / `initializes(...)`) in either order, and any body load/store accessing a `readnone` input or output pointer.

## [0.4.0] - 2026-12-13

### Added
- **Vector `insertelement` and `shufflevector` splat lowering**: supports NEON `vdupq_n_u8(runtime_scalar)` splat idioms (`insertelement <N x iW> poison|undef, iW %val, iK c` + uniform `shufflevector` with `zeroinitializer`, `splat (i32 c)`, or `<i32 c, ...>` masks), general constant-lane `insertelement` on non-poison bases (`<= 128` bits) or 1-lane vectors, and uniform-mask `shufflevector` splats from regular vectors on both SMT and F\* checked paths.
- **AVX2 `@llvm.x86.avx.ptestz.256` and allowlisted ISA flags**: lowers `@llvm.x86.avx.ptestz.256(<4 x i64>, <4 x i64>) -> i32` to `and` + `llvm.vector.reduce.or.v4i64` + `icmp eq 0` + `zext` on both SMT and F\* checked paths; adds allowlisted `--isa <name>` to `scripts/emit-ir.sh` / `scripts/emit-fn-ir.sh` and `"isa": [...]` to `tools/pequiv-suite.py` builds (`avx2`, `avx`, `sse4.2`, `sse4.1`, `ssse3`, `bmi`, `bmi2`, `popcnt`, `crc32`, `pclmul`, `aes`, `sha2`).
- **Constant global `[N x i8]` LUT GEP lookup**: parses top-level non-interposable (`private`/`internal`) `constant [N x i8]` arrays (`1..256` bytes, `c"..."` / `[i8 ...]` / `zeroinitializer`) and lowers `getelementptr [N x i8], ptr @lut, 0, idx` + `load i8, align 1` (and direct `load i8, ptr @lut, align 1`) with strict `[0, N)` bounds UB checks and `tbl1..tbl4` lookups on both SMT and F\* checked paths.
- **Constant-length `@llvm.memset.p0.{i64,i32}` lowering**: expands non-volatile constant-length `memset` calls (`0..1024` bytes, constant or runtime byte value) into aligned `getelementptr` + `store` chunks targeting writable output buffers or local `alloca` objects on the F\* checked path, refusing write-forbidding call-site attributes, `tail call` into local `alloca`, and uncheckable zero-length `noundef`/aligned calls.

## [0.3.1] - 2026-12-13

### Fixed
- **Checked-mode fuel exhaustion diagnostics**: `PEquiv.Sym.Front.srunm_r`, `PEquiv.Miter.miter_r`, `PEquiv.Verdict.problem`, and `tools/driver.ml` now distinguish symbolic-execution fuel exhaustion from constructs outside the checked fragment. Exhausting `--fuel` prints `verdict: Refused (fuel exhausted: <N>; try a larger --fuel)` (exit code 3, unchanged) instead of `Refused (outside the checked fragment)`.

## [0.3.0] - 2026-12-13

### Added
- **Precompiled span-mode checker (`build/span-checker`)**: added `PEquiv.Decode.Span`, `PEquiv.Verdict.Span.Tokens`, and `tools/cert_parse.ml` so `tools/check-span.sh` runs a precompiled F*-extracted checker instead of running `fstar.exe` and `ocamlopt` on every invocation (cutting `span_ascii_ptr` from 1.66s to 0.18s and `test/span-synth.py` from 6.50s to 1.63s). Run `make -j8 build/span-checker` before using `tools/check-span.sh`.
- **Single-process pair translation (`pequiv pair-tokens`)**: translates both sides and checks signature compatibility in one `pequiv` process, eliminating redundant file copies and subprocesses in `tools/check-pair.sh` and `tools/check-span.sh`.

### Changed
- **F*-verified CNF and LRAT optimizations**:
  - Added cone-of-influence dead-gate elimination and Plaisted–Greenbaum polarity-aware Tseitin encoding in `PEquiv.Cnf.fst` (reducing CNF clauses by ~30% on 16-byte NEON span obligations).
  - Added constant-carry absorption for `LConst true` inputs in `PEquiv.Circuit.full_add`.
  - Replaced the 4-way LRAT trie and allocating `reduce` with an 8-way clause trie, split positive/negative 8-way variable tries, and zero-allocation tail-recursive `classify`/`all_false` in `PEquiv.Lrat.fst` (cutting LRAT checking time by 32–40%).
- **Binary LRAT & fast I/O**: `tools/driver.ml`, `tools/span-driver.ml`, and `tools/lrat_trim.ml` now use CaDiCaL's binary LRAT format by default (with automatic ASCII fallback), flat CSR arrays, buffered DIMACS output, and direct byte-scanning token input.
- **Zero-polling solver portfolio & parallel test generation**: `tools/solver-portfolio.pl` now uses blocking `waitpid` with `SIGALRM` instead of 20ms polling; `test/run-tests.sh` parallelizes PICT case generation and `llvm-as` checks; `src/pequiv.c` uses `let`-sharing in `emit_fcmp`; `tools/tcb-audit.py` and `tools/pequiv-suite.py` now audit and hash `build/span-checker` and `tools/cert_parse.ml`.

## [0.2.0] - 2026-12-13

### Changed
- **Refuse `!tbaa` metadata (`Unsupported` / `Refused`)**: conflicting TBAA tags on overlapping accesses are UB in LLVM, so `src/pequiv.c` no longer treats `!tbaa` as harmless. Compile C inputs with `-fno-strict-aliasing` (`scripts/emit-ir.sh`, `scripts/emit-fn-ir.sh`, and `scripts/emit-span-ir.sh` now pass `-fno-strict-aliasing` automatically).
- **Explicit input-buffer contract in output and JSON**: `scripts/pequiv-check` and `tools/check-pair.sh` print the shared input buffer contract (`shared input buffer (N bytes, 16-byte aligned)`), and JSON reports (`pequiv-compare.py`, `pequiv-suite.py`, `pequiv-report.py`) include `"shared_input_buffer": true`.
- **Fuzzing engine**: `make test-fuzz-smoke` and GitHub Actions CI now default to `targeted-fuzzing` (`tf-cc` / `libtf_fuzzer.a`), falling back to `libFuzzer` when `tf-cc` is not installed.

### Fixed
- **Release archive binary lookup**: `scripts/pequiv-check`, `tools/check-pair.sh`, `tools/check-span.sh`, `tools/pequiv-compare.py`, `tools/pequiv-suite.py`, `tools/pequiv-report.py`, and `tools/span-synth.py` now fall back to `<root>/bin/pequiv` when `<root>/build/pequiv` is absent, so unpacked GitHub Release tarballs work out-of-the-box. Release CI now smoke-tests the unpacked tarball directly.

## [0.1.1] - 2026-12-13

### Changed
- Rewrote `README.md` with self-contained quick-start examples, installation instructions, verdict tables, and TCB documentation for external users.

### Fixed
- Updated the macOS release runner in `.github/workflows/release.yml` from retired `macos-14` to `macos-latest` (Apple Silicon arm64).

## [0.1.0] - 2026-12-13

### Added
- **SMT equivalence checking (`scripts/pequiv-check`)**: translates pairs of LLVM IR functions into QF_BV SMT-LIB2 and verifies absence of undefined behaviour and output equality via Z3 (`OracleEqual`, `NotEqual`, `UndefinedA`, `UndefinedB`, `Unsupported`, `Unknown`).
- **F*-verified LRAT checked path (`tools/check-pair.sh`, `build/pair-checker`)**: bit-blasts both functions in F* (`PEquiv.*`, 56 modules with zero `admit`/`assume val`), checks CaDiCaL LRAT proofs with an F*-extracted checker (`Equal (checked)`), and replays counterexamples through F* concrete semantics (`NotEqual (replayed)`).
- **Span mode for arbitrary buffer lengths (`tools/check-span.sh`, `tools/span-synth.py`)**: proves equivalence of `(ptr, i64)` loop kernels for every buffer length `< 2^63` via strong induction on cut-point certificates, including automatic synthesis for 1-cut index/pointer loops and 2-cut 16-byte SIMD + 1-byte tail loops.
- **IEEE 754 binary64 (`double`) and `fcmp`**: supports `double` values, hex/decimal float constants, `bitcast double <-> i64`, and all 16 `fcmp` predicates on both SMT and F* checked paths (checked against 2,304 hardware-verified rows in `PEquiv.Sem.TestF64`).
- **Writable output buffers (`--out-param`, `--out-bytes`, `--out-init`)**: verifies functions that write into a disjoint, 16-byte-aligned output pointer parameter (`poison`, `zero`, and `symbolic` initial-byte modes), including `void`-returning and `range(...)`-returning functions.
- **Checked arithmetic intrinsics**: supports `llvm.{u,s}{add,sub,mul}.with.overflow.iN` paired with `extractvalue` on both SMT and F* checked paths.
- **Companion tools**: `tools/pequiv-compare.py` (one-command C/IR comparison CLI), `tools/pequiv-suite.py` (declarative JSON suite runner with SHA-256 verdict caching and PR Markdown summaries), `tools/pequiv-report.py`, `tools/pequiv-explain.py` (counterexample formatter + SAT gate-breakdown profiler), `tools/pequiv-oracle.py` (`llvm-as` + native `clang` cross-checker), and `tools/tcb-audit.py` (TCB soundness hygiene & F* NBE round-trip audit).
- **Hardening & CI**: function/call-site attribute validation (`src/attributes.h`), `noundef` UB modelling, libFuzzer + ASan/UBSan smoke harness (`make test-fuzz-smoke`), independent-oracle corpus verification (`make test-oracle`), and GitHub Actions CI & Release workflows.
