# PulseEquiv

**PulseEquiv** is an LLVM IR equivalence checker with an **F\*-verified LRAT proof checker**. Given two C functions or LLVM IR functions (for example, a scalar reference and a SIMD/NEON/SSE2 or bit-twiddling optimization), PulseEquiv proves that for every input satisfying the memory contract:

1. Neither function triggers undefined behaviour (UB) or returns a poison value.
2. Both functions produce identical return values (and, optionally, identical writable output buffer bytes).

Unlike hand-written SMT-LIB models that can drift from shipped C code, PulseEquiv compiles your actual C source with `clang` and checks the resulting LLVM IR directly.

## Verification Modes

| Mode | Command | Trust Model | Best For |
| --- | --- | --- | --- |
| **SMT** | `scripts/pequiv-check` | Trusts `pequiv` translator + Z3 | Fast fixed-size equivalence & counterexample search |
| **Checked** | `tools/check-pair.sh` | **F\*-proved LRAT proof checker** (SAT solver untrusted) | High-assurance proofs, local `alloca`, writable output buffers, CRC/NEON TBL |
| **Span** | `tools/check-span.sh` | **F\*-proved strong induction** over cut-point certificates | Loop kernels over `(ptr, i64 length)` for every length `< 2^63` |

## Installation

### Prebuilt Release Binaries

Download the tarball for your platform from [GitHub Releases](https://github.com/t-k/pulse-equiv/releases) (`linux-x86_64` or `macos-arm64`), verify `SHA256SUMS`, and extract. Each archive bundles `bin/pequiv`, `bin/pair-checker`, `bin/span-checker` (with a bundled LGPL-3.0 `lib/libgmp.*` shared library), `scripts/`, and `tools/` so both SMT checking and solver-free LRAT proof bundle replay work out of the box:

```sh
tar -xzf pulse-equiv-v0.10.1-macos-arm64.tar.gz
./pulse-equiv-v0.10.1-macos-arm64/bin/pequiv --version
```

### Build from Source

**Prerequisites**:
- Required (SMT mode & companion tools): `clang`, `python3`, `z3`
- Optional (Checked & Span modes): `fstar.exe`, OCaml 5.3 (`opam` switch `pequiv`), `cadical`

```sh
git clone https://github.com/t-k/pulse-equiv.git
cd pulse-equiv
make build/pequiv           # C translator (SMT mode)
make -j8 build/pair-checker # F*-extracted LRAT proof checker (Checked mode, optional)
make -j8 build/span-checker # Precompiled span-mode checker (Span mode, optional)
```

## Quick Start

### 1. Compare Two C Functions in One Command

```sh
cat > /tmp/demo.c <<'EOF'
#include <stdint.h>
uint32_t ref_fn(const uint8_t *p) { return (uint32_t)p[0] * 2u; }
uint32_t opt_fn(const uint8_t *p) { return (uint32_t)p[0] << 1; }
EOF

python3 tools/pequiv-compare.py --mode smt \
  --a /tmp/demo.c ref_fn --b /tmp/demo.c opt_fn --bytes 1
# verdict: OracleEqual
```

Switch `--mode smt` to `--mode checked` (once `build/pair-checker` is built) for a machine-checked LRAT proof (`verdict: Equal (checked)`). Add `--oracle` to cross-check with `llvm-as` and native execution, or `--report out.json` for a machine-readable verification record.

### 2. Verify Writable Output Buffers (`--out-param`, `--out-bytes`, `--out-init`)

Check functions that write through a disjoint, 16-byte-aligned output pointer parameter (1..64 bytes), including `void`-returning and conditional-write functions:

```sh
# Full-output contract (--out-init poison, default): every output byte must be written
tools/check-pair.sh a.ll encode_u32_le b.ll encode_u32_le 0 4 --out-param 1 --out-bytes 4

# Conditional-write contract (--out-init symbolic): proves unwritten bytes preserve ALL 2^(8*M) caller values
tools/check-pair.sh a.ll checked_add b.ll checked_add 0 8 --out-param 2 --out-bytes 8 --out-init symbolic
```

### 3. Prove Loop Kernels for Every Buffer Length (Span Mode)

Automatically synthesize and verify a cut-point certificate for `(ptr, i64 length)` loops (supports 1-cut index/pointer loops and 2-cut 16-byte SIMD + 1-byte tail loops):

```sh
python3 tools/span-synth.py \
  --a neon.ll pequiv_entry --b scalar.ll pequiv_entry --out verified.cert.fst
# verdict: Equal (checked, every length)
```

Certificates are completely untrusted: `tools/span-synth.py` only writes `--out` after `tools/check-span.sh` discharges every obligation with an LRAT proof.

### 4. Declarative CI Suite with Caching & PR Markdown Summary

Run multiple C builds (including allowlisted `"isa"` targets such as `["avx2"]`), source mutations, and `smt`/`checked`/`span` obligations from a JSON manifest:

```sh
python3 tools/pequiv-suite.py verification/pequiv.json \
  --cache-dir .pequiv-cache \
  --report build/pequiv-report.json \
  --markdown build/pequiv-summary.md
```

### 5. Counterexample Diagnostics & SAT Gate Profiling

Format counterexamples (input bytes, scalar arguments, return bit-diffs, UB hints) or inspect estimated SAT gate hotspots before running a heavy proof:

```sh
python3 tools/pequiv-explain.py --a a.ll f --b b.ll f --bytes 16
python3 tools/pequiv-explain.py --a a.ll f --b b.ll f --profile-only
```

## Verdicts and Exit Codes

| Mode | Verdict | Exit | Meaning |
| --- | --- | ---: | --- |
| SMT | `OracleEqual` | 0 | No UB and equal outputs on all contract inputs (via Z3) |
| SMT | `NotEqual` / `UndefinedA` / `UndefinedB` | 1 | Counterexample or UB witness found and printed |
| SMT | `Unsupported` | 2 | Input uses an unmodelled IR construct or attribute |
| SMT | `Unknown` | 3 | Z3 timed out or failed |
| Checked | `Equal (checked)` | 0 | F\*-extracted LRAT checker verified the equivalence proof |
| Checked | `NotEqual (replayed)` | 1 | Counterexample replayed through F\* concrete semantics |
| Checked | `Unknown` | 2 | Solver failed, timed out, or proof was rejected |
| Checked | `Refused (fuel exhausted: N; try a larger --fuel)` | 3 | Symbolic execution ran out of block budget (`--fuel N` per side); re-run with a larger `--fuel` |
| Checked | `Refused (...)` | 3 | Outside the checked fragment, IR translation error, or signature mismatch (during symbolic execution, reports the first refusal encountered while exploring side A then side B) |
| Span | `Equal (checked, every length)` | 0 | All cut-point obligations proved for every length `< 2^63` |
| Span | `Unknown` / `Refused` | 2 / 3 | Invariant too weak, functions differ, or obligation refused |
| Any (`pequiv-compare.py`) | `Error` | 4 | Tool execution failure (invalid arguments, missing/unrunnable binary, missing/mismatched verdict, or oracle error) |

## Accepted LLVM IR Subset

PulseEquiv refuses unmodelled constructs rather than silently dropping semantics:

- **Types**: `i1`..`i128`, IEEE 754 `double` (little-endian, unpadded), fixed integer vectors up to 64 lanes, `ptr`.
- **Scalar & Vector Ops**: `add sub mul and or xor shl lshr ashr`, `udiv sdiv urem srem` (with zero-divisor and `INT_MIN / -1` UB), `icmp`, `fcmp` (all 16 IEEE 754 predicates; fast-math flags refused), `zext sext trunc bitcast`, `insertelement` (constant lane / splat idioms up to 128 bits), `extractelement` (constant lane up to 128 bits), `shufflevector` (uniform splat and non-uniform constant masks up to 128 bits, including `<16 x i8>` NEON `vzip1q`/`vzip2q` lowering via `tbl1`/`tbl2`), `select`, `phi`, `freeze`, `br`, `switch`, `ret`.
- **Memory & Objects**: `load`, `getelementptr` (constant and variable indices with `inbounds`/`nusw`/`nuw`, plus `private`/`internal` `constant [N x i8]` lookup tables up to 256 bytes), entry-block `alloca` up to 1024 bytes, `store`, `llvm.memset.p0.{i64,i32}` (non-volatile constant length), `llvm.lifetime.{start,end}` (checked path), and writable output buffers (`--out-param`/`--out-bytes`/`--out-init`).
- **Intrinsics**: `llvm.cttz`, `llvm.{umax,umin,smax,smin}`, `llvm.{uadd,usub,sadd,ssub}.sat`, `llvm.vector.reduce.*`, `llvm.{bswap,ctpop,abs,fshl,fshr,ucmp,scmp}`, `llvm.{u,s}{add,sub,mul}.with.overflow` + `extractvalue`, ARMv8/x86 CRC32/CRC32C, NEON `tbl1`..`tbl4`, `addp.{v8i8,v16i8,v4i16,v8i16,v2i32,v4i32,v2i64}`, and ARMv8.2-A `{sdot,udot}.{v4i32.v16i8,v2i32.v8i8}`, AVX2 `llvm.x86.avx.ptestz.256`, and AVX-512 `llvm.x86.avx512.pternlog.{d,q}.{128,256,512}`.
- **UB, Poison & Attributes**: tracks `nuw`, `nsw`, `exact`, `disjoint`, `nneg`, `samesign`, `range(...)`, `noundef` (`PEquiv.IR.INoundef`), refuses unmodelled `!tbaa` metadata (compile C with `-fno-strict-aliasing`; `scripts/emit-*.sh` do this automatically), and validates function/parameter/call-site attributes (`src/attributes.h`) including `memory(...)`, `readonly`, `readnone`, `nofree` (pointer parameters), `returned` (accepted only when every `ret` directly returns that parameter), `writeonly`, `initializes(...)`, and trailing `!guid !N` function metadata.

## Architecture & Trusted Computing Base (TCB)

- **Proved in F\*** (`proof/fstar/`, 60 modules, zero `admit`/`assume val`/`--lax`): IR semantics (`PEquiv.Sem`), symbolic execution with CFG merging and structural hashing (`PEquiv.Sym.*`, `PEquiv.Circuit.*`), miter soundness (`PEquiv.Miter`), CNF generation (`PEquiv.Cnf`), LRAT proof checking (`PEquiv.Lrat`), concrete counterexample replay (`PEquiv.Refute`), and strong induction for Span mode (`PEquiv.Span.*`).
- **Outside the TCB**: the SAT solver (CaDiCaL), its proof file, LRAT proof trimming (`tools/lrat_trim.ml`), the OCaml driver (`tools/driver.ml`), and Span certificates (`.cert.fst`). A lying solver is rejected.
- **Inside the TCB**: the F\* semantics, the C translator (`src/pequiv.c`, `src/attributes.h`), `PEquiv.Decode`, `read_tokens` in `tools/driver.ml`, F\* extraction, and the OCaml compiler.
- **Automated TCB Audit (`make test-tcb`)**: `tools/tcb-audit.py` checks zero admits across all 60 F\* modules, verifies `tools/driver.ml` verdict gating, checks binary freshness, and proves via F\* NBE that `pequiv tokens` decodes to the exact `pequiv fstar` term.

## Development & Testing

```sh
make test             # Core translator, attributes, report, explain, oracle, suite, compare, span-scaffold
make test-asan        # Core + attributes under ASan + UBSan
make test-checked     # Full Checked + Span + TCB gate (f64, outbuf, ovf, fuel, readnone, returned, nofree, pternlog, shufflevector, addp, dot, const-lut, internal-call, topo-schedule, span-synth, tcb, compare, suite)
make test-f64         # IEEE 754 binary64 & fcmp (SMT + checked)
make test-outbuf      # Writable output buffers: poison / zero / symbolic (checked)
make test-ovf         # llvm.{u,s}{add,sub,mul}.with.overflow + extractvalue (SMT + checked)
make test-fuel-refusal      # Checked-mode fuel exhaustion vs outside-fragment refusal diagnostics
make test-pointer-readnone  # Multi-pointer input contract refusal & parameter `readnone` attribute (SMT + checked)
make test-param-returned    # Parameter `returned` attribute validation & direct-return acceptance (SMT + checked)
make test-param-nofree      # Parameter `nofree` attribute & trailing `!guid !N` function metadata (SMT + checked)
make test-pternlog          # AVX-512 pternlog.{d,q}.{128,256,512} lowering & 256-imm8 verification (SMT + checked)
make test-shufflevector     # Non-uniform constant-mask shufflevector lowering & NEON hex encode (SMT + checked)
make test-addp              # ARM64 NEON @llvm.aarch64.neon.addp.* (vpaddq_u8 / simdjson to_bitmask, SMT + checked)
make test-dot               # ARMv8.2-A NEON @llvm.aarch64.neon.{sdot,udot}.* (vdotq_s32 / llama.cpp Q8_0, SMT + checked)
make test-const-lut         # Constant byte LUTs including packed struct zero-tailed tables (SMT + checked)
make test-internal-call     # Calling conventions (ccc/fastcc/coldcc) & internal/private helper inlining (SMT + checked)
make test-topo-schedule     # DAG topological scheduling & cyclic/fallback regression suite (checked)
make test-span-synth  # Automatic 1-cut and 16-byte NEON SIMD 2-cut Span certificate synthesis
make test-tcb         # TCB soundness hygiene + F* NBE fstar/tokens round-trip audit
make test-oracle      # Independent llvm-as + native clang cross-check across test/cases.tsv
make test-fuzz-smoke  # targeted-fuzzing (`tf-cc`, fallback libFuzzer) + ASan/UBSan smoke test (FUZZ_SECONDS=10)
```

## License

MIT License — see [LICENSE](LICENSE).
