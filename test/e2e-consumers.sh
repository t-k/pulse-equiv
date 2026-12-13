#!/usr/bin/env bash
# Check real SIMD kernels from sibling repositories: NEON, SSE2 and the scalar reference are
# compiled from the shipped header and compared pairwise. Then mutate the header and require
# each mutation to be caught, so a pass cannot come from a vacuous comparison.
set -euo pipefail
cd "$(dirname "$0")/.."

export PEQUIV=${PEQUIV:-build/pequiv}
work=build/e2e
mkdir -p "$work"
arm=arm64-apple-macos14
x86=x86_64-apple-macos14
pass=0
fail=0
skipped=0

# expect NAME VERDICT FILE_A FILE_B
expect() { # name verdict A B [function [bytes]]
  if [ "${E2E_EMIT_ONLY:-0}" = 1 ]; then
    return 0
  fi
  local output verdict
  set +e
  output=$(scripts/pequiv-check --a "$3" "${5:-pequiv_entry}" --b "$4" "${5:-pequiv_entry}" --bytes "${6:-16}" 2>&1)
  set -e
  verdict=$(printf '%s\n' "$output" | sed -n 's/^verdict: \([A-Za-z]*\).*/\1/p' | tail -n 1)
  if [ "$verdict" = "$2" ]; then
    pass=$((pass + 1))
  else
    echo "FAIL $1: expected $2, got ${verdict:-none}"
    printf '%s\n' "$output" | sed 's/^/    /'
    fail=$((fail + 1))
  fi
}

# build HEADER FN SCALAR_MACRO PREFIX -> PREFIX.{neon,sse2,scalar}.ll
build() {
  scripts/emit-ir.sh --header "$1" --fn "$2" --target "$arm" -o "$4.neon.ll"
  scripts/emit-ir.sh --header "$1" --fn "$2" --target "$x86" -o "$4.sse2.ll"
  scripts/emit-ir.sh --header "$1" --fn "$2" --target "$arm" --define "$3" -o "$4.scalar.ll"
  scripts/emit-ir.sh --header "$1" --fn "$2" --target "$x86" --define "$3" -o "$4.scalar-x86.ll"
  # The SIMD builds must really contain vector code and the scalar builds must not.
  grep -q '<16 x i8>' "$4.neon.ll"
  grep -q '<16 x i8>' "$4.sse2.ll"
  if grep -q ' x i8>' "$4.scalar.ll" "$4.scalar-x86.ll"; then
    echo "FAIL $2: scalar build contains vector code"
    fail=$((fail + 1))
  fi
}

kernel() { # HEADER FN SCALAR_MACRO
  local prefix="$work/$2"
  build "$1" "$2" "$3" "$prefix"
  expect "$2 neon=scalar" OracleEqual "$prefix.neon.ll" "$prefix.scalar.ll"
  expect "$2 sse2=scalar" OracleEqual "$prefix.sse2.ll" "$prefix.scalar-x86.ll"
  expect "$2 neon=sse2" OracleEqual "$prefix.neon.ll" "$prefix.sse2.ll"
}

# mutant NAME HEADER FN SCALAR_MACRO PERL_SUBSTITUTION SIDE VERDICT
# Applies the substitution to the first match in a copy of the header, rebuilds SIDE
# (neon, sse2 or scalar) from it, and compares against the unmodified other side.
mutant() {
  local dir="$work/mutant-$1" original="$work/$3"
  mkdir -p "$dir"
  perl -0pe "$5" "$2" > "$dir/$(basename "$2")"
  if cmp -s "$2" "$dir/$(basename "$2")"; then
    echo "FAIL mutant $1: substitution did not change the header"
    fail=$((fail + 1))
    return 0
  fi
  if [ "$6" = sse2 ]; then
    scripts/emit-ir.sh --header "$dir/$(basename "$2")" --fn "$3" --target "$x86" -o "$dir/sse2.ll"
    expect "mutant $1" "$7" "$dir/sse2.ll" "$original.scalar-x86.ll"
  elif [ "$6" = neon ]; then
    scripts/emit-ir.sh --header "$dir/$(basename "$2")" --fn "$3" --target "$arm" -o "$dir/neon.ll"
    expect "mutant $1" "$7" "$dir/neon.ll" "$original.scalar.ll"
  else
    scripts/emit-ir.sh --header "$dir/$(basename "$2")" --fn "$3" --target "$arm" --define "$4" -o "$dir/scalar.ll"
    expect "mutant $1" "$7" "$original.neon.ll" "$dir/scalar.ll"
  fi
}

ptok=${PULSETOK_DIR:-../pulsetok}/native/runtime/ptok_simd.h
if [ -f "$ptok" ]; then
  for fn in ptok_simd_first_non_ascii16 ptok_simd_ascii_lower_run16 ptok_simd_ascii_alpha_run16 ptok_simd_ascii_space_run16; do
    kernel "$ptok" "$fn" PTOK_SCALAR_SCANS
  done
  f=ptok_simd_first_non_ascii16
  mutant zero-result "$ptok" $f PTOK_SCALAR_SCANS 's/mask == 0ULL \? 16U :/mask == 0ULL ? 15U :/' neon NotEqual
  mutant lane-shift "$ptok" $f PTOK_SCALAR_SCANS 's/\(ptok_simd_ctz64\(mask\) >> 2\)/(ptok_simd_ctz64(mask) >> 1)/' neon NotEqual
  # On x86 clang marks ctz(0) as poison, so dropping the guard is visible in the IR. On AArch64
  # clang emits a ctz that is defined at zero and the same edit yields equal IR: undefined
  # behaviour that the C front end already resolved is outside what an IR-level check can see.
  mutant zero-guard-x86 "$ptok" $f PTOK_SCALAR_SCANS 's/return mask == 0 \? 16U : ptok_simd_ctz32/return ptok_simd_ctz32/' sse2 UndefinedA
  mutant zero-guard-arm "$ptok" $f PTOK_SCALAR_SCANS 's/return mask == 0ULL \? 16U : /return /' neon OracleEqual
  mutant scalar-threshold "$ptok" $f PTOK_SCALAR_SCANS 's/p\[i\] >= 0x80U/p[i] > 0x80U/' scalar NotEqual
else
  echo "SKIP pulsetok: $ptok not found"
  skipped=$((skipped + 1))
fi

femu=${FIREEMU_DIR:-../fireemu-fstar}/native/runtime/femu_simd_scan.h
if [ -f "$femu" ]; then
  for fn in femu_simd_first_non_ascii16 femu_simd_first_zero16 femu_simd_first_zero_or_slash16 femu_simd_first_json_special16; do
    kernel "$femu" "$fn" FEMU_SCALAR_SCANS
  done
else
  echo "SKIP fireemu-fstar: $femu not found"
  skipped=$((skipped + 1))
fi

# pulsec ships NEON and SSE2 only (no scalar fallback under a macro), so the pair is NEON=SSE2.
pulsec=${PULSEC_DIR:-../pulsec}/native/runtime/tmt_simd_scan.h
if [ -f "$pulsec" ]; then
  for fn in tmt_ascii_line_run tmt_ascii_line_count tmt_ident_run tmt_template_run tmt_hspace_run tmt_jsx_text_run; do
    prefix="$work/$fn"
    scripts/emit-ir.sh --header "$pulsec" --fn "$fn" --include-dir "$(dirname "$pulsec")" --target "$arm" -o "$prefix.neon.ll"
    scripts/emit-ir.sh --header "$pulsec" --fn "$fn" --include-dir "$(dirname "$pulsec")" --target "$x86" -o "$prefix.sse2.ll"
    grep -q '<16 x i8>' "$prefix.neon.ll"
    grep -q '<16 x i8>' "$prefix.sse2.ll"
    expect "$fn neon=sse2" OracleEqual "$prefix.neon.ll" "$prefix.sse2.ll"
  done
  # tmt_ident_run against test/specs/pulsec-ident.c ([A-Za-z0-9_$]; verify_simd_equiv.smt2 part 1),
  # compared on the checked path. Mutant: the NEON letter range one too long lets '{' and '[' in.
  for t in "$arm" "$x86"; do
    scripts/emit-fn-ir.sh --source test/specs/pulsec-ident.c --target "$t" -o "$work/pulsec_ident_spec.${t%%-*}.ll"
  done
  mkdir -p "$work/mutant-ident-alpha"
  perl -0pe 's/(static inline unsigned tmt_ident_run\(const uint8_t \*source\) \{\n  const uint8x16_t t = vld1q_u8\(source\);\n  const uint8x16_t lower = vorrq_u8\(t, vdupq_n_u8\(32\)\);\n  const uint8x16_t is_alpha = vcltq_u8\(vsubq_u8\(lower, vdupq_n_u8\(.a.\)\), vdupq_n_u8\()26/${1}27/' \
    "$pulsec" > "$work/mutant-ident-alpha/tmt_simd_scan.h"
  if cmp -s "$pulsec" "$work/mutant-ident-alpha/tmt_simd_scan.h"; then
    echo "FAIL pulsec mutant ident-alpha: the substitution did not change the source"; fail=$((fail + 1))
  fi
  scripts/emit-ir.sh --header "$work/mutant-ident-alpha/tmt_simd_scan.h" --fn tmt_ident_run --include-dir "$(dirname "$pulsec")" \
    --target "$arm" -o "$work/mutant-ident-alpha/neon.ll"
  # The analyzer body scanner (static in native/compiler/analyzer.c; verify_analyzer_simd.smt2 parts
  # 1-4) in its four configurations through test/specs/pulsec-analyzer-body.c: NEON (nibble tables
  # through TBL) against SSE2 here, and both against the scalar build on the checked path
  # (test/e2e-checked.sh). Mutant: the NEON table for JSX loses '{' (TSX has its own table).
  analyzer=$(dirname "$pulsec")/../compiler/analyzer.c
  an_inc=(--include-dir "$(dirname "$analyzer")" --include-dir "$(dirname "$pulsec")")
  scripts/emit-fn-ir.sh --source test/specs/pulsec-analyzer-body.c --target "$arm" "${an_inc[@]}" -o "$work/an_body.neon.ll"
  scripts/emit-fn-ir.sh --source test/specs/pulsec-analyzer-body.c --target "$x86" "${an_inc[@]}" -o "$work/an_body.sse2.ll"
  scripts/emit-fn-ir.sh --source test/specs/pulsec-analyzer-body.c --target "$arm" --define TMT_SCALAR_SCANS "${an_inc[@]}" \
    -o "$work/an_body.scalar.ll"
  grep -q 'llvm.aarch64.neon.tbl1.v16i8' "$work/an_body.neon.ll"
  mkdir -p "$work/mutant-an-brace"
  perl -0pe 's#  /\* 11: \x27\[\x27, \x27\{\x27 \*/ \(1U << 5\) \| \(1U << 7\),#  /* 11: \x27[\x27, \x27{\x27 */ (1U << 5),#' \
    "$analyzer" > "$work/mutant-an-brace/analyzer.c"
  if cmp -s "$analyzer" "$work/mutant-an-brace/analyzer.c"; then
    echo "FAIL pulsec mutant an-brace: the substitution did not change the source"; fail=$((fail + 1))
  fi
  scripts/emit-fn-ir.sh --source test/specs/pulsec-analyzer-body.c --target "$arm" --include-dir "$work/mutant-an-brace" \
    "${an_inc[@]}" -o "$work/mutant-an-brace/neon.ll"
  for f in body_cjs_jsx body_esm_jsx body_cjs_tsx body_esm_tsx; do
    expect "analyzer $f neon=sse2" OracleEqual "$work/an_body.neon.ll" "$work/an_body.sse2.ll" "$f" 17
  done
  expect "analyzer mutant an-brace (jsx) != sse2" NotEqual "$work/mutant-an-brace/neon.ll" "$work/an_body.sse2.ll" body_cjs_jsx 17
  expect "analyzer mutant an-brace (tsx) = sse2" OracleEqual "$work/mutant-an-brace/neon.ll" "$work/an_body.sse2.ll" body_cjs_tsx 17
else
  echo "SKIP pulsec: $pulsec not found"
  skipped=$((skipped + 1))
fi

# Scalar functions against C specifications (test/specs), for the checked path only: the
# unchecked path takes one pointer parameter, these take integers. test/e2e-checked.sh runs them.
txagg=${FIREEMU_DIR:-../fireemu-fstar}/native/services/generated/FemuTxAggSpec.c
if [ -f "$txagg" ]; then
  mkdir -p "$work/scalar/mutant-sat-limit"
  krml_inc="${FSTAR_HOME:-$HOME/.local/share/toolchains/fstar/current}/krml/include"
  runtime="$(dirname "$txagg")/../../runtime"
  # The saturating branch returns one below the maximum.
  perl -0pe 's/\? 9223372036854775807LL : a \+ b/? 9223372036854775806LL : a + b/' "$txagg" > "$work/scalar/mutant-sat-limit/FemuTxAggSpec.c"
  if cmp -s "$txagg" "$work/scalar/mutant-sat-limit/FemuTxAggSpec.c"; then
    echo "FAIL mutant sat-limit: substitution did not change the source"
    fail=$((fail + 1))
  fi
  # checked_add reports an overflow one step early (a sum of exactly INT64_MAX).
  mkdir -p "$work/scalar/mutant-fits-boundary"
  perl -0pe 's/if \(a > 9223372036854775807LL - b\)/if (a >= 9223372036854775807LL - b)/' "$txagg" > "$work/scalar/mutant-fits-boundary/FemuTxAggSpec.c"
  if cmp -s "$txagg" "$work/scalar/mutant-fits-boundary/FemuTxAggSpec.c"; then
    echo "FAIL mutant fits-boundary: substitution did not change the source"
    fail=$((fail + 1))
  fi
  gen="$(dirname "$txagg")"
  for t in "$arm" "$x86"; do
    tag=${t%%-*}
    scripts/emit-fn-ir.sh --source "$txagg" --target "$t" --include-dir "$runtime" --include-dir "$krml_inc" -o "$work/scalar/tx_agg.$tag.ll"
    # The wrappers include the extracted source, so the out-parameter disappears at -O2.
    scripts/emit-fn-ir.sh --source test/specs/fireemu-tx-agg-impl.c --target "$t" --include-dir "$gen" \
      --include-dir "$runtime" --include-dir "$krml_inc" -o "$work/scalar/tx_agg_impl.$tag.ll"
    scripts/emit-fn-ir.sh --source test/specs/fireemu-tx-agg.c --target "$t" -o "$work/scalar/tx_agg_spec.$tag.ll"
  done
  scripts/emit-fn-ir.sh --source "$work/scalar/mutant-sat-limit/FemuTxAggSpec.c" --target "$arm" \
    --include-dir "$gen" --include-dir "$runtime" --include-dir "$krml_inc" -o "$work/scalar/mutant-sat-limit/tx_agg.arm64.ll"
  scripts/emit-fn-ir.sh --source test/specs/fireemu-tx-agg-impl.c --target "$arm" --include-dir "$work/scalar/mutant-fits-boundary" \
    --include-dir "$gen" --include-dir "$runtime" --include-dir "$krml_inc" -o "$work/scalar/mutant-fits-boundary/tx_agg_impl.arm64.ll"
else
  echo "SKIP fireemu-fstar scalar specs: $txagg not found"
  skipped=$((skipped + 1))
fi

# fireemu-fstar's 128-bit clock helpers (femu_i128_cmp_limbs, femu_i128_checked_add/sub) against
# test/specs/fireemu-clock.c, which computes in native 128-bit arithmetic. Two mutants: the
# compare reads lo with <= and the add drops the carry when the low halves sum to exactly 2^64.
fe_native=${FIREEMU_DIR:-../fireemu-fstar}/native
if [ -f "$fe_native/io/femu_clock.c" ]; then
  krml_inc="${FSTAR_HOME:-$HOME/.local/share/toolchains/fstar/current}/krml/include"
  clock_inc=(--include-dir "$fe_native/io" --include-dir "$fe_native/runtime" --include-dir "$fe_native/base" --include-dir "$krml_inc")
  mkdir -p "$work/scalar/mutant-cmp-lo" "$work/scalar/mutant-add-carry"
  cp "$fe_native/io/femu_clock.c" "$work/scalar/mutant-cmp-lo/"
  perl -0pe 's/if \(lo_a < lo_b\) \{/if (lo_a <= lo_b) {/' "$fe_native/io/femu_clock.h" > "$work/scalar/mutant-cmp-lo/femu_clock.h"
  cp "$fe_native/io/femu_clock.h" "$work/scalar/mutant-add-carry/"
  perl -0pe 's/uint64_t carry = sum_lo < a\.lo \? 1ULL : 0ULL;/uint64_t carry = sum_lo < a.lo \&\& sum_lo != 0ULL ? 1ULL : 0ULL;/' \
    "$fe_native/io/femu_clock.c" > "$work/scalar/mutant-add-carry/femu_clock.c"
  if cmp -s "$fe_native/io/femu_clock.h" "$work/scalar/mutant-cmp-lo/femu_clock.h" ||
     cmp -s "$fe_native/io/femu_clock.c" "$work/scalar/mutant-add-carry/femu_clock.c"; then
    echo "FAIL clock mutants: a substitution did not change the source"
    fail=$((fail + 1))
  fi
  for t in "$arm" "$x86"; do
    tag=${t%%-*}
    scripts/emit-fn-ir.sh --source test/specs/fireemu-clock-impl.c --target "$t" "${clock_inc[@]}" -o "$work/scalar/clock_impl.$tag.ll"
    scripts/emit-fn-ir.sh --source test/specs/fireemu-clock.c --target "$t" -o "$work/scalar/clock_spec.$tag.ll"
  done
  for m in mutant-cmp-lo mutant-add-carry; do
    scripts/emit-fn-ir.sh --source test/specs/fireemu-clock-impl.c --target "$arm" --include-dir "$work/scalar/$m" "${clock_inc[@]}" \
      -o "$work/scalar/$m/clock_impl.arm64.ll"
  done
else
  echo "SKIP fireemu-fstar clock specs: $fe_native/io/femu_clock.c not found"
  skipped=$((skipped + 1))
fi

# fireemu-fstar's retry step and frame-prefix step (KaRaMeL output) and outbox admission
# (C-with-PAL) against test/specs/fireemu-functions.c. The mutants bring back the overflows the
# SMT file guarded against: doubling before comparing with the maximum, adding the sizes before
# comparing, a frame length that wraps; and a frame limit one byte too high.
fe_gen=$fe_native/functions/generated/FemuFunctionsSpec.c
if [ -f "$fe_gen" ] && [ -f "$fe_native/functions/femu_functions_pal.h" ]; then
  krml_inc="${FSTAR_HOME:-$HOME/.local/share/toolchains/fstar/current}/krml/include"
  fn_inc=(--include-dir "$fe_native/functions/generated" --include-dir "$fe_native/functions" --include-dir "$fe_native/runtime" --include-dir "$krml_inc")
  mkdir -p "$work/scalar/mutant-retry-double" "$work/scalar/mutant-admit-sum" "$work/scalar/mutant-frame-wrap" "$work/scalar/mutant-frame-limit"
  perl -0pe 's/cur_ms <= rem \? cur_ms \+ cur_ms : max_ms/cur_ms + cur_ms <= max_ms ? cur_ms + cur_ms : max_ms/' "$fe_gen" \
    > "$work/scalar/mutant-retry-double/FemuFunctionsSpec.c"
  # The frame length accumulates in 16 bits (it wraps), or takes one byte more than 16 MiB.
  perl -0pe 's/uint32_t next_len = cur_len \* 10U \+ d32;/uint32_t next_len = (uint16_t)(cur_len * 10U) + d32;/' "$fe_gen" \
    > "$work/scalar/mutant-frame-wrap/FemuFunctionsSpec.c"
  perl -0pe 's/if \(next_len > 16777216U\)/if (next_len > 16777217U)/' "$fe_gen" > "$work/scalar/mutant-frame-limit/FemuFunctionsSpec.c"
  perl -0pe 's/add_bytes > FEMU_FN_MAX_ACTIVE_BYTES - active_bytes/active_bytes + add_bytes > FEMU_FN_MAX_ACTIVE_BYTES/' \
    "$fe_native/functions/femu_functions_pal.h" > "$work/scalar/mutant-admit-sum/femu_functions_pal.h"
  if cmp -s "$fe_gen" "$work/scalar/mutant-retry-double/FemuFunctionsSpec.c" ||
     cmp -s "$fe_gen" "$work/scalar/mutant-frame-wrap/FemuFunctionsSpec.c" ||
     cmp -s "$fe_gen" "$work/scalar/mutant-frame-limit/FemuFunctionsSpec.c" ||
     cmp -s "$fe_native/functions/femu_functions_pal.h" "$work/scalar/mutant-admit-sum/femu_functions_pal.h"; then
    echo "FAIL functions mutants: a substitution did not change the source"
    fail=$((fail + 1))
  fi
  for t in "$arm" "$x86"; do
    tag=${t%%-*}
    scripts/emit-fn-ir.sh --source test/specs/fireemu-functions-impl.c --target "$t" "${fn_inc[@]}" -o "$work/scalar/functions_impl.$tag.ll"
    scripts/emit-fn-ir.sh --source test/specs/fireemu-functions.c --target "$t" -o "$work/scalar/functions_spec.$tag.ll"
  done
  for m in mutant-retry-double mutant-admit-sum mutant-frame-wrap mutant-frame-limit; do
    scripts/emit-fn-ir.sh --source test/specs/fireemu-functions-impl.c --target "$arm" --include-dir "$work/scalar/$m" "${fn_inc[@]}" \
      -o "$work/scalar/$m/functions_impl.arm64.ll"
  done
else
  echo "SKIP fireemu-fstar functions specs: $fe_gen not found"
  skipped=$((skipped + 1))
fi

# fireemu-fstar's HTTP/2 frame header writer (C-with-PAL) and reader (KaRaMeL output) against
# test/specs/fireemu-h2.c. Mutants: the reader keeps the reserved bit, the writer puts the
# middle length byte in the last place.
fe_wire=$fe_native/wire
if [ -f "$fe_wire/femu_wire.c" ] && [ -f "$fe_wire/generated/FemuWireSpec.c" ]; then
  krml_inc="${FSTAR_HOME:-$HOME/.local/share/toolchains/fstar/current}/krml/include"
  h2_inc=(--include-dir "$fe_wire/generated" --include-dir "$fe_wire" --include-dir "$fe_native/runtime" --include-dir "$fe_native/base" --include-dir "$krml_inc")
  mkdir -p "$work/scalar/mutant-h2-reserved" "$work/scalar/mutant-h2-len"
  perl -0pe 's/uint32_t m0 = \(uint32_t\)FemuWireSpec_mask_7bits\(b0_raw\);/uint32_t m0 = (uint32_t)b0_raw;/' \
    "$fe_wire/generated/FemuWireSpec.c" > "$work/scalar/mutant-h2-reserved/FemuWireSpec.c"
  perl -0pe 's/out\[2\] = \(uint8_t\)\(len24 % 256U\);/out[2] = (uint8_t)((len24 \/ 256U) % 256U);/' \
    "$fe_wire/femu_wire.c" > "$work/scalar/mutant-h2-len/femu_wire.c"
  if cmp -s "$fe_wire/generated/FemuWireSpec.c" "$work/scalar/mutant-h2-reserved/FemuWireSpec.c" ||
     cmp -s "$fe_wire/femu_wire.c" "$work/scalar/mutant-h2-len/femu_wire.c"; then
    echo "FAIL h2 mutants: a substitution did not change the source"
    fail=$((fail + 1))
  fi
  for t in "$arm" "$x86"; do
    tag=${t%%-*}
    scripts/emit-fn-ir.sh --source test/specs/fireemu-h2-impl.c --target "$t" "${h2_inc[@]}" -o "$work/scalar/h2_impl.$tag.ll"
    scripts/emit-fn-ir.sh --source test/specs/fireemu-h2.c --target "$t" -o "$work/scalar/h2_spec.$tag.ll"
  done
  for m in mutant-h2-reserved mutant-h2-len; do
    scripts/emit-fn-ir.sh --source test/specs/fireemu-h2-impl.c --target "$arm" --include-dir "$work/scalar/$m" "${h2_inc[@]}" \
      -o "$work/scalar/$m/h2_impl.arm64.ll"
  done
else
  echo "SKIP fireemu-fstar HTTP/2 specs: $fe_wire/femu_wire.c not found"
  skipped=$((skipped + 1))
fi

# fireemu-fstar's femu_align_up_u64: the shipped mask fast path against the `%` definition that
# C-with-PAL verifies. Mutant: the mask complemented from align instead of align - 1.
fe_arena=$fe_native/base/femu_arena.h
if [ -f "$fe_arena" ]; then
  mkdir -p "$work/scalar/mutant-align-mask"
  perl -0pe 's/return \(val \+ mask\) & ~mask;/return (val + mask) \& ~align;/' "$fe_arena" > "$work/scalar/mutant-align-mask/femu_arena.h"
  if cmp -s "$fe_arena" "$work/scalar/mutant-align-mask/femu_arena.h"; then
    echo "FAIL align mutant: the substitution did not change the source"; fail=$((fail + 1))
  fi
  for t in "$arm" "$x86"; do
    tag=${t%%-*}
    scripts/emit-fn-ir.sh --source test/specs/fireemu-align-up.c --target "$t" --include-dir "$fe_native/base" \
      --include-dir "$fe_native/runtime" -o "$work/scalar/align_impl.$tag.ll"
    scripts/emit-fn-ir.sh --source test/specs/fireemu-align-up.c --target "$t" --define FEMU_ALIGN_SPEC \
      --include-dir "$fe_native/base" --include-dir "$fe_native/runtime" -o "$work/scalar/align_spec.$tag.ll"
  done
  scripts/emit-fn-ir.sh --source test/specs/fireemu-align-up.c --target "$arm" --include-dir "$work/scalar/mutant-align-mask" \
    --include-dir "$fe_native/base" --include-dir "$fe_native/runtime" -o "$work/scalar/mutant-align-mask/align_impl.arm64.ll"
else
  echo "SKIP fireemu-fstar align-up: $fe_arena not found"
  skipped=$((skipped + 1))
fi

# fireemu-fstar's storage kernels (KaRaMeL output of FemuStorageAuthSpec.fst) against
# test/specs/fireemu-storage.c. Mutants: a failed metageneration match gives 304 instead of 412;
# the resumable step adds before comparing; the GCS range step drops the end == 2^64 - 1 check.
fe_sa=$fe_native/services/generated/FemuStorageAuthSpec.c
if [ -f "$fe_sa" ]; then
  krml_inc="${FSTAR_HOME:-$HOME/.local/share/toolchains/fstar/current}/krml/include"
  sa_inc=(--include-dir "$fe_native/services/generated" --include-dir "$fe_native/runtime" --include-dir "$krml_inc")
  sa_mut() { # name perl-substitution
    mkdir -p "$work/scalar/$1"
    perl -0pe "$2" "$fe_sa" > "$work/scalar/$1/FemuStorageAuthSpec.c"
    if cmp -s "$fe_sa" "$work/scalar/$1/FemuStorageAuthSpec.c"; then
      echo "FAIL storage mutant $1: the substitution did not change the source"; fail=$((fail + 1))
    fi
    scripts/emit-fn-ir.sh --source test/specs/fireemu-storage-impl.c --target "$arm" --include-dir "$work/scalar/$1" \
      "${sa_inc[@]}" -o "$work/scalar/$1/storage_impl.arm64.ll"
  }
  sa_mut mutant-precond-mm 's/else if \(has_mm && cur_meta != mm\)\n    return 1U;/else if (has_mm \&\& cur_meta != mm)\n    return 2U;/'
  sa_mut mutant-resumable-sum 's/received > max_obj_bytes \|\| chunk_len > max_obj_bytes - received/received + chunk_len > max_obj_bytes/'
  sa_mut mutant-range-end 's/end_off == 18446744073709551615ULL/0/'
  for t in "$arm" "$x86"; do
    tag=${t%%-*}
    scripts/emit-fn-ir.sh --source test/specs/fireemu-storage-impl.c --target "$t" "${sa_inc[@]}" -o "$work/scalar/storage_impl.$tag.ll"
    scripts/emit-fn-ir.sh --source test/specs/fireemu-storage.c --target "$t" -o "$work/scalar/storage_spec.$tag.ll"
  done
else
  echo "SKIP fireemu-fstar storage specs: $fe_sa not found"
  skipped=$((skipped + 1))
fi

# fireemu-fstar's B-tree key prefix against the zero-padded lexicographic order, and the order
# soundness the tree relies on. Mutant: the bytes packed little-endian.
fe_bt=$fe_native/store/femu_cow_btree.h
if [ -f "$fe_bt" ]; then
  krml_inc="${FSTAR_HOME:-$HOME/.local/share/toolchains/fstar/current}/krml/include"
  bt_inc=(--include-dir "$fe_native/store" --include-dir "$fe_native/base" --include-dir "$fe_native/runtime" --include-dir "$krml_inc")
  mkdir -p "$work/scalar/mutant-prefix-le"
  perl -0pe 's/uint32_t shift = \(7U - i\) \* 8U;/uint32_t shift = i * 8U;/' "$fe_bt" > "$work/scalar/mutant-prefix-le/femu_cow_btree.h"
  if cmp -s "$fe_bt" "$work/scalar/mutant-prefix-le/femu_cow_btree.h"; then
    echo "FAIL prefix mutant: the substitution did not change the source"; fail=$((fail + 1))
  fi
  for t in "$arm" "$x86"; do
    tag=${t%%-*}
    scripts/emit-fn-ir.sh --source test/specs/fireemu-btree-prefix-impl.c --target "$t" "${bt_inc[@]}" -o "$work/scalar/btree_impl.$tag.ll"
    scripts/emit-fn-ir.sh --source test/specs/fireemu-btree-prefix.c --target "$t" -o "$work/scalar/btree_spec.$tag.ll"
  done
  scripts/emit-fn-ir.sh --source test/specs/fireemu-btree-prefix-impl.c --target "$arm" --include-dir "$work/scalar/mutant-prefix-le" \
    "${bt_inc[@]}" -o "$work/scalar/mutant-prefix-le/btree_impl.arm64.ll"
else
  echo "SKIP fireemu-fstar B-tree prefix: $fe_bt not found"
  skipped=$((skipped + 1))
fi

# fireemu-fstar's cron helpers (static in femu_functions.c) against test/specs/fireemu-cron.c.
# Mutants: next_from forgets to clear the bits below v; the day match needs both fields; the Groc
# ordinal of a day divides by 8 instead of 7.
fe_fn=$fe_native/functions/femu_functions.c
if [ -f "$fe_fn" ]; then
  krml_inc="${FSTAR_HOME:-$HOME/.local/share/toolchains/fstar/current}/krml/include"
  cron_inc=(--include-dir "$fe_native/functions" --include-dir "$fe_native/functions/generated" --include-dir "$fe_native/base"
            --include-dir "$fe_native/runtime" --include-dir "$fe_native/io" --include-dir "$fe_native/json" --include-dir "$krml_inc")
  cron_mut() { # name perl-substitution
    mkdir -p "$work/scalar/$1"
    perl -0pe "$2" "$fe_fn" > "$work/scalar/$1/femu_functions.c"
    if cmp -s "$fe_fn" "$work/scalar/$1/femu_functions.c"; then
      echo "FAIL cron mutant $1: the substitution did not change the source"; fail=$((fail + 1))
    fi
    scripts/emit-fn-ir.sh --source test/specs/fireemu-cron-impl.c --target "$arm" --include-dir "$work/scalar/$1" \
      "${cron_inc[@]}" -o "$work/scalar/$1/cron_impl.arm64.ll"
  }
  cron_mut mutant-next-from 's/uint64_t above = \(mask >> v\) << v;/uint64_t above = mask >> v;/'
  cron_mut mutant-day-both 's/if \(sched->dom_restricted && sched->dow_restricted\) return dom \|\| dow;/if (sched->dom_restricted \&\& sched->dow_restricted) return dom \&\& dow;/'
  cron_mut mutant-groc-ordinal 's/uint32_t nth = \(c->day - 1U\) \/ 7U \+ 1U;/uint32_t nth = (c->day - 1U) \/ 8U + 1U;/'
  for t in "$arm" "$x86"; do
    tag=${t%%-*}
    scripts/emit-fn-ir.sh --source test/specs/fireemu-cron-impl.c --target "$t" "${cron_inc[@]}" -o "$work/scalar/cron_impl.$tag.ll"
    scripts/emit-fn-ir.sh --source test/specs/fireemu-cron.c --target "$t" -o "$work/scalar/cron_spec.$tag.ll"
  done
else
  echo "SKIP fireemu-fstar cron helpers: $fe_fn not found"
  skipped=$((skipped + 1))
fi

# fireemu-fstar's write-stream token helpers (femu_tx_pal.h, FemuTxAggSpec.c) against
# test/specs/fireemu-tx-token.c. Mutants: a byte packed from the wrong shift; the sequence window
# accepts ack 0; maximum takes the operand on a tie.
fe_txp=$fe_native/services/femu_tx_pal.h
fe_txa=$fe_native/services/generated/FemuTxAggSpec.c
if [ -f "$fe_txp" ] && [ -f "$fe_txa" ]; then
  krml_inc="${FSTAR_HOME:-$HOME/.local/share/toolchains/fstar/current}/krml/include"
  tx_inc=(--include-dir "$fe_native/services" --include-dir "$fe_native/services/generated" --include-dir "$fe_native/runtime" --include-dir "$krml_inc")
  tx_mut() { # name source perl-substitution
    mkdir -p "$work/scalar/$1"
    perl -0pe "$3" "$2" > "$work/scalar/$1/$(basename "$2")"
    if cmp -s "$2" "$work/scalar/$1/$(basename "$2")"; then
      echo "FAIL token mutant $1: the substitution did not change the source"; fail=$((fail + 1))
    fi
    scripts/emit-fn-ir.sh --source test/specs/fireemu-tx-token-impl.c --target "$arm" --include-dir "$work/scalar/$1" \
      "${tx_inc[@]}" -o "$work/scalar/$1/txtok_impl.arm64.ll"
  }
  tx_mut mutant-be64-shift "$fe_txp" 's/dst\[3\] = \(uint8_t\)\(val >> 32U\);/dst[3] = (uint8_t)(val >> 24U);/'
  tx_mut mutant-seq-ack0 "$fe_txa" 's/return ack_seq >= 1ULL && got_seq >= ack_seq/return got_seq >= ack_seq/'
  tx_mut mutant-max-tie "$fe_txa" 's/return is_max \? cmp_tag == 0U : cmp_tag == 2U;/return is_max ? cmp_tag <= 1U : cmp_tag == 2U;/'
  for t in "$arm" "$x86"; do
    tag=${t%%-*}
    scripts/emit-fn-ir.sh --source test/specs/fireemu-tx-token-impl.c --target "$t" "${tx_inc[@]}" -o "$work/scalar/txtok_impl.$tag.ll"
    scripts/emit-fn-ir.sh --source test/specs/fireemu-tx-token.c --target "$t" -o "$work/scalar/txtok_spec.$tag.ll"
  done
else
  echo "SKIP fireemu-fstar token helpers: $fe_txp or $fe_txa not found"
  skipped=$((skipped + 1))
fi

# fireemu-fstar's CEL four-valued operators (FemuCelSpec.c) against test/specs/fireemu-cel.c, and the
# laws of verify_re2_cel_equiv.smt2 part 3 on them. Mutants: a hard error on the right beats true on
# the left; && gives true for soft error && true; ! turns a hard error into a soft one.
fe_cel=$fe_native/cel/generated/FemuCelSpec.c
if [ -f "$fe_cel" ]; then
  krml_inc="${FSTAR_HOME:-$HOME/.local/share/toolchains/fstar/current}/krml/include"
  cel_inc=(--include-dir "$fe_native/cel/generated" --include-dir "$fe_native/runtime" --include-dir "$krml_inc")
  cel_mut() { # name perl-substitution
    mkdir -p "$work/scalar/$1"
    perl -0pe "$2" "$fe_cel" > "$work/scalar/$1/FemuCelSpec.c"
    if cmp -s "$fe_cel" "$work/scalar/$1/FemuCelSpec.c"; then
      echo "FAIL CEL mutant $1: the substitution did not change the source"; fail=$((fail + 1))
    fi
    scripts/emit-fn-ir.sh --source test/specs/fireemu-cel-impl.c --target "$arm" --include-dir "$work/scalar/$1" \
      "${cel_inc[@]}" -o "$work/scalar/$1/cel_impl.arm64.ll"
  }
  cel_mut mutant-cel-or-hard 's/x == 1U \? 1U : y == 3U \? 3U : y == 1U \? 1U/y == 3U ? 3U : x == 1U ? 1U : y == 1U ? 1U/'
  cel_mut mutant-cel-and-soft 's/x == 2U \|\| y == 2U \? 2U : 1U/x == 2U \&\& y == 2U ? 2U : 1U/'
  cel_mut mutant-cel-not-hard 's/x == 1U \? 0U : x;/x == 1U ? 0U : 2U;/'
  for t in "$arm" "$x86"; do
    tag=${t%%-*}
    scripts/emit-fn-ir.sh --source test/specs/fireemu-cel-impl.c --target "$t" "${cel_inc[@]}" -o "$work/scalar/cel_impl.$tag.ll"
    scripts/emit-fn-ir.sh --source test/specs/fireemu-cel.c --target "$t" -o "$work/scalar/cel_spec.$tag.ll"
  done
else
  echo "SKIP fireemu-fstar CEL operators: $fe_cel not found"
  skipped=$((skipped + 1))
fi

# fireemu-fstar's checked integer division, remainder and negation in CEL (femu_cel.h's
# femu_cel_i64_div_safe and femu_cel_i64_neg_safe, as femu_cel.c uses them) against
# test/specs/fireemu-cel-div.c, which says when Rust's checked_div/rem/neg fail through the
# magnitudes of the operands. Replaces verify_re2_cel_equiv.smt2 part 4. Mutants of the header:
# the division guard without its b == -1 conjunct, without the smallest-dividend check (the
# division is then undefined), and the negation guard off by one.
fe_celh=$fe_native/cel/femu_cel.h
if [ -f "$fe_celh" ]; then
  krml_inc="${FSTAR_HOME:-$HOME/.local/share/toolchains/fstar/current}/krml/include"
  celdiv_inc=(--include-dir "$fe_native/cel" --include-dir "$fe_native/base" --include-dir "$fe_native/io"
              --include-dir "$fe_native/codec" --include-dir "$fe_native/re2" --include-dir "$fe_native/runtime"
              --include-dir "$krml_inc")
  celdiv_mut() { # name perl-substitution
    mkdir -p "$work/scalar/$1"
    perl -0pe "$2" "$fe_celh" > "$work/scalar/$1/femu_cel.h"
    if cmp -s "$fe_celh" "$work/scalar/$1/femu_cel.h"; then
      echo "FAIL CEL division mutant $1: the substitution did not change the source"; fail=$((fail + 1))
    fi
    scripts/emit-fn-ir.sh --source test/specs/fireemu-cel-div-impl.c --target "$arm" --include-dir "$work/scalar/$1" \
      "${celdiv_inc[@]}" -o "$work/scalar/$1/celdiv_impl.arm64.ll"
  }
  celdiv_mut mutant-celdiv-any-minus1 's/if \(a == \(-9223372036854775807LL - 1LL\) && b == -1LL\) \{/if (a == (-9223372036854775807LL - 1LL)) {/'
  celdiv_mut mutant-celdiv-no-min 's/if \(a == \(-9223372036854775807LL - 1LL\) && b == -1LL\) \{\n    return false;\n  \}\n//'
  celdiv_mut mutant-celdiv-neg 's/return a != \(-9223372036854775807LL - 1LL\);/return a != -9223372036854775807LL;/'
  for t in "$arm" "$x86"; do
    tag=${t%%-*}
    scripts/emit-fn-ir.sh --source test/specs/fireemu-cel-div-impl.c --target "$t" "${celdiv_inc[@]}" -o "$work/scalar/celdiv_impl.$tag.ll"
    scripts/emit-fn-ir.sh --source test/specs/fireemu-cel-div.c --target "$t" -o "$work/scalar/celdiv_spec.$tag.ll"
  done
else
  echo "SKIP fireemu-fstar CEL division: $fe_celh not found"
  skipped=$((skipped + 1))
fi

# fireemu-fstar's ASCII character classes in femu_re2 (verify_re2_cel_equiv.smt2 parts 1 and 2):
# femu_re2_bitset256_test and cp_in_range_folded under (?i), through test/specs/fireemu-re2-class-impl.c,
# against test/specs/fireemu-re2-class.c. Compared on the checked path (test/e2e-checked.sh): the
# lookup indexes the words with a variable, and femu_re2_bitset256_set writes a local copy of them.
# Mutants: the bit within the word taken mod 32 (lookup and set), the ASCII upper case missing 'z',
# and set with xor instead of or, and with the bit shifted one place too far.
fe_re2=$fe_native/re2
if [ -f "$fe_re2/femu_re2.c" ]; then
  krml_inc="${FSTAR_HOME:-$HOME/.local/share/toolchains/fstar/current}/krml/include"
  re2_inc=(--include-dir "$fe_re2" --include-dir "$fe_re2/generated" --include-dir "$fe_native/base"
           --include-dir "$fe_native/runtime" --include-dir "$fe_native/io" --include-dir "$fe_native/codec"
           --include-dir "$krml_inc")
  re2_mut() { # name file perl-substitution
    mkdir -p "$work/scalar/$1"
    # femu_re2.c includes femu_re2.h from its own directory, so both go to the mutant's directory.
    cp "$fe_re2/femu_re2.c" "$fe_re2/femu_re2.h" "$work/scalar/$1/"
    perl -0pi -e "$3" "$work/scalar/$1/$2"
    if cmp -s "$fe_re2/$2" "$work/scalar/$1/$2"; then
      echo "FAIL re2 class mutant $1: the substitution did not change the source"; fail=$((fail + 1))
    fi
    scripts/emit-fn-ir.sh --source test/specs/fireemu-re2-class-impl.c --target "$arm" --include-dir "$work/scalar/$1" \
      "${re2_inc[@]}" -o "$work/scalar/$1/re2class_impl.arm64.ll"
  }
  re2_mut mutant-re2-bit32 femu_re2.h 's/uint32_t bit = \(uint32_t\)b % 64U;\n  return \(\(words\[idx\]/uint32_t bit = (uint32_t)b % 32U;\n  return ((words[idx]/'
  re2_mut mutant-re2-set-bit32 femu_re2.h 's/uint32_t bit = \(uint32_t\)b % 64U;\n  words\[idx\] = /uint32_t bit = (uint32_t)b % 32U;\n  words[idx] = /'
  re2_mut mutant-re2-set-xor femu_re2.h 's/words\[idx\] = words\[idx\] \| \(1ULL << bit\);/words[idx] = words[idx] ^ (1ULL << bit);/'
  re2_mut mutant-re2-set-shift femu_re2.h 's/words\[idx\] = words\[idx\] \| \(1ULL << bit\);/words[idx] = words[idx] | (1ULL << (bit + 1U));/'
  re2_mut mutant-re2-upper-z femu_re2.c "s/return \(cp >= 'a' && cp <= 'z'\) \? \(cp - 32U\) : cp;/return (cp >= 'a' \&\& cp < 'z') ? (cp - 32U) : cp;/"
  for t in "$arm" "$x86"; do
    tag=${t%%-*}
    scripts/emit-fn-ir.sh --source test/specs/fireemu-re2-class-impl.c --target "$t" "${re2_inc[@]}" -o "$work/scalar/re2class_impl.$tag.ll"
    scripts/emit-fn-ir.sh --source test/specs/fireemu-re2-class.c --target "$t" -o "$work/scalar/re2class_spec.$tag.ll"
  done
else
  echo "SKIP fireemu-fstar re2 classes: $fe_re2/femu_re2.c not found"
  skipped=$((skipped + 1))
fi

# fireemu-fstar's femu_crc32c_update: the shipped arm64 build (__crc32cd, __crc32cb) against the
# shipped byte loop (-DFEMU_SCALAR_SCANS), on 1, 8 and 9 bytes (test/specs/fireemu-crc.c). Mutants:
# the byte loop's polynomial off by one bit, and the 8-byte step through the IEEE instruction.
fe_crypto=$fe_native/crypto/femu_crypto.c
if [ -f "$fe_crypto" ]; then
  krml_inc="${FSTAR_HOME:-$HOME/.local/share/toolchains/fstar/current}/krml/include"
  crc_inc=(--include-dir "$fe_native/crypto" --include-dir "$fe_native/crypto/generated" --include-dir "$fe_native/json"
           --include-dir "$fe_native/base" --include-dir "$fe_native/runtime" --include-dir "$krml_inc")
  mkdir -p "$work/scalar/mutant-crc-poly" "$work/scalar/mutant-crc-ieee"
  perl -0pe 's/c = \(c >> 1U\) \^ 2197175160U;/c = (c >> 1U) ^ 2197175161U;/' "$fe_crypto" > "$work/scalar/mutant-crc-poly/femu_crypto.c"
  perl -0pe 's/state = __crc32cd\(state, w64\);/state = __crc32d(state, w64);/' "$fe_crypto" > "$work/scalar/mutant-crc-ieee/femu_crypto.c"
  for m in mutant-crc-poly mutant-crc-ieee; do
    if cmp -s "$fe_crypto" "$work/scalar/$m/femu_crypto.c"; then
      echo "FAIL crc mutant $m: the substitution did not change the source"; fail=$((fail + 1))
    fi
  done
  scripts/emit-fn-ir.sh --source test/specs/fireemu-crc.c --target "$arm" "${crc_inc[@]}" -o "$work/scalar/crc_hw.arm64.ll"
  scripts/emit-fn-ir.sh --source test/specs/fireemu-crc.c --target "$arm" --define FEMU_SCALAR_SCANS "${crc_inc[@]}" \
    -o "$work/scalar/crc_sw.arm64.ll"
  scripts/emit-fn-ir.sh --source test/specs/fireemu-crc.c --target "$arm" --define FEMU_SCALAR_SCANS \
    --include-dir "$work/scalar/mutant-crc-poly" "${crc_inc[@]}" -o "$work/scalar/mutant-crc-poly/crc_sw.arm64.ll"
  scripts/emit-fn-ir.sh --source test/specs/fireemu-crc.c --target "$arm" --include-dir "$work/scalar/mutant-crc-ieee" \
    "${crc_inc[@]}" -o "$work/scalar/mutant-crc-ieee/crc_hw.arm64.ll"
else
  echo "SKIP fireemu-fstar CRC32C: $fe_crypto not found"
  skipped=$((skipped + 1))
fi

# pulsetok: the UTF-8 step against the Pulse-extracted RFC 3629 decoder, the packed BPE heap key
# against the lexicographic order, and the 8-byte letter scan (AArch64 only) against a byte loop.
# Mutants: the fast path admits 0xED (surrogates), the continuation check on the third byte is
# dropped, the rank is shifted by 31, and the upper bound of the letter range is off by one.
pt_native=${PULSETOK_DIR:-../pulsetok}/native
if [ -f "$pt_native/src/ptok_utf8_ucat.c" ] && [ -f "$pt_native/src/ptok_bpe.c" ] && [ -f "$pt_native/src/ptok_pretok.c" ]; then
  krml_inc="${FSTAR_HOME:-$HOME/.local/share/toolchains/fstar/current}/krml/include"
  pt_inc=(--include-dir "$pt_native/src" --include-dir "$pt_native/generated" --include-dir "$pt_native/runtime" \
          --include-dir "$pt_native/include" --include-dir "$krml_inc")
  pt_mut() { # name file perl-substitution
    mkdir -p "$work/scalar/$1"
    perl -0pe "$3" "$pt_native/src/$2" > "$work/scalar/$1/$2"
    if cmp -s "$pt_native/src/$2" "$work/scalar/$1/$2"; then
      echo "FAIL pulsetok mutant $1: the substitution did not change the source"; fail=$((fail + 1))
    fi
  }
  pt_mut mutant-utf8-ed ptok_utf8_ucat.c 's/\(b0 >= 0xE1U && b0 <= 0xECU\)/(b0 >= 0xE1U \&\& b0 <= 0xEDU)/'
  pt_mut mutant-utf8-cont ptok_utf8_ucat.c 's/ && \(\(b2 & 0xC0U\) == 0x80U\)\)/)/'
  pt_mut mutant-heap-shift ptok_bpe.c 's/return \(\(uint64_t\)rank << 32U\) \| \(uint64_t\)left;/return ((uint64_t)rank << 31U) | (uint64_t)left;/'
  pt_mut mutant-letters-z ptok_pretok.c 's/0x0505050505050505ULL/0x0606060606060606ULL/'
  pt_mut mutant-crc-mask ptok_vocab.c 's/uint32_t mask = lsb != 0U \? 0x82F63B78U : 0U;/uint32_t mask = lsb != 0U ? 0x82F63B79U : 0U;/'
  for t in "$arm" "$x86"; do
    tag=${t%%-*}
    for k in utf8 heap-key; do
      scripts/emit-fn-ir.sh --source "test/specs/pulsetok-$k-impl.c" --target "$t" "${pt_inc[@]}" -o "$work/scalar/pt_${k}_impl.$tag.ll"
      scripts/emit-fn-ir.sh --source "test/specs/pulsetok-$k.c" --target "$t" "${pt_inc[@]}" -o "$work/scalar/pt_${k}_spec.$tag.ll"
    done
  done
  scripts/emit-fn-ir.sh --source test/specs/pulsetok-letters-impl.c --target "$arm" "${pt_inc[@]}" -o "$work/scalar/pt_letters_impl.arm64.ll"
  scripts/emit-fn-ir.sh --source test/specs/pulsetok-letters.c --target "$arm" -o "$work/scalar/pt_letters_spec.arm64.ll"
  for m in mutant-utf8-ed:utf8 mutant-utf8-cont:utf8 mutant-heap-shift:heap-key mutant-letters-z:letters; do
    scripts/emit-fn-ir.sh --source "test/specs/pulsetok-${m#*:}-impl.c" --target "$arm" --include-dir "$work/scalar/${m%%:*}" \
      "${pt_inc[@]}" -o "$work/scalar/${m%%:*}/pt_${m#*:}_impl.arm64.ll"
  done
  # The image checksum: the shipped arm64 build against the shipped byte loop (-DPTOK_SCALAR_SCANS).
  scripts/emit-fn-ir.sh --source test/specs/pulsetok-crc.c --target "$arm" "${pt_inc[@]}" -o "$work/scalar/pt_crc_hw.arm64.ll"
  scripts/emit-fn-ir.sh --source test/specs/pulsetok-crc.c --target "$arm" --define PTOK_SCALAR_SCANS "${pt_inc[@]}" \
    -o "$work/scalar/pt_crc_sw.arm64.ll"
  scripts/emit-fn-ir.sh --source test/specs/pulsetok-crc.c --target "$arm" --define PTOK_SCALAR_SCANS \
    --include-dir "$work/scalar/mutant-crc-mask" "${pt_inc[@]}" -o "$work/scalar/mutant-crc-mask/pt_crc_sw.arm64.ll"
else
  echo "SKIP pulsetok scalar specs: sources under $pt_native/src not found"
  skipped=$((skipped + 1))
fi

echo "consumer checks passed: $pass, failed: $fail, repositories skipped: $skipped"
[ "$fail" -eq 0 ]
