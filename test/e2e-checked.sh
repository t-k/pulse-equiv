#!/bin/bash
# The verified path on the consumer kernels: every pair must come out as
# "Equal (checked)", every mutant as its expected verdict, and a lying solver
# must be rejected. Needs build/e2e from test/e2e-consumers.sh and the F*
# checked files from `make verify-fstar`.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
E="$ROOT/build/e2e"
JOBS="${TEST_JOBS:-8}"
out="$(mktemp -d "${TMPDIR:-/tmp}/pequiv-e2e-checked.XXXXXX")"
trap 'rm -rf "$out"' EXIT
list="$out/list.tsv"
: > "$list"
# add NAME WANT FILE_A FILE_B [SOLVER] [FN_A FN_B BYTES]
add() {
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$1" "$2" "$3" "$4" "${5:--}" "${6:-pequiv_entry}" "${7:-pequiv_entry}" "${8:-16}" >> "$list"
}
# The compiled checker reads the number lists strictly: a character other than a digit, space or
# newline, a list that does not decode (a width of 0, a number left over) and a wrong argument
# count are all refused before anything is checked.
lists_fail=0
lists() { # NAME WANT A-TEXT (A is the file $out/la.tokens as written when A-TEXT is @)
  [ "$3" = @ ] || printf '%s' "$3" > "$out/la.tokens"
  cp "$out/la.tokens" "$out/lb.tokens"
  local got
  got="$("$ROOT/build/pair-checker" "$out" cadical 0 10 "$out/la.tokens" "$out/lb.tokens" 2>&1 | grep '^verdict:' || true)"
  case "$got" in
    "verdict: $2"*) echo "ok   number list: $1" ;;
    *) echo "FAIL number list: $1: wanted '$2', got '$got'"; lists_fail=$((lists_fail + 1)) ;;
  esac
}
"$ROOT/build/pequiv" tokens --fn "$ROOT/test/fixtures/witness-model.ll" step_spec > "$out/good.tokens" || exit 1
good="$(cat "$out/good.tokens")"
lists "a letter" "Refused (" "$good x"
lists "a minus sign" "Refused (" "-$good"
{ printf '%s' "$good"; printf ' 0\000'; } > "$out/la.tokens"
lists "a NUL byte" "Refused (" @
{ printf '%s' "$good"; printf '\r\n'; } > "$out/la.tokens"
lists "a carriage return" "Refused (" @
lists "a width of 0" "Refused (a number list does not decode)" "1 0 0 0 0"
lists "a number left over" "Refused (a number list does not decode)" "$good 0"
lists "an empty list" "Refused (a number list does not decode)" ""
lists "the same list on both sides" "Equal (checked)" "$good"
if "$ROOT/build/pair-checker" "$out" cadical 0 10 "$out/la.tokens" > /dev/null 2>&1; then
  echo "FAIL number list: a missing argument is accepted"; lists_fail=$((lists_fail + 1))
fi
[ "$lists_fail" = 0 ] || exit 1

# A run stopped at the time limit is Unknown, and the solver it started stops with it (it once
# kept running with no parent and held the caller's pipe open).
mkdir "$out/limit"
got="$(TMPDIR="$out/limit" PEQUIV_TIME_LIMIT=2 "$ROOT/tools/check-pair.sh" "$ROOT/test/fixtures/mul.ll" mul_ab64 \
        "$ROOT/test/fixtures/mul.ll" mul_ba64 0 4000 2>&1 | grep '^verdict:' || true)"
if [ "$got" != "verdict: Unknown (no answer within 2s)" ]; then
  echo "FAIL time limit: got '$got'"; exit 1
fi
left="$(pgrep -f "$out/limit/pequiv-pair" || true)"
if [ -n "$left" ]; then
  echo "FAIL time limit: a solver outlived the checker"
  for pid in $left; do ps -o pid=,args= -p "$pid"; kill "$pid" 2> /dev/null || true; done
  exit 1
fi

for f in ptok_simd_ascii_alpha_run16 ptok_simd_ascii_lower_run16 ptok_simd_ascii_space_run16 ptok_simd_first_non_ascii16 \
         femu_simd_first_json_special16 femu_simd_first_non_ascii16 femu_simd_first_zero_or_slash16 femu_simd_first_zero16; do
  [ -f "$E/$f.neon.ll" ] || { echo "FAIL: $E/$f.neon.ll is missing; run test/e2e-consumers.sh first"; exit 1; }
  add "$f neon=scalar" "Equal (checked)" "$E/$f.neon.ll" "$E/$f.scalar.ll"
  add "$f sse2=scalar" "Equal (checked)" "$E/$f.sse2.ll" "$E/$f.scalar-x86.ll"
  add "$f neon=sse2" "Equal (checked)" "$E/$f.neon.ll" "$E/$f.sse2.ll"
done
# Pointer comparisons: within the buffer the offsets are compared (the miter folds to a
# constant, so the formula is the empty clause and the driver writes the one-step proof);
# past the end the comparison is outside the subset; an inbounds GEP past a 2-byte buffer
# is poison.
P="$ROOT/test/fixtures/ptrcmp.ll"
add "ptr icmp within the buffer" "Equal (checked)" "$P" "$P" - near one 16
add "ptr icmp past the end" "Refused (outside the checked fragment on the solver's input)" "$P" "$P" - far one 16
add "ptr icmp, poison GEP" "NotEqual (replayed)" "$P" "$P" - near one 2
g=ptok_simd_first_non_ascii16
add "mutant zero-result" "NotEqual (replayed)" "$E/mutant-zero-result/neon.ll" "$E/$g.scalar.ll"
add "mutant lane-shift" "NotEqual (replayed)" "$E/mutant-lane-shift/neon.ll" "$E/$g.scalar.ll"
add "mutant zero-guard-x86" "NotEqual (replayed)" "$E/mutant-zero-guard-x86/sse2.ll" "$E/$g.scalar-x86.ll"
add "mutant zero-guard-arm" "Equal (checked)" "$E/mutant-zero-guard-arm/neon.ll" "$E/$g.scalar.ll"
add "mutant scalar-threshold" "NotEqual (replayed)" "$E/$g.neon.ll" "$E/mutant-scalar-threshold/scalar.ll"
add "lying solver, equal pair" "Unknown (the proof was rejected)" "$E/$g.sse2.ll" "$E/$g.scalar-x86.ll" "$ROOT/test/fake-solver-unsat.sh"
add "lying solver, unequal pair" "Unknown (the proof was rejected)" "$E/mutant-zero-result/neon.ll" "$E/$g.scalar.ll" "$ROOT/test/fake-solver-unsat.sh"

# pulsec: NEON against SSE2 (two of them reduce with llvm.vector.reduce.umax on NEON).
for f in tmt_ascii_line_run tmt_ascii_line_count tmt_ident_run tmt_template_run tmt_hspace_run tmt_jsx_text_run; do
  [ -f "$E/$f.neon.ll" ] || { echo "FAIL: $E/$f.neon.ll is missing; run test/e2e-consumers.sh first"; exit 1; }
  add "$f neon=sse2" "Equal (checked)" "$E/$f.neon.ll" "$E/$f.sse2.ll"
done
# pulsec's identifier scanner against [A-Za-z0-9_$] (verify_simd_equiv.smt2 part 1).
[ -f "$E/pulsec_ident_spec.arm64.ll" ] || { echo "FAIL: $E/pulsec_ident_spec.arm64.ll is missing; run test/e2e-consumers.sh first"; exit 1; }
add "tmt_ident_run neon = spec" "Equal (checked)" "$E/tmt_ident_run.neon.ll" "$E/pulsec_ident_spec.arm64.ll"
add "tmt_ident_run sse2 = spec" "Equal (checked)" "$E/tmt_ident_run.sse2.ll" "$E/pulsec_ident_spec.x86_64.ll"
add "mutant ident-alpha != spec" "NotEqual (replayed)" "$E/mutant-ident-alpha/neon.ll" "$E/pulsec_ident_spec.arm64.ll"

# fireemu: the extracted saturating add against its C specification in 128-bit arithmetic,
# which clang turns into llvm.sadd.sat.i64; integer parameters, no buffer.
S="$E/scalar"
if [ -f "$S/tx_agg.arm64.ll" ]; then
  for tag in arm64 x86_64; do
    add "tx_i64_saturating_add = spec ($tag)" "Equal (checked)" "$S/tx_agg.$tag.ll" "$S/tx_agg_spec.$tag.ll" - \
      FemuTxAggSpec_tx_i64_saturating_add spec_sat_add 0
  done
  add "mutant sat-limit != spec" "NotEqual (replayed)" "$S/mutant-sat-limit/tx_agg.arm64.ll" "$S/tx_agg_spec.arm64.ll" - \
    FemuTxAggSpec_tx_i64_saturating_add spec_sat_add 0
  add "lying solver, sat-limit" "Unknown (the proof was rejected)" "$S/mutant-sat-limit/tx_agg.arm64.ll" "$S/tx_agg_spec.arm64.ll" \
    "$ROOT/test/fake-solver-unsat.sh" FemuTxAggSpec_tx_i64_saturating_add spec_sat_add 0  # checked_add through its out-parameter; the specs compute in i128.
  for tag in arm64 x86_64; do
    add "tx_i64_checked_add fits = spec ($tag)" "Equal (checked)" "$S/tx_agg_impl.$tag.ll" "$S/tx_agg_spec.$tag.ll" - \
      impl_checked_add_fits spec_add_fits 0
    add "tx_i64_checked_add out = spec ($tag)" "Equal (checked)" "$S/tx_agg_impl.$tag.ll" "$S/tx_agg_spec.$tag.ll" - \
      impl_checked_add_out spec_checked_add_out 0
  done
  add "mutant fits-boundary != spec" "NotEqual (replayed)" "$S/mutant-fits-boundary/tx_agg_impl.arm64.ll" "$S/tx_agg_spec.arm64.ll" - \
    impl_checked_add_fits spec_add_fits 0
fi

# fireemu: the 128-bit clock helpers against their C specification in native 128-bit
# arithmetic (verification/smt/verify_clock_wire_equiv.smt2, parts 1-3, restated the limb code).
if [ -f "$S/clock_impl.arm64.ll" ]; then
  for tag in arm64 x86_64; do
    for f in cmp add_fits add_hi add_lo sub_fits sub_hi sub_lo; do
      add "femu_i128 $f = spec ($tag)" "Equal (checked)" "$S/clock_impl.$tag.ll" "$S/clock_spec.$tag.ll" - \
        "impl_i128_$f" "spec_i128_$f" 0
    done
  done
  add "mutant cmp-lo != spec" "NotEqual (replayed)" "$S/mutant-cmp-lo/clock_impl.arm64.ll" "$S/clock_spec.arm64.ll" - \
    impl_i128_cmp spec_i128_cmp 0
  add "mutant add-carry != spec (hi)" "NotEqual (replayed)" "$S/mutant-add-carry/clock_impl.arm64.ll" "$S/clock_spec.arm64.ll" - \
    impl_i128_add_hi spec_i128_add_hi 0
  add "mutant add-carry != spec (fits)" "NotEqual (replayed)" "$S/mutant-add-carry/clock_impl.arm64.ll" "$S/clock_spec.arm64.ll" - \
    impl_i128_add_fits spec_i128_add_fits 0
else
  echo "FAIL: $S/clock_impl.arm64.ll is missing; run test/e2e-consumers.sh first"; exit 1
fi

# fireemu: the retry step, the frame-prefix step and the outbox admission check against their C
# specification (verification/smt/verify_functions_equiv.smt2, parts 1, 4 and 5).
if [ -f "$S/functions_impl.arm64.ll" ]; then
  for tag in arm64 x86_64; do
    for f in retry_step_ms frame_prefix_step outbox_can_admit; do
      add "femu $f = spec ($tag)" "Equal (checked)" "$S/functions_impl.$tag.ll" "$S/functions_spec.$tag.ll" - \
        "impl_$f" "spec_$f" 0
    done
  done
  add "mutant retry-double != spec" "NotEqual (replayed)" "$S/mutant-retry-double/functions_impl.arm64.ll" \
    "$S/functions_spec.arm64.ll" - impl_retry_step_ms spec_retry_step_ms 0
  add "mutant admit-sum != spec" "NotEqual (replayed)" "$S/mutant-admit-sum/functions_impl.arm64.ll" \
    "$S/functions_spec.arm64.ll" - impl_outbox_can_admit spec_outbox_can_admit 0
  add "mutant frame-wrap != spec" "NotEqual (replayed)" "$S/mutant-frame-wrap/functions_impl.arm64.ll" \
    "$S/functions_spec.arm64.ll" - impl_frame_prefix_step spec_frame_prefix_step 0
  add "mutant frame-limit != spec" "NotEqual (replayed)" "$S/mutant-frame-limit/functions_impl.arm64.ll" \
    "$S/functions_spec.arm64.ll" - impl_frame_prefix_step spec_frame_prefix_step 0
else
  echo "FAIL: $S/functions_impl.arm64.ll is missing; run test/e2e-consumers.sh first"; exit 1
fi

# fireemu: the HTTP/2 frame header (verification/smt/verify_clock_wire_equiv.smt2, part 4).
# read takes any 9 bytes, roundtrip writes the fields and reads them back, reread reads any 9
# bytes and writes them back.
if [ -f "$S/h2_impl.arm64.ll" ]; then
  for tag in arm64 x86_64; do
    add "femu h2 read = spec ($tag)" "Equal (checked)" "$S/h2_impl.$tag.ll" "$S/h2_spec.$tag.ll" - impl_h2_read spec_h2_read 9
    add "femu h2 roundtrip = spec ($tag)" "Equal (checked)" "$S/h2_impl.$tag.ll" "$S/h2_spec.$tag.ll" - impl_h2_roundtrip spec_h2_roundtrip 0
    add "femu h2 reread = spec ($tag)" "Equal (checked)" "$S/h2_impl.$tag.ll" "$S/h2_spec.$tag.ll" - impl_h2_reread spec_h2_reread 9
  done
  add "mutant h2-reserved != spec (read)" "NotEqual (replayed)" "$S/mutant-h2-reserved/h2_impl.arm64.ll" "$S/h2_spec.arm64.ll" - \
    impl_h2_read spec_h2_read 9
  add "mutant h2-len != spec (roundtrip)" "NotEqual (replayed)" "$S/mutant-h2-len/h2_impl.arm64.ll" "$S/h2_spec.arm64.ll" - \
    impl_h2_roundtrip spec_h2_roundtrip 0
  add "mutant h2-len != spec (reread)" "NotEqual (replayed)" "$S/mutant-h2-len/h2_impl.arm64.ll" "$S/h2_spec.arm64.ll" - \
    impl_h2_reread spec_h2_reread 9
else
  echo "FAIL: $S/h2_impl.arm64.ll is missing; run test/e2e-consumers.sh first"; exit 1
fi

# fireemu: femu_align_up_u64 (verification/smt/verify_simd_equiv.smt2, theorem 4).
if [ -f "$S/align_impl.arm64.ll" ]; then
  for tag in arm64 x86_64; do
    add "femu align_up fast = % ($tag)" "Equal (checked)" "$S/align_impl.$tag.ll" "$S/align_spec.$tag.ll" - align_up align_up 0
  done
  add "mutant align-mask != %" "NotEqual (replayed)" "$S/mutant-align-mask/align_impl.arm64.ll" "$S/align_spec.arm64.ll" - \
    align_up align_up 0
else
  echo "FAIL: $S/align_impl.arm64.ll is missing; run test/e2e-consumers.sh first"; exit 1
fi

# fireemu: storage preconditions, resumable and GCS range steps
# (verification/smt/verify_storage_auth_equiv.smt2, parts 1-3).
if [ -f "$S/storage_impl.arm64.ll" ]; then
  for tag in arm64 x86_64; do
    for f in check_precond resumable_step gcs_range_step; do
      add "femu $f = spec ($tag)" "Equal (checked)" "$S/storage_impl.$tag.ll" "$S/storage_spec.$tag.ll" - "impl_$f" "spec_$f" 0
    done
  done
  add "mutant precond-mm != spec" "NotEqual (replayed)" "$S/mutant-precond-mm/storage_impl.arm64.ll" "$S/storage_spec.arm64.ll" - \
    impl_check_precond spec_check_precond 0
  add "mutant resumable-sum != spec" "NotEqual (replayed)" "$S/mutant-resumable-sum/storage_impl.arm64.ll" \
    "$S/storage_spec.arm64.ll" - impl_resumable_step spec_resumable_step 0
  add "mutant range-end != spec" "NotEqual (replayed)" "$S/mutant-range-end/storage_impl.arm64.ll" "$S/storage_spec.arm64.ll" - \
    impl_gcs_range_step spec_gcs_range_step 0
else
  echo "FAIL: $S/storage_impl.arm64.ll is missing; run test/e2e-consumers.sh first"; exit 1
fi

# fireemu: the B-tree key prefix (verification/smt/verify_crypto_equiv.smt2, theorem 1), two keys
# of 0 to 10 bytes in 20 bytes.
if [ -f "$S/btree_impl.arm64.ll" ]; then
  for tag in arm64 x86_64; do
    for f in prefix_lt prefix_sound; do
      add "femu btree $f = spec ($tag)" "Equal (checked)" "$S/btree_impl.$tag.ll" "$S/btree_spec.$tag.ll" - "impl_$f" "spec_$f" 20
    done
  done
  for f in prefix_lt prefix_sound; do
    add "mutant prefix-le != spec ($f)" "NotEqual (replayed)" "$S/mutant-prefix-le/btree_impl.arm64.ll" "$S/btree_spec.arm64.ll" - \
      "impl_$f" "spec_$f" 20
  done
else
  echo "FAIL: $S/btree_impl.arm64.ll is missing; run test/e2e-consumers.sh first"; exit 1
fi

# fireemu: cron next_from and the Vixie day match (verification/smt/verify_functions_equiv.smt2,
# parts 2 and 3), and the Groc ordinal day match (a division by 7 against comparisons).
if [ -f "$S/cron_impl.arm64.ll" ]; then
  for tag in arm64 x86_64; do
    for f in next_from day_matches groc_day_matches; do
      add "femu cron $f = spec ($tag)" "Equal (checked)" "$S/cron_impl.$tag.ll" "$S/cron_spec.$tag.ll" - "impl_$f" "spec_$f" 0
    done
  done
  add "mutant next-from != spec" "NotEqual (replayed)" "$S/mutant-next-from/cron_impl.arm64.ll" "$S/cron_spec.arm64.ll" - \
    impl_next_from spec_next_from 0
  add "mutant day-both != spec" "NotEqual (replayed)" "$S/mutant-day-both/cron_impl.arm64.ll" "$S/cron_spec.arm64.ll" - \
    impl_day_matches spec_day_matches 0
  add "mutant groc-ordinal != spec" "NotEqual (replayed)" "$S/mutant-groc-ordinal/cron_impl.arm64.ll" "$S/cron_spec.arm64.ll" - \
    impl_groc_day_matches spec_groc_day_matches 0
else
  echo "FAIL: $S/cron_impl.arm64.ll is missing; run test/e2e-consumers.sh first"; exit 1
fi

# fireemu: write-stream token helpers (verification/smt/verify_tx_agg_equiv.smt2, parts 3 and 4).
if [ -f "$S/txtok_impl.arm64.ll" ]; then
  for tag in arm64 x86_64; do
    add "femu be64 repack = spec ($tag)" "Equal (checked)" "$S/txtok_impl.$tag.ll" "$S/txtok_spec.$tag.ll" - \
      impl_be64_repack spec_be64_repack 8
    for f in seq_valid take_operand; do
      add "femu $f = spec ($tag)" "Equal (checked)" "$S/txtok_impl.$tag.ll" "$S/txtok_spec.$tag.ll" - "impl_$f" "spec_$f" 0
    done
  done
  add "mutant be64-shift != spec" "NotEqual (replayed)" "$S/mutant-be64-shift/txtok_impl.arm64.ll" "$S/txtok_spec.arm64.ll" - \
    impl_be64_repack spec_be64_repack 8
  add "mutant seq-ack0 != spec" "NotEqual (replayed)" "$S/mutant-seq-ack0/txtok_impl.arm64.ll" "$S/txtok_spec.arm64.ll" - \
    impl_seq_valid spec_seq_valid 0
  add "mutant max-tie != spec" "NotEqual (replayed)" "$S/mutant-max-tie/txtok_impl.arm64.ll" "$S/txtok_spec.arm64.ll" - \
    impl_take_operand spec_take_operand 0
else
  echo "FAIL: $S/txtok_impl.arm64.ll is missing; run test/e2e-consumers.sh first"; exit 1
fi

# fireemu: CEL four-valued operators and their laws (verification/smt/verify_re2_cel_equiv.smt2, part 3).
# fireemu-fstar's CEL division guards against test/specs/fireemu-cel-div.c (test/e2e-consumers.sh).
if [ -f "$S/celdiv_impl.arm64.ll" ]; then
  for tag in arm64 x86_64; do
    for f in div_ok div rem neg_ok neg; do
      add "femu cel $f = spec ($tag)" "Equal (checked)" "$S/celdiv_impl.$tag.ll" "$S/celdiv_spec.$tag.ll" - "impl_$f" "spec_$f" 0
    done
  done
  add "mutant celdiv-any-minus1 != spec (div_ok)" "NotEqual (replayed)" "$S/mutant-celdiv-any-minus1/celdiv_impl.arm64.ll" "$S/celdiv_spec.arm64.ll" - \
    impl_div_ok spec_div_ok 0
  add "mutant celdiv-any-minus1 != spec (div)" "NotEqual (replayed)" "$S/mutant-celdiv-any-minus1/celdiv_impl.arm64.ll" "$S/celdiv_spec.arm64.ll" - \
    impl_div spec_div 0
  add "mutant celdiv-no-min != spec (div, undefined)" "NotEqual (replayed)" "$S/mutant-celdiv-no-min/celdiv_impl.arm64.ll" "$S/celdiv_spec.arm64.ll" - \
    impl_div spec_div 0
  add "mutant celdiv-no-min != spec (rem, undefined)" "NotEqual (replayed)" "$S/mutant-celdiv-no-min/celdiv_impl.arm64.ll" "$S/celdiv_spec.arm64.ll" - \
    impl_rem spec_rem 0
  add "mutant celdiv-neg != spec (neg_ok)" "NotEqual (replayed)" "$S/mutant-celdiv-neg/celdiv_impl.arm64.ll" "$S/celdiv_spec.arm64.ll" - \
    impl_neg_ok spec_neg_ok 0
  add "mutant celdiv-neg != spec (neg)" "NotEqual (replayed)" "$S/mutant-celdiv-neg/celdiv_impl.arm64.ll" "$S/celdiv_spec.arm64.ll" - \
    impl_neg spec_neg 0
else
  echo "FAIL: $S/celdiv_impl.arm64.ll is missing; run test/e2e-consumers.sh first"; exit 1
fi
# fireemu: the ASCII character classes of femu_re2 (verify_re2_cel_equiv.smt2 parts 1 and 2): the
# 256-bit set lookup on a 32-byte buffer, and the (?i) case folding of a single character.
if [ -f "$S/re2class_impl.arm64.ll" ]; then
  for tag in arm64 x86_64; do
    add "femu re2 bitset test = spec ($tag)" "Equal (checked)" "$S/re2class_impl.$tag.ll" "$S/re2class_spec.$tag.ll" - \
      impl_test spec_test 32
    add "femu re2 (?i) fold = spec ($tag)" "Equal (checked)" "$S/re2class_impl.$tag.ll" "$S/re2class_spec.$tag.ll" - \
      impl_fold spec_fold 0
  done
  add "mutant re2-bit32 != spec (test)" "NotEqual (replayed)" "$S/mutant-re2-bit32/re2class_impl.arm64.ll" \
    "$S/re2class_spec.arm64.ll" - impl_test spec_test 32
  add "mutant re2-upper-z != spec (fold)" "NotEqual (replayed)" "$S/mutant-re2-upper-z/re2class_impl.arm64.ll" \
    "$S/re2class_spec.arm64.ll" - impl_fold spec_fold 0
  # femu_re2_bitset256_set on a local copy of the words, then the lookup (verify_re2_cel_equiv.smt2
  # parts 1 and 2, the writing half): the copy is an alloca written through a variable index.
  for tag in arm64 x86_64; do
    add "femu re2 bitset set = spec ($tag)" "Equal (checked)" "$S/re2class_impl.$tag.ll" "$S/re2class_spec.$tag.ll" - \
      impl_set spec_set 32
  done
  for m in re2-set-bit32 re2-set-xor re2-set-shift; do
    add "mutant $m != spec (set)" "NotEqual (replayed)" "$S/mutant-$m/re2class_impl.arm64.ll" \
      "$S/re2class_spec.arm64.ll" - impl_set spec_set 32
  done
else
  echo "FAIL: $S/re2class_impl.arm64.ll is missing; run test/e2e-consumers.sh first"; exit 1
fi
if [ -f "$S/cel_impl.arm64.ll" ]; then
  for tag in arm64 x86_64; do
    for f in or4 and4 not4 laws; do
      add "femu cel $f = spec ($tag)" "Equal (checked)" "$S/cel_impl.$tag.ll" "$S/cel_spec.$tag.ll" - "impl_$f" "spec_$f" 0
    done
  done
  add "mutant cel-or-hard != spec (or4)" "NotEqual (replayed)" "$S/mutant-cel-or-hard/cel_impl.arm64.ll" "$S/cel_spec.arm64.ll" - \
    impl_or4 spec_or4 0
  add "mutant cel-and-soft != spec (and4)" "NotEqual (replayed)" "$S/mutant-cel-and-soft/cel_impl.arm64.ll" "$S/cel_spec.arm64.ll" - \
    impl_and4 spec_and4 0
  add "mutant cel-and-soft breaks the laws" "NotEqual (replayed)" "$S/mutant-cel-and-soft/cel_impl.arm64.ll" "$S/cel_spec.arm64.ll" - \
    impl_laws spec_laws 0
  add "mutant cel-not-hard != spec (not4)" "NotEqual (replayed)" "$S/mutant-cel-not-hard/cel_impl.arm64.ll" "$S/cel_spec.arm64.ll" - \
    impl_not4 spec_not4 0
else
  echo "FAIL: $S/cel_impl.arm64.ll is missing; run test/e2e-consumers.sh first"; exit 1
fi

# The CRC instructions against each other and against a bit loop written in IR (test/fixtures/crc.ll).
C=test/fixtures/crc.ll
add "crc32cb = x86 crc32.32.8" "Equal (checked)" "$C" "$C" - arm_cb_byte x86_byte 0
add "crc32cb ignores the upper data bits" "Equal (checked)" "$C" "$C" - arm_cb_dirty arm_cb_byte 0
add "crc32cb = 8 bit steps in IR" "Equal (checked)" "$C" "$C" - sw_cb x86_byte 0
add "crc32cb twice = crc32ch" "Equal (checked)" "$C" "$C" - arm_cb_twice arm_ch 0
add "crc32cw = x86 crc32.32.32" "Equal (checked)" "$C" "$C" - arm_crc32cw x86_32_32 0
add "x86 crc32.64.64 = crc32cx on the low half" "Equal (checked)" "$C" "$C" - x86_q_wide arm_cx_wide 0
add "crc32b != crc32cb" "NotEqual (replayed)" "$C" "$C" - arm_crc32b arm_crc32cb 0
add "crc32x != crc32cx" "NotEqual (replayed)" "$C" "$C" - arm_crc32x arm_crc32cx 0
add "crc32ch != crc32cw" "NotEqual (replayed)" "$C" "$C" - arm_crc32ch arm_crc32cw 0

# The PICT pairs of verification/pict/crc.tsv: each instruction form against a bit loop in IR, with
# the same polynomial (Equal) or the other one (NotEqual). LLVM must accept the generated IR.
mkdir -p "$out/crc"
llvm_as=${LLVM_AS:-/opt/homebrew/opt/llvm@22/bin/llvm-as}
while IFS=$'\t' read -r fam bits acc data rel; do
  [ "$fam" = FAMILY ] && continue
  name="crc_${fam}_${bits}_${acc}_${data}_${rel}"
  want="$(python3 "$ROOT/test/gen-crc-case.py" "$fam" "$bits" "$acc" "$data" "$rel" "$out/crc/$name.a.ll" "$out/crc/$name.b.ll")" \
    || { echo "FAIL: test/gen-crc-case.py could not build $name"; exit 1; }
  if [ -x "$llvm_as" ]; then
    for side in a b; do
      "$llvm_as" "$out/crc/$name.$side.ll" -o /dev/null || { echo "FAIL: LLVM rejects $name.$side.ll"; exit 1; }
    done
  fi
  add "$name" "$want" "$out/crc/$name.a.ll" "$out/crc/$name.b.ll" - f f 16
done < "$ROOT/verification/pict/crc.tsv"

# The PICT pairs of verification/pict/div.tsv: one division against a shift, mask, compare,
# negation or the same operation on an equal divisor (test/gen-div-case.py), the expected verdict
# worked out from the row and cross-checked there by running both sides at 8 bits.
mkdir -p "$out/div"
while IFS=$'\t' read -r op w divisor dividend exact rel; do
  [ "$op" = OP ] && continue
  name="div_${op}_${w}_${divisor}_${dividend}_${exact}_${rel}"
  want="$(python3 "$ROOT/test/gen-div-case.py" "$op" "$w" "$divisor" "$dividend" "$exact" "$rel" "$out/div/$name.a.ll" "$out/div/$name.b.ll")" \
    || { echo "FAIL: test/gen-div-case.py could not build $name"; exit 1; }
  if [ -x "$llvm_as" ]; then
    for side in a b; do
      "$llvm_as" "$out/div/$name.$side.ll" -o /dev/null || { echo "FAIL: LLVM rejects $name.$side.ll"; exit 1; }
    done
  fi
  add "$name" "$want" "$out/div/$name.a.ll" "$out/div/$name.b.ll" - f f 16
done < "$ROOT/verification/pict/div.tsv"

# fireemu: CRC32C, the arm64 instructions against the byte loop (verification/smt/verify_crypto_equiv.smt2,
# theorem 4), on 1, 8 and 9 bytes.
if [ -f "$S/crc_hw.arm64.ll" ]; then
  for n in 1 8 9; do
    add "femu crc32c hw = byte loop ($n bytes)" "Equal (checked)" "$S/crc_hw.arm64.ll" "$S/crc_sw.arm64.ll" - \
      "crc_update$n" "crc_update$n" "$n"
  done
  add "mutant crc-poly != hw" "NotEqual (replayed)" "$S/crc_hw.arm64.ll" "$S/mutant-crc-poly/crc_sw.arm64.ll" - \
    crc_update8 crc_update8 8
  add "mutant crc-ieee != byte loop" "NotEqual (replayed)" "$S/mutant-crc-ieee/crc_hw.arm64.ll" "$S/crc_sw.arm64.ll" - \
    crc_update8 crc_update8 8
else
  echo "FAIL: $S/crc_hw.arm64.ll is missing; run test/e2e-consumers.sh first"; exit 1
fi

# pulsetok: the image checksum, the arm64 instructions against the byte loop
# (verification/smt/verify_simd_equiv.smt2, theorem 5), on 1, 8 and 9 bytes.
if [ -f "$S/pt_crc_hw.arm64.ll" ]; then
  for n in 1 8 9; do
    add "ptok crc32c hw = byte loop ($n bytes)" "Equal (checked)" "$S/pt_crc_hw.arm64.ll" "$S/pt_crc_sw.arm64.ll" - \
      "crc_compute$n" "crc_compute$n" "$n"
  done
  add "mutant crc-mask != hw" "NotEqual (replayed)" "$S/pt_crc_hw.arm64.ll" "$S/mutant-crc-mask/pt_crc_sw.arm64.ll" - \
    crc_compute8 crc_compute8 8
else
  echo "FAIL: $S/pt_crc_hw.arm64.ll is missing; run test/e2e-consumers.sh first"; exit 1
fi

# pulsetok (verification/smt/verify_simd_equiv.smt2, theorems 6-9).
if [ -f "$S/pt_utf8_impl.arm64.ll" ]; then
  for tag in arm64 x86_64; do
    add "ptok utf8 step = Pulse decoder ($tag)" "Equal (checked)" "$S/pt_utf8_impl.$tag.ll" "$S/pt_utf8_spec.$tag.ll" - \
      impl_utf8_step spec_utf8_step 4
    add "ptok heap key = lex order ($tag)" "Equal (checked)" "$S/pt_heap-key_impl.$tag.ll" "$S/pt_heap-key_spec.$tag.ll" - \
      impl_heap_key_lt spec_heap_key_lt 0
  done
  add "ptok letter run8 = byte loop (arm64)" "Equal (checked)" "$S/pt_letters_impl.arm64.ll" "$S/pt_letters_spec.arm64.ll" - \
    impl_letter_run8 spec_letter_run8 8
  add "mutant utf8-ed != decoder" "NotEqual (replayed)" "$S/mutant-utf8-ed/pt_utf8_impl.arm64.ll" "$S/pt_utf8_spec.arm64.ll" - \
    impl_utf8_step spec_utf8_step 4
  add "mutant utf8-cont != decoder" "NotEqual (replayed)" "$S/mutant-utf8-cont/pt_utf8_impl.arm64.ll" "$S/pt_utf8_spec.arm64.ll" - \
    impl_utf8_step spec_utf8_step 4
  add "mutant heap-shift != lex order" "NotEqual (replayed)" "$S/mutant-heap-shift/pt_heap-key_impl.arm64.ll" \
    "$S/pt_heap-key_spec.arm64.ll" - impl_heap_key_lt spec_heap_key_lt 0
  add "mutant letters-z != byte loop" "NotEqual (replayed)" "$S/mutant-letters-z/pt_letters_impl.arm64.ll" \
    "$S/pt_letters_spec.arm64.ll" - impl_letter_run8 spec_letter_run8 8
else
  echo "FAIL: $S/pt_utf8_impl.arm64.ll is missing; run test/e2e-consumers.sh first"; exit 1
fi

# The witness must be read from a complete model (CaDiCaL 3 needs --modelalllits).
W=test/fixtures/witness-model.ll
add "witness from a complete model" "NotEqual (replayed)" "$W" "$W" - step_wrapping step_spec 0

# Vector reductions against scalar folds written by hand (4 bytes).
R="$ROOT/test/fixtures/reduce.ll"
for op in add and or xor umax umin smax smin; do
  add "reduce.$op = scalar fold" "Equal (checked)" "$R" "$R" - "red_$op" "chain_$op" 4
done
add "reduce.smax = umax with the sign bit flipped" "Equal (checked)" "$R" "$R" - red_smax flip_smax 4
add "reduce.smin = umin with the sign bit flipped" "Equal (checked)" "$R" "$R" - red_smin flip_smin 4
add "reduce.umax != reduce.umin" "NotEqual (replayed)" "$R" "$R" - red_umax red_umin 4
add "reduce.umax != reduce.smax" "NotEqual (replayed)" "$R" "$R" - red_umax red_smax 4
add "reduce over a poison lane" "NotEqual (replayed)" "$R" "$R" - red_umax_poison_lane red_umax 4
# Lane poison is tracked per lane: masking the poison lane off makes the result defined.
add "reduce with the poison lane masked off" "Equal (checked)" "$R" "$R" - red_umax_poison_masked chain_umax_013 4

# Aligned loads and getelementptr over wider elements (test/fixtures/align.ll): an aligned load at a
# misaligned offset is undefined, the index is sign-extended before it is scaled, and nuw with a
# negative index gives a poison pointer.
L="$ROOT/test/fixtures/align.ll"
add "align 8 at 8 = bytes" "Equal (checked)" "$L" "$L" - at8_align8 at8_bytes 16
add "align 8 at 4 is undefined" "NotEqual (replayed)" "$L" "$L" - at4_align8 at4_bytes 16
add "i64 index scaled by 8 = bytes" "Equal (checked)" "$L" "$L" - word_scaled word_bytes 32
add "align 16 on the odd words is undefined" "NotEqual (replayed)" "$L" "$L" - word_align16 word_bytes 32
add "words from 4 with align 8 are undefined" "NotEqual (replayed)" "$L" "$L" - word_at4_align8 word_at4_bytes 20
add "words from 4 with align 4 = bytes" "Equal (checked)" "$L" "$L" - word_at4_align4 word_at4_bytes 20
add "a negative index is sign-extended" "Equal (checked)" "$L" "$L" - word_negative word_negative_bytes 16
add "nuw with a negative index is undefined" "NotEqual (replayed)" "$L" "$L" - word_negative_nuw word_negative_bytes 16
add "i32 index over i16 = bytes" "Equal (checked)" "$L" "$L" - half_scaled half_bytes 16
add "i128 elements with align 16 = bytes" "Equal (checked)" "$L" "$L" - wide_scaled wide_bytes 32

# Local objects (test/fixtures/slot.ll): what a store writes and a load reads back, uninitialized
# bytes, a variable index, alignment against the object's, and the lifetime markers.
O="$ROOT/test/fixtures/slot.ll"
add "slot: a store read back" "Equal (checked)" "$O" "$O" - roundtrip ident 0
add "slot: byte 1 of a stored word" "Equal (checked)" "$O" "$O" - byte1 byte1_spec 0
add "slot: byte 2 is not byte 1" "NotEqual (replayed)" "$O" "$O" - byte2 byte1_spec 0
add "slot: an unwritten byte is poison" "NotEqual (replayed)" "$O" "$O" - half_written zext8_spec 0
add "slot: two i32 stores read as an i64" "Equal (checked)" "$O" "$O" - two_halves two_halves_spec 0
add "slot: a vector store read as an i64" "Equal (checked)" "$O" "$O" - vector_store vector_store_spec 0
add "slot: a byte over a word" "Equal (checked)" "$O" "$O" - overwrite overwrite_spec 0
add "slot: a byte over a word, one further" "NotEqual (replayed)" "$O" "$O" - overwrite_off overwrite_spec 0
add "slot: a misaligned store is undefined" "NotEqual (replayed)" "$O" "$O" - misaligned misaligned_ok 0
add "slot: an unaligned store with align 4" "Equal (checked)" "$O" "$O" - misaligned_ok ident 0
add "slot: a word at a variable index" "Equal (checked)" "$O" "$O" - word_at ident2 0
add "slot: the other words keep their zeros" "Equal (checked)" "$O" "$O" - word0_after word0_after_spec 0
add "slot: an index past the object is undefined" "NotEqual (replayed)" "$O" "$O" - word_past word_at 0
add "slot: start, store, load, end" "Equal (checked)" "$O" "$O" - life ident8 0
add "slot: a store before the start is undefined" "NotEqual (replayed)" "$O" "$O" - store_before_start ident8 0
add "slot: a load after the end is poison" "NotEqual (replayed)" "$O" "$O" - load_after_end ident8 0

# The PICT pairs of verification/pict/gep.tsv: an element of a wider type read through a scaled,
# possibly negative index and an aligned load, against the same bytes through an i8 getelementptr
# (test/gen-gep-case.py, which cross-checks the expected verdict by running both sides).
mkdir -p "$out/gep"
while IFS=$'\t' read -r elem index sign flags align base rel; do
  [ "$elem" = ELEM ] && continue
  name="gep_${elem}_${index}_${sign}_${flags}_${align}_${base}_${rel}"
  want="$(python3 "$ROOT/test/gen-gep-case.py" "$elem" "$index" "$sign" "$flags" "$align" "$base" "$rel" \
    "$out/gep/$name.a.ll" "$out/gep/$name.b.ll")" || { echo "FAIL: test/gen-gep-case.py could not build $name"; exit 1; }
  if [ -x "$llvm_as" ]; then
    for side in a b; do
      "$llvm_as" "$out/gep/$name.$side.ll" -o /dev/null || { echo "FAIL: LLVM rejects $name.$side.ll"; exit 1; }
    done
  fi
  add "$name" "$want" "$out/gep/$name.a.ll" "$out/gep/$name.b.ll" - f f 48
done < "$ROOT/verification/pict/gep.tsv"

# The PICT pairs of verification/pict/slot.tsv: a store into a local object and a load back, against
# the same through single bytes (test/gen-slot-case.py, which works the verdict out from rules and
# from a byte-level simulation of both sides, and fails if they differ).
mkdir -p "$out/slot"
while IFS=$'\t' read -r obj st soff ld loff init life rel; do
  [ "$obj" = OBJ ] && continue
  name="slot_${obj}_${st}_${soff}_${ld}_${loff}_${init}_${life}_${rel}"
  want="$(python3 "$ROOT/test/gen-slot-case.py" "$obj" "$st" "$soff" "$ld" "$loff" "$init" "$life" "$rel" \
    "$out/slot/$name.a.ll" "$out/slot/$name.b.ll")" || { echo "FAIL: test/gen-slot-case.py could not build $name"; exit 1; }
  if [ -x "$llvm_as" ]; then
    for side in a b; do
      "$llvm_as" "$out/slot/$name.$side.ll" -o /dev/null || { echo "FAIL: LLVM rejects $name.$side.ll"; exit 1; }
    done
  fi
  add "$name" "$want" "$out/slot/$name.a.ll" "$out/slot/$name.b.ll" - f f 0
done < "$ROOT/verification/pict/slot.tsv"

# NEON TBL: two tables against one at a time (test/fixtures/tbl.ll), and every form against a
# byte loop that reads the table at a variable index (test/specs/neon-tbl.c, arm64).
T="$ROOT/test/fixtures/tbl.ll"
add "tbl2 = tbl1 on each table" "Equal (checked)" "$T" "$T" - tbl2 tbl2_split 48
add "tbl2 != tbl1 on each table, off by one" "NotEqual (replayed)" "$T" "$T" - tbl2 tbl2_split_off 48
add "tbl past the end = 0" "Equal (checked)" "$T" "$T" - tbl1_d_high zero64 24
add "tbl with a poison table" "NotEqual (replayed)" "$T" "$T" - tbl1_d_poison_table tbl1_d 24
N="$out/neon-tbl.ll"
"$ROOT/scripts/emit-fn-ir.sh" --source "$ROOT/test/specs/neon-tbl.c" --target arm64-apple-macos14 -o "$N" \
  || { echo "FAIL: test/specs/neon-tbl.c did not compile"; exit 1; }
for n in 1 2 3 4; do
  add "tbl$n = byte loop" "Equal (checked)" "$N" "$N" - "tbl$n" "ref$n" $((16 * n + 16))
done
add "tbl1 on 8 lanes = byte loop" "Equal (checked)" "$N" "$N" - tbl1d ref1d 24
add "tbl2 != byte loop reading one past the end" "NotEqual (replayed)" "$N" "$N" - tbl2 ref2_past 48

# pulsec's analyzer body scanner (verify_analyzer_simd.smt2 parts 1-4): NEON (TBL nibble tables)
# and SSE2 against the scalar build, in its four configurations, 17 bytes (test/e2e-consumers.sh
# builds them).
[ -f "$E/an_body.scalar.ll" ] || { echo "FAIL: $E/an_body.scalar.ll is missing; run test/e2e-consumers.sh first"; exit 1; }
for f in body_cjs_jsx body_esm_jsx body_cjs_tsx body_esm_tsx; do
  add "analyzer $f neon = scalar" "Equal (checked)" "$E/an_body.neon.ll" "$E/an_body.scalar.ll" - "$f" "$f" 17
  add "analyzer $f sse2 = scalar" "Equal (checked)" "$E/an_body.sse2.ll" "$E/an_body.scalar.ll" - "$f" "$f" 17
done
add "mutant an-brace != scalar" "NotEqual (replayed)" "$E/mutant-an-brace/neon.ll" "$E/an_body.scalar.ll" - \
  body_cjs_jsx body_cjs_jsx 17

# fshl/fshr, bswap, ctpop, abs, ucmp/scmp against open-coded forms (integer parameters).
I="$ROOT/test/fixtures/intr3.ll"
add "shl i64 by 13 = (x + x) << 12" "Equal (checked)" "$I" "$I" - shl13 dbl_shl12 0
add "shl nuw may lose a bit, shl may not" "NotEqual (replayed)" "$I" "$I" - shl_nuw3 shl3 0
add "shl nuw of a masked value = shl" "Equal (checked)" "$I" "$I" - shl_nuw3_masked shl3_masked 0
add "shl nuw by a bounded amount = shl" "Equal (checked)" "$I" "$I" - shl_nuw_var shl_var_plain 0
add "shl nsw may overflow, shl may not" "NotEqual (replayed)" "$I" "$I" - shl_nsw3 shl3 0
add "shl nsw of a sign-extended i32 = shl" "Equal (checked)" "$I" "$I" - shl_nsw3_sext shl3_sext 0
add "shl nsw i8 by 8 in i16 = shl (fits at -32768)" "Equal (checked)" "$I" "$I" - shl_nsw8_i8 shl8_i8 0
add "shl nsw i8 by 9 in i16 may overflow" "NotEqual (replayed)" "$I" "$I" - shl_nsw9_i8 shl9_i8 0
add "shl nuw nsw by a bounded amount = shl" "Equal (checked)" "$I" "$I" - shl_nuw_nsw_var shl_var_plain 0
add "fshl(x, x, 13) = rotate by shifts" "Equal (checked)" "$I" "$I" - rotl13 rotl13_open 0
add "fshl(x, x, 13) != rotate by 12" "NotEqual (replayed)" "$I" "$I" - rotl13 rotl12_open 0
add "fshr(x, x, n) = fshl(x, x, -n)" "Equal (checked)" "$I" "$I" - rotr_var rotl_neg 0
add "fshl(a, b, n) = shifts with the zero case" "Equal (checked)" "$I" "$I" - fshl_var fshl_var_open 0
add "fshl(a, b, n) != shifts without the zero case" "NotEqual (replayed)" "$I" "$I" - fshl_var fshl_var_nozero 0
add "fshl on i24" "Refused (outside the checked fragment)" "$I" "$I" - fshl_i24 fshl_i24 0
add "bswap(bswap(x)) = x" "Equal (checked)" "$I" "$I" - bswap_twice ident64 0
add "bswap.i32 = shifts and masks" "Equal (checked)" "$I" "$I" - bswap32 bswap32_open 0
add "bswap.v8i16 = rotate each lane by 8" "Equal (checked)" "$I" "$I" - bswap_v8 rot8_v8 16
add "ctpop.i8 = SWAR count" "Equal (checked)" "$I" "$I" - ctpop8 ctpop8_open 0
add "ctpop.i64 = 64 - ctpop of the complement" "Equal (checked)" "$I" "$I" - ctpop64 ctpop64_not 0
add "abs = select on the sign" "Equal (checked)" "$I" "$I" - abs_wrap abs_open 0
add "abs with int-min poison != abs" "NotEqual (replayed)" "$I" "$I" - abs_poison abs_wrap 0
add "abs with int-min poison, guarded = abs" "Equal (checked)" "$I" "$I" - abs_poison_guarded abs_wrap 0
add "ucmp.i32.i64 = selects" "Equal (checked)" "$I" "$I" - ucmp64 ucmp64_open 0
add "scmp.i32.i64 = gt - lt" "Equal (checked)" "$I" "$I" - scmp64 scmp64_open 0
add "scmp.i8.i128 = selects" "Equal (checked)" "$I" "$I" - scmp128 scmp128_open 32
add "ucmp != scmp" "NotEqual (replayed)" "$I" "$I" - ucmp64 scmp64 0

# mul: constant factors against shifts, the flags at their edges, two variables (i8).
U="$ROOT/test/fixtures/mul.ll"
add "x * 10 = (x << 3) + (x << 1)" "Equal (checked)" "$U" "$U" - mul10 mul10_open 0
add "x * 10 != x * 11" "NotEqual (replayed)" "$U" "$U" - mul10 mul11 0
add "mul nuw that cannot wrap = mul" "Equal (checked)" "$U" "$U" - mul_nuw_masked mul_masked 0
add "mul nuw that can wrap != mul" "NotEqual (replayed)" "$U" "$U" - mul_nuw_wide mul_wide 0
add "mul nsw by -1 != negation (-128)" "NotEqual (replayed)" "$U" "$U" - mul_nsw_neg1 neg_guarded 0
add "mul nsw by -1 without -128 = negation" "Equal (checked)" "$U" "$U" - mul_nsw_neg1_guarded neg_guarded 0
add "a * b = b * a (i8)" "Equal (checked)" "$U" "$U" - mul_ab mul_ba 0
add "a * (b + 1) = a * b + a (i8)" "Equal (checked)" "$U" "$U" - mul_ab_plus_a mul_ab_add_a 0
add "a * (b + 1) != a * b (i8)" "NotEqual (replayed)" "$U" "$U" - mul_ab_plus_a mul_ab 0
add "mul nuw nsw within both ranges = mul" "Equal (checked)" "$U" "$U" - mul_both_small mul_small 0
add "mul nuw nsw past the signed range != mul" "NotEqual (replayed)" "$U" "$U" - mul_both_over mul_over 0
add "mul nuw within the unsigned range = mul" "Equal (checked)" "$U" "$U" - mul_nuw_only_over mul_over 0

# udiv/sdiv/urem/srem: powers of two, a constant divisor against its multiply-and-shift (16 bits;
# at 32 bits the solver does not answer within 300 s), the division identity with two variables,
# and the undefined and poison cases (a divisor that can be zero, sdiv by -1, exact).
V="$ROOT/test/fixtures/div.ll"
add "udiv by 8 = lshr 3" "Equal (checked)" "$V" "$V" - udiv8 lshr3 0
add "urem by 8 = and 7" "Equal (checked)" "$V" "$V" - urem8 and7 0
add "sdiv by 2 = add the sign, ashr 1" "Equal (checked)" "$V" "$V" - sdiv2 sdiv2_open 0
add "sdiv by 2 != ashr 1" "NotEqual (replayed)" "$V" "$V" - sdiv2 ashr1 0
add "srem by 2 = x - (rounded x & -2)" "Equal (checked)" "$V" "$V" - srem2 srem2_open 0
add "udiv i16 by 10 = (x * 52429) >> 19" "Equal (checked)" "$V" "$V" - udiv10_16 udiv10_16_magic 0
add "urem i16 by 10 = x - (x / 10) * 10" "Equal (checked)" "$V" "$V" - urem10_16 urem10_16_open 0
add "udiv by 10 != multiplier one too small" "NotEqual (replayed)" "$V" "$V" - udiv10 udiv10_magic_off 0
add "urem = a - (a / b) * b (i8)" "Equal (checked)" "$V" "$V" - urem_ab urem_ab_open 0
add "srem = a - (a / b) * b (i8)" "Equal (checked)" "$V" "$V" - srem_ab srem_ab_open 0
add "(-a) / b != -(a / b) at -128 (i8)" "NotEqual (replayed)" "$V" "$V" - sdiv_neg neg_sdiv 0
add "(-a) / b = -(a / b) without -128 (i8)" "Equal (checked)" "$V" "$V" - sdiv_neg_guarded neg_sdiv_guarded 0
add "udiv by a value that can be 0 is undefined" "NotEqual (replayed)" "$V" "$V" - udiv_any udiv_any 0
add "sdiv by -1 != negation (-2^31)" "NotEqual (replayed)" "$V" "$V" - sdiv_m1 neg32 0
add "sdiv by -1 = negation without -2^31" "Equal (checked)" "$V" "$V" - sdiv_m1_guarded neg32_guarded 0
add "udiv by -1 = (x == max)" "Equal (checked)" "$V" "$V" - udiv_m1 is_max 0
add "udiv exact by 4 != lshr 2" "NotEqual (replayed)" "$V" "$V" - udiv_exact4 lshr2 0
add "sdiv exact by 4 of a multiple of 4 = ashr 2" "Equal (checked)" "$V" "$V" - sdiv_exact4_aligned ashr2_aligned 0
# Structural hashing: both sides share the divider. Run with CaDiCaL's default configuration
# alone, which answered neither pair within 120 s before the circuits were hashed.
add "two copies of a 64-bit remainder of magnitudes" "Equal (checked)" "$V" "$V" cadical rem64_abs rem64_abs_copy 0
add "srem = remainder of magnitudes with the sign of a (i64)" "Equal (checked)" "$V" "$V" cadical srem64_guarded rem64_abs 0
# Range attributes on call results: poison outside the range.
add "abs with a range that always holds = abs" "Equal (checked)" "$V" "$V" - abs8_range_all abs8 0
add "abs = abs with a range that always holds" "Equal (checked)" "$V" "$V" - abs8 abs8_range_all 0
add "abs with range [0, 100) is poison at 100" "NotEqual (replayed)" "$V" "$V" - abs8_range_100 abs8 0
add "abs != abs with range [0, 100)" "NotEqual (replayed)" "$V" "$V" - abs8 abs8_range_100 0
add "range [0, 100) holds on inputs below 100" "Equal (checked)" "$V" "$V" - abs8_small abs8_small_range_100 0
add "umax(x, 250) with the wrapping range [250, 3)" "Equal (checked)" "$V" "$V" - umax250 umax250_range_wrap 0
add "umax(x, 250) with the range [250, 255) misses 255" "NotEqual (replayed)" "$V" "$V" - umax250 umax250_range_short 0

# The PICT pairs of verification/pict/intr3.tsv, as `make test` wrote them to build/test.
# abs with int-min poison on a read value can be poison, which no equal pair may be.
while IFS=$'\t' read -r op shape arg cfg rel; do
  [ "$op" = OP ] && continue
  name="intr3_${op}_${shape}_${arg}_${cfg}_${rel}"
  [ -f "$ROOT/build/test/$name.a.ll" ] || { echo "FAIL: build/test/$name.a.ll is missing; run make test first"; exit 1; }
  if [ "$rel" = mutated ] || { [ "$op" = abs_true ] && [ "$arg" = input ]; }; then want="NotEqual (replayed)"; else want="Equal (checked)"; fi
  add "$name" "$want" "$ROOT/build/test/$name.a.ll" "$ROOT/build/test/$name.b.ll" - f f 48
done < "$ROOT/verification/pict/intr3.tsv"

run_one() {
  local n="$1" name want a b solver fa fb bytes
  IFS=$'\t' read -r name want a b solver fa fb bytes < <(sed -n "${n}p" "$list")
  local got t0
  t0=$(perl -MTime::HiRes=time -e 'printf "%.2f", time')
  [ "$solver" = - ] && solver="${PEQUIV_SOLVER:-}"; PEQUIV_SOLVER="$solver" "$ROOT/tools/check-pair.sh" "$a" "$fa" "$b" "$fb" "$bytes" 4000 > "$out/$n.log" 2>&1
  echo "exit status $?" >> "$out/$n.log"
  perl -MTime::HiRes=time -e 'printf "%.2f\t%s\n", time - $ARGV[0], $ARGV[1]' "$t0" "$name" > "$out/$n.time"
  got="$(grep '^verdict:' "$out/$n.log" | sed 's/^verdict: //')"
  case "$got" in
    "$want"*) echo "ok   $name: $got" > "$out/$n.res" ;;
    *) { echo "FAIL $name: wanted '$want', got '$got'"; tail -5 "$out/$n.log" | sed 's/^/     | /'; } > "$out/$n.res" ;;
  esac
}
export -f run_one; export ROOT list out
total=$(wc -l < "$list" | tr -d ' ')
# The slowest cases of the last run start first (new cases before them), so that a long case does
# not start last and set the wall time. build/e2e-checked-times.tsv holds seconds and name per case.
times="$ROOT/build/e2e-checked-times.tsv"
if [ -f "$times" ]; then
  awk -F'\t' 'NR == FNR { t[$2] = $1; next } { print (($1 in t) ? t[$1] : 1e9) "\t" FNR }' "$times" <(cut -f1 "$list") |
    sort -t$'\t' -k1,1gr -k2,2n | cut -f2
else
  seq 1 "$total"
fi | xargs -P "$JOBS" -I{} bash -c 'run_one {}'
for n in $(seq 1 "$total"); do cat "$out/$n.res"; done
for n in $(seq 1 "$total"); do cat "$out/$n.time"; done | sort -t$'\t' -k1,1gr > "$times.new" && mv "$times.new" "$times"
echo "slowest cases (seconds):"; head -5 "$times" | sed 's/^/  /'
fails=$(cat "$out"/*.res | grep -c '^FAIL')
echo "e2e-checked: $total cases, $fails failed"
[ "$fails" = 0 ]
