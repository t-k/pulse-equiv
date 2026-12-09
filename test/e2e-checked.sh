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
add() { printf '%s\t%s\t%s\t%s\t%s\n' "$1" "$2" "$3" "$4" "${5:-}" >> "$list"; }
for f in ptok_simd_ascii_alpha_run16 ptok_simd_ascii_lower_run16 ptok_simd_ascii_space_run16 ptok_simd_first_non_ascii16 \
         femu_simd_first_json_special16 femu_simd_first_non_ascii16 femu_simd_first_zero_or_slash16 femu_simd_first_zero16; do
  [ -f "$E/$f.neon.ll" ] || { echo "FAIL: $E/$f.neon.ll is missing; run test/e2e-consumers.sh first"; exit 1; }
  add "$f neon=scalar" "Equal (checked)" "$E/$f.neon.ll" "$E/$f.scalar.ll"
  add "$f sse2=scalar" "Equal (checked)" "$E/$f.sse2.ll" "$E/$f.scalar-x86.ll"
  add "$f neon=sse2" "Equal (checked)" "$E/$f.neon.ll" "$E/$f.sse2.ll"
done
g=ptok_simd_first_non_ascii16
add "mutant zero-result" "NotEqual (replayed)" "$E/mutant-zero-result/neon.ll" "$E/$g.scalar.ll"
add "mutant lane-shift" "NotEqual (replayed)" "$E/mutant-lane-shift/neon.ll" "$E/$g.scalar.ll"
add "mutant zero-guard-x86" "NotEqual (replayed)" "$E/mutant-zero-guard-x86/sse2.ll" "$E/$g.scalar-x86.ll"
add "mutant zero-guard-arm" "Equal (checked)" "$E/mutant-zero-guard-arm/neon.ll" "$E/$g.scalar.ll"
add "mutant scalar-threshold" "NotEqual (replayed)" "$E/$g.neon.ll" "$E/mutant-scalar-threshold/scalar.ll"
add "lying solver, equal pair" "Unknown (the proof was rejected)" "$E/$g.sse2.ll" "$E/$g.scalar-x86.ll" "$ROOT/test/fake-solver-unsat.sh"
add "lying solver, unequal pair" "Unknown (the proof was rejected)" "$E/mutant-zero-result/neon.ll" "$E/$g.scalar.ll" "$ROOT/test/fake-solver-unsat.sh"

run_one() {
  local n="$1" name want a b solver
  IFS=$'\t' read -r name want a b solver < <(sed -n "${n}p" "$list")
  local got
  PEQUIV_SOLVER="${solver:-cadical}" "$ROOT/tools/check-pair.sh" "$a" pequiv_entry "$b" pequiv_entry 16 4000 > "$out/$n.log" 2>&1
  echo "exit status $?" >> "$out/$n.log"
  got="$(grep '^verdict:' "$out/$n.log" | sed 's/^verdict: //')"
  case "$got" in
    "$want"*) echo "ok   $name: $got" > "$out/$n.res" ;;
    *) { echo "FAIL $name: wanted '$want', got '$got'"; tail -5 "$out/$n.log" | sed 's/^/     | /'; } > "$out/$n.res" ;;
  esac
}
export -f run_one; export ROOT list out
total=$(wc -l < "$list" | tr -d ' ')
seq 1 "$total" | xargs -P "$JOBS" -I{} bash -c 'run_one {}'
for n in $(seq 1 "$total"); do cat "$out/$n.res"; done
fails=$(cat "$out"/*.res | grep -c '^FAIL')
echo "e2e-checked: $total cases, $fails failed"
[ "$fails" = 0 ]
