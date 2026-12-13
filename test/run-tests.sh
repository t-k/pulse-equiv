#!/usr/bin/env bash
# Run the hand-written cases (test/cases.tsv) and the PICT-generated operator pairs.
# Cases run in parallel (TEST_JOBS, default 8); each prints one PASS or FAIL line.
set -euo pipefail
cd "$(dirname "$0")/.."

export PEQUIV=${PEQUIV:-build/pequiv}
work=${TEST_WORK:-build/test}
mkdir -p "$work"
llvm_as=${LLVM_AS:-/opt/homebrew/opt/llvm@22/bin/llvm-as}
jobs_file="$work/jobs.txt"
: > "$jobs_file"

# Inputs that must be refused before parsing: a control character and a NUL byte.
mkdir -p build/test
# Written through a rename so parallel runs never read a half-written file.
printf 'target datalayout = "e"\ndefine i32 @ok(ptr %%0) {\n  ret i32 \0015\n}\n' > "$work/ctrl.ll.tmp" && mv "$work/ctrl.ll.tmp" build/test/ctrl.ll
printf 'target datalayout = "e"\ndefine i32 @ok(ptr %%0) {\n  ret i32 5\000\n}\n' > "$work/nul.ll.tmp" && mv "$work/nul.ll.tmp" build/test/nul.ll

# One job per line, fields separated by the unit separator so needles may contain spaces.
job() {
  local IFS=$'\037'
  printf '%s\n' "$*" >> "$jobs_file"
}

hand=0
while IFS=$'\t' read -r name a b bytes expected needle; do
  case "$name" in '#'*|'') continue ;; esac
  job "$name" "$expected" "$needle" "${a%%:*}" "${a##*:}" "${b%%:*}" "${b##*:}" "$bytes"
  hand=$((hand + 1))
done < test/cases.tsv

generated=0
while read -r width abi expected; do
  name="layout_i${width}_${abi}"
  input="$work/$name.ll"
  printf 'target datalayout = "e-i%s:%s"\ndefine i32 @ok(ptr %%p) {\n  ret i32 5\n}\n' "$width" "$abi" > "$input"
  if [ "$expected" = OracleEqual ] && [ -x "$llvm_as" ] && [ -z "${TEST_SKIP_LLVM_AS:-}" ]; then
    "$llvm_as" "$input" -o /dev/null
  fi
  needle=-
  if [ "$expected" = Unsupported ]; then
    needle="aligns i$width to $abi bits"
  fi
  job "$name" "$expected" "$needle" "$input" ok test/fixtures/slot.ll ok 16
  generated=$((generated + 1))
done <<'EOF'
8 16 Unsupported
16 32 Unsupported
64 128 Unsupported
24 32 OracleEqual
128 128 OracleEqual
EOF

gen_binop_list="$work/binop.in"
awk 'NR > 1 && NF > 0 { print }' verification/pict/binop_pairs.tsv > "$gen_binop_list"
gen_binop_count=$(wc -l < "$gen_binop_list" | tr -d ' ')
xargs -P "${TEST_JOBS:-8}" -L 1 bash -c '
  set -euo pipefail
  work=$1 llvm_as=$2 op=$3 shape=$4 flag=$5 rhs=$6 cfg=$7 rel=$8
  name="binop_${op}_${shape}_${flag}_${rhs}_${cfg}_${rel}"
  expected=$(test/gen-binop-case.sh "$op" "$shape" "$flag" "$rhs" "$cfg" "$rel" "$work/$name.a.ll" "$work/$name.b.ll")
  if [ -x "$llvm_as" ] && [ -z "${TEST_SKIP_LLVM_AS:-}" ]; then
    "$llvm_as" "$work/$name.a.ll" -o /dev/null
    "$llvm_as" "$work/$name.b.ll" -o /dev/null
  fi
  printf "%s\037%s\037-\037%s\037f\037%s\037f\03732\n" "$name" "$expected" "$work/$name.a.ll" "$work/$name.b.ll"
' _ "$work" "$llvm_as" < "$gen_binop_list" >> "$jobs_file"
generated=$((generated + gen_binop_count))

gen_intr3_list="$work/intr3.in"
awk 'NR > 1 && NF > 0 { print }' verification/pict/intr3.tsv > "$gen_intr3_list"
gen_intr3_count=$(wc -l < "$gen_intr3_list" | tr -d ' ')
xargs -P "${TEST_JOBS:-8}" -L 1 bash -c '
  set -euo pipefail
  work=$1 llvm_as=$2 op=$3 shape=$4 arg=$5 cfg=$6 rel=$7
  name="intr3_${op}_${shape}_${arg}_${cfg}_${rel}"
  expected=$(test/gen-intr3-case.sh "$op" "$shape" "$arg" "$cfg" "$rel" "$work/$name.a.ll" "$work/$name.b.ll")
  if [ -x "$llvm_as" ] && [ -z "${TEST_SKIP_LLVM_AS:-}" ]; then
    "$llvm_as" "$work/$name.a.ll" -o /dev/null
    "$llvm_as" "$work/$name.b.ll" -o /dev/null
  fi
  printf "%s\037%s\037-\037%s\037f\037%s\037f\03748\n" "$name" "$expected" "$work/$name.a.ll" "$work/$name.b.ll"
' _ "$work" "$llvm_as" < "$gen_intr3_list" >> "$jobs_file"
generated=$((generated + gen_intr3_count))

tr '\037\n' '\0\0' < "$jobs_file" | xargs -0 -n 8 -P "${TEST_JOBS:-8}" test/run-case.sh > "$work/results.txt"
# A solver error must never be read as an equal verdict, whatever the answers say.
set +e
error_output=$(Z3_EXE=test/fake-z3-error.sh scripts/pequiv-check --a test/fixtures/basic.ll ret_b0 --b test/fixtures/basic.ll ret_b0 --bytes 16 2>&1)
error_rc=$?
set -e
if [ "$error_rc" = 3 ] && printf '%s\n' "$error_output" | grep -q '^verdict: Unknown'; then
  echo "PASS solver_error_is_unknown" >> "$work/results.txt"
else
  echo "FAIL solver_error_is_unknown: exit $error_rc: $error_output" >> "$work/results.txt"
fi
hand=$((hand + 1))

# Incomplete command lines print the usage text and exit 2 without reading past argv.
usage_case() {
  local name=$1 output rc
  shift
  set +e
  output=$("$PEQUIV" "$@" 2>&1)
  rc=$?
  set -e
  if [ "$rc" = 2 ] && printf '%s\n' "$output" | grep -q '^usage: pequiv emit'; then
    echo "PASS $name" >> "$work/results.txt"
  else
    echo "FAIL $name: exit $rc: $output" >> "$work/results.txt"
  fi
  hand=$((hand + 1))
}
f=test/fixtures/basic.ll
usage_case cli_no_arguments
usage_case cli_unknown_command check
usage_case cli_emit_only emit
usage_case cli_a_without_function emit --b $f ret_b0 --bytes 16 --a $f
usage_case cli_a_without_anything emit --b $f ret_b0 --bytes 16 --a
usage_case cli_b_without_function emit --a $f ret_b0 --bytes 16 --b $f
usage_case cli_bytes_without_value emit --a $f ret_b0 --b $f ret_b0 --bytes
usage_case cli_only_without_value emit --a $f ret_b0 --b $f ret_b0 --bytes 16 --only
usage_case cli_missing_bytes emit --a $f ret_b0 --b $f ret_b0
usage_case cli_missing_b emit --a $f ret_b0 --bytes 16
usage_case cli_stray_argument emit --a $f ret_b0 --b $f ret_b0 --bytes 16 stray
usage_case cli_bad_b_name emit --a $f ret_b0 --b $f 'ret|b0' --bytes 16

pass=$(grep -c '^PASS ' "$work/results.txt" || true)
fail=$(grep -c '^FAIL ' "$work/results.txt" || true)
grep '^FAIL ' "$work/results.txt" || true
echo "hand-written: $hand, generated: $generated, passed: $pass, failed: $fail"
[ "$fail" -eq 0 ] && [ "$pass" -eq $((hand + generated)) ] && [ "$hand" -ge 119 ] && [ "$generated" -ge 48 ]
