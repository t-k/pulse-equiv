#!/usr/bin/env bash
# Run the hand-written cases (test/cases.tsv) and the PICT-generated operator pairs.
set -euo pipefail
cd "$(dirname "$0")/.."

export PEQUIV=${PEQUIV:-build/pequiv}
work=build/test
mkdir -p "$work"
llvm_as=${LLVM_AS:-/opt/homebrew/opt/llvm@22/bin/llvm-as}

# Inputs that must be refused before parsing: a control character and a NUL byte.
printf 'target datalayout = "e"\ndefine i32 @ok(ptr %%0) {\n  ret i32 \0015\n}\n' > "$work/ctrl.ll"
printf 'target datalayout = "e"\ndefine i32 @ok(ptr %%0) {\n  ret i32 5\000\n}\n' > "$work/nul.ll"

pass=0
fail=0

exit_code_for() {
  case "$1" in
    OracleEqual) echo 0 ;;
    NotEqual|UndefinedA|UndefinedB) echo 1 ;;
    Unsupported) echo 2 ;;
    *) echo 99 ;;
  esac
}

# check NAME EXPECTED NEEDLE FILE_A FN_A FILE_B FN_B BYTES
check() {
  local name=$1 expected=$2 needle=$3 output rc verdict
  set +e
  output=$(scripts/pequiv-check --a "$4" "$5" --b "$6" "$7" --bytes "$8" 2>&1)
  rc=$?
  set -e
  verdict=$(printf '%s\n' "$output" | sed -n 's/^verdict: \([A-Za-z]*\).*/\1/p' | tail -n 1)
  if [ "$verdict" != "$expected" ] || [ "$rc" != "$(exit_code_for "$expected")" ]; then
    echo "FAIL $name: expected $expected, got ${verdict:-none} (exit $rc)"
    printf '%s\n' "$output" | sed 's/^/    /'
    fail=$((fail + 1))
    return 0
  fi
  if [ "$needle" != "-" ] && ! printf '%s\n' "$output" | grep -qF -- "$needle"; then
    echo "FAIL $name: output lacks '$needle'"
    printf '%s\n' "$output" | sed 's/^/    /'
    fail=$((fail + 1))
    return 0
  fi
  pass=$((pass + 1))
}

while IFS=$'\t' read -r name a b bytes expected needle; do
  case "$name" in '#'*|'') continue ;; esac
  check "$name" "$expected" "$needle" "${a%%:*}" "${a##*:}" "${b%%:*}" "${b##*:}" "$bytes"
done < test/cases.tsv
hand=$((pass + fail))

generated=0
while IFS=$'\t' read -r op shape flag rhs cfg rel; do
  [ "$op" = OP ] && continue
  name="binop_${op}_${shape}_${flag}_${rhs}_${cfg}_${rel}"
  expected=$(test/gen-binop-case.sh "$op" "$shape" "$flag" "$rhs" "$cfg" "$rel" "$work/$name.a.ll" "$work/$name.b.ll")
  if [ -x "$llvm_as" ]; then
    # The generator must produce IR that LLVM itself accepts.
    "$llvm_as" "$work/$name.a.ll" -o /dev/null
    "$llvm_as" "$work/$name.b.ll" -o /dev/null
  fi
  check "$name" "$expected" - "$work/$name.a.ll" f "$work/$name.b.ll" f 32
  generated=$((generated + 1))
done < verification/pict/binop_pairs.tsv

echo "hand-written: $hand, generated: $generated, passed: $pass, failed: $fail"
[ "$fail" -eq 0 ] && [ "$hand" -ge 79 ] && [ "$generated" -ge 48 ]
