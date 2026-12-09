#!/usr/bin/env bash
# Run one case and print "PASS name" or "FAIL name ..." (always exits 0; the caller counts).
#   run-case.sh NAME EXPECTED NEEDLE FILE_A FN_A FILE_B FN_B BYTES
set -uo pipefail
name=$1 expected=$2 needle=$3
case "$expected" in
  OracleEqual) want_rc=0 ;;
  NotEqual|UndefinedA|UndefinedB) want_rc=1 ;;
  Unsupported) want_rc=2 ;;
  *) want_rc=99 ;;
esac
output=$(scripts/pequiv-check --a "$4" "$5" --b "$6" "$7" --bytes "$8" 2>&1)
rc=$?
verdict=$(printf '%s\n' "$output" | sed -n 's/^verdict: \([A-Za-z]*\).*/\1/p' | tail -n 1)
if [ "$verdict" != "$expected" ] || [ "$rc" != "$want_rc" ]; then
  echo "FAIL $name: expected $expected, got ${verdict:-none} (exit $rc): $(printf '%s' "$output" | tr '\n' '|')"
elif [ "$needle" != "-" ] && ! printf '%s\n' "$output" | grep -qF -- "$needle"; then
  echo "FAIL $name: output lacks '$needle': $(printf '%s' "$output" | tr '\n' '|')"
else
  echo "PASS $name"
fi
exit 0
