#!/bin/bash
# The verdict scripts stop with a non-zero status when they stop early. Under macOS's /bin/bash 3.2,
# a script with `set -eu` and an EXIT trap that refers to an unset variable used to exit 0, which
# check-pair.sh and pequiv-check report as Equal. Each script is copied next to itself with a
# reference to an unset variable right after its trap, and run on a pair that is equal.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
fail=0
probe() { # SCRIPT ARGS...
  local script="$1" copy
  shift
  copy="$(dirname "$ROOT/$script")/.abort-probe-$$-$(basename "$script")"
  perl -pe 'print STDOUT $_ and $_ = ": \"\$PEQUIV_UNSET_PROBE\"\n" if /^trap .* EXIT$/' "$ROOT/$script" > "$copy"
  chmod +x "$copy"
  if ! grep -q PEQUIV_UNSET_PROBE "$copy"; then
    echo "FAIL $script: no EXIT trap line to probe after"; fail=$((fail + 1)); rm -f "$copy"; return
  fi
  local rc=0 out
  out="$(env -u PEQUIV_UNSET_PROBE /bin/bash "$copy" "$@" 2>&1)" || rc=$?
  rm -f "$copy"
  if ! printf '%s' "$out" | grep -q 'PEQUIV_UNSET_PROBE: unbound variable'; then
    echo "FAIL $script: the run did not reach the probe: $(printf '%s' "$out" | tail -n 1)"; fail=$((fail + 1))
  elif [ "$rc" = 0 ]; then
    echo "FAIL $script: stopped at an unset variable with status 0"; fail=$((fail + 1))
  else
    echo "PASS $script: stopped at an unset variable with status $rc"
  fi
}
B="$ROOT/test/fixtures/basic.ll"
C="$ROOT/test/fixtures/crc.ll"
is_fresh() { # CHECKER EXTRA_SRCS...
  local chk="$1"
  shift
  [ -x "$chk" ] || return 1
  if [ -d "$ROOT/proof/fstar" ]; then
    local stale
    stale="$(find "$ROOT/proof/fstar" -type f \( -name '*.fst' -o -name '*.fsti' \) -newer "$chk" -print -quit)"
    [ -z "$stale" ] || return 1
    stale="$(find "$@" -type f -newer "$chk" -print -quit)"
    [ -z "$stale" ] || return 1
  fi
  return 0
}
if is_fresh "$ROOT/build/pair-checker" "$ROOT/tools/driver.ml" "$ROOT/tools/lrat_trim.ml"; then
  probe tools/check-pair.sh "$C" arm_cb_byte "$C" x86_byte 0 4000
elif [ "${PEQUIV_REQUIRE_CHECKER:-0}" = 1 ]; then
  echo "FAIL tools/check-pair.sh: build/pair-checker is missing or stale"
  fail=$((fail + 1))
else
  echo "SKIP tools/check-pair.sh (build/pair-checker not built or stale)"
fi
probe scripts/pequiv-check --a "$B" ret_five --b "$B" ret_five --bytes 16
if is_fresh "$ROOT/build/span-checker" "$ROOT/tools/span-driver.ml" "$ROOT/tools/lrat_trim.ml" "$ROOT/tools/cert_parse.ml"; then
  probe tools/check-span.sh "$C" arm_cb_byte "$C" x86_byte "$ROOT/test/fixtures/crc.ll"
elif [ "${PEQUIV_REQUIRE_CHECKER:-0}" = 1 ]; then
  echo "FAIL tools/check-span.sh: build/span-checker is missing or stale"
  fail=$((fail + 1))
else
  echo "SKIP tools/check-span.sh (build/span-checker not built or stale)"
fi
[ "$fail" = 0 ]
