#!/bin/bash
# usage: check-span.sh A.ll FN_A B.ll FN_B CERT.fst
# Span mode: the functions take (ptr, i64 length); CERT.fst defines `cert`
# (PEquiv.Span.Thm.cert) with the cut points and their invariants. Runs the
# precompiled checker (build/span-checker, `make build/span-checker`).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
if [ -x "$ROOT/build/span-checker" ]; then
  CHECKER="$ROOT/build/span-checker"
elif [ -x "$ROOT/bin/span-checker" ]; then
  CHECKER="$ROOT/bin/span-checker"
else
  CHECKER="$ROOT/build/span-checker"
fi
if [ "$#" -lt 5 ]; then
  echo "usage: check-span.sh A.ll FN_A B.ll FN_B CERT.fst" >&2
  exit 4
fi
if [ ! -x "$CHECKER" ]; then
  echo "check-span: $CHECKER is missing; run make build/span-checker" >&2
  exit 4
fi
if [ -d "$ROOT/proof/fstar" ]; then
  stale="$(find "$ROOT/proof/fstar" -type f \( -name '*.fst' -o -name '*.fsti' \) -newer "$CHECKER" -print -quit)"
  if [ -z "$stale" ]; then
    stale="$(find "$ROOT/tools/span-driver.ml" "$ROOT/tools/lrat_trim.ml" "$ROOT/tools/cert_parse.ml" -type f -newer "$CHECKER" -print -quit)"
  fi
  if [ -n "$stale" ]; then
    echo "check-span: $CHECKER is older than $stale; run make build/span-checker" >&2
    exit 4
  fi
fi
# CaDiCaL's --unsat preset: on the 16-byte loop of span_is_pure_ascii it took
# 25 s instead of 41 s, and no longer on the satisfiable obligations of the
# mutants (2026-12-10).
SOLVER="${PEQUIV_SOLVER:-cadical --unsat}"
# CaDiCaL 3 prints only part of the model unless asked for every literal (--modelalllits), and
# the witness of a NotEqual verdict is read from that model (test/fixtures/witness-model.ll).
solver_cmd=${SOLVER%% *}
if [ "$(basename "$solver_cmd")" = cadical ]; then
  cadical_bin="$(command -v "$solver_cmd" 2>/dev/null || true)"
  all_lits=""
  if [ -n "$cadical_bin" ]; then
    cad_cache="$ROOT/build/.cadical-alllits"
    if [ -f "$cad_cache" ] && [ "$cad_cache" -nt "$cadical_bin" ]; then
      cached="$(<"$cad_cache")"
      if [ "${cached%%|*}" = "$cadical_bin" ]; then
        all_lits="${cached#*|}"
      else
        if "$cadical_bin" --help 2>/dev/null | grep -q -- --modelalllits; then all_lits=" --modelalllits=true"; fi
        if [ -d "$ROOT/build" ]; then printf '%s|%s' "$cadical_bin" "$all_lits" > "$cad_cache.tmp.$$" 2>/dev/null && mv -f "$cad_cache.tmp.$$" "$cad_cache" 2>/dev/null || rm -f "$cad_cache.tmp.$$"; fi
      fi
    else
      if "$cadical_bin" --help 2>/dev/null | grep -q -- --modelalllits; then all_lits=" --modelalllits=true"; fi
      if [ -d "$ROOT/build" ]; then printf '%s|%s' "$cadical_bin" "$all_lits" > "$cad_cache.tmp.$$" 2>/dev/null && mv -f "$cad_cache.tmp.$$" "$cad_cache" 2>/dev/null || rm -f "$cad_cache.tmp.$$"; fi
    fi
  fi
  SOLVER="$SOLVER$all_lits"
fi
work="$(mktemp -d "${TMPDIR:-/tmp}/pequiv-span.XXXXXX")"
# /bin/bash 3.2 exits 0 when `set -eu` stops at an unset variable and an EXIT trap runs, and
# status 0 means Equal here; so the trap turns a status 0 without a verdict into 4.
trap 'st=$?; rm -rf "$work"; if [ "$st" = 0 ] && [ "${finished:-}" != 1 ]; then echo "check-span.sh: stopped before a verdict" >&2; st=4; fi; exit "$st"' EXIT
# The translator refuses IR outside the accepted subset; that is a verdict too.
if [ -x "$ROOT/build/pequiv" ]; then
  PEQUIV_BIN="$ROOT/build/pequiv"
elif [ -x "$ROOT/bin/pequiv" ]; then
  PEQUIV_BIN="$ROOT/bin/pequiv"
else
  PEQUIV_BIN="$ROOT/build/pequiv"
fi
set +e
"$PEQUIV_BIN" pair-tokens --a "$1" "$2" --b "$3" "$4" \
  --out-a "$work/a.tokens" --out-b "$work/b.tokens" 2> "$work/pair.err"
trc=$?
set -e
if [ "$trc" -ne 0 ]; then
  echo "verdict: Refused ($(head -n 1 "$work/pair.err" | tr -cd '[:print:]'))"
  finished=1
  exit 3
fi
cp -- "$5" "$work/cert.fst"
limit="${PEQUIV_TIME_LIMIT:-300}"
rc=0
perl "$ROOT/tools/run-limited.pl" "$limit" "$CHECKER" "$work" "$SOLVER" "$work/a.tokens" "$work/b.tokens" "$work/cert.fst" || rc=$?
if [ "$rc" = 142 ]; then echo "verdict: Unknown (no answer within ${limit}s)"; rc=2; fi
finished=1
exit "$rc"
