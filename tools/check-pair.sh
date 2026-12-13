#!/bin/bash
# usage: check-pair.sh A.ll FN_A B.ll FN_B BYTES FUEL [--out-param K --out-bytes M [--out-init poison|zero]]
# Translates both functions to number lists (`pequiv tokens`) and runs the checker compiled from
# the verified F* development (build/pair-checker, `make build/pair-checker`) on them.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
CHECKER="$ROOT/build/pair-checker"
if [ -x "$ROOT/build/pequiv" ]; then
  PEQUIV_BIN="$ROOT/build/pequiv"
elif [ -x "$ROOT/bin/pequiv" ]; then
  PEQUIV_BIN="$ROOT/bin/pequiv"
else
  PEQUIV_BIN="$ROOT/build/pequiv"
fi
if [ "$#" -lt 6 ]; then
  echo "usage: check-pair.sh A.ll FN_A B.ll FN_B BYTES FUEL [--out-param K --out-bytes M [--out-init poison|zero]]" >&2
  exit 4
fi
A_LL="$1"; FN_A="$2"; B_LL="$3"; FN_B="$4"; BYTES="$5"; FUEL="$6"
shift 6
OUT_FLAGS=()
OUT_INIT="poison"
while [ "$#" -gt 0 ]; do
  case "$1" in
    --out-param|--out-bytes)
      if [ "$#" -lt 2 ]; then
        echo "check-pair: $1 requires a value" >&2
        exit 4
      fi
      OUT_FLAGS+=("$1" "$2")
      shift 2
      ;;
    --out-init)
      if [ "$#" -lt 2 ]; then
        echo "check-pair: --out-init requires 'poison', 'zero', or 'symbolic'" >&2
        exit 4
      fi
      OUT_INIT="$2"
      OUT_FLAGS+=("$1" "$2")
      shift 2
      ;;
    *)
      echo "check-pair: unknown option '$1' (only --out-param, --out-bytes, --out-init are allowed)" >&2
      exit 4
      ;;
  esac
done
for n in "$BYTES" "$FUEL"; do
  case "$n" in
    '' | *[!0-9]*) echo "check-pair: BYTES and FUEL must be numbers" >&2; exit 4 ;;
  esac
done
if [ ! -x "$CHECKER" ]; then
  echo "check-pair: $CHECKER is missing; run make build/pair-checker" >&2
  exit 4
fi
# A checker older than a proof module or the driver is not the one they describe.
stale="$(find "$ROOT/proof/fstar" "$ROOT/tools/driver.ml" "$ROOT/tools/lrat_trim.ml" -newer "$CHECKER" -print | head -n 1)"
if [ -n "$stale" ]; then
  echo "check-pair: $CHECKER is older than $stale; run make build/pair-checker" >&2
  exit 4
fi
# CaDiCaL 3 prints only part of the model unless asked for every literal (--modelalllits), and
# the witness of a NotEqual verdict is read from that model (test/fixtures/witness-model.ll).
all_lits=""
if cadical --help 2>/dev/null | grep -q -- --modelalllits; then all_lits=" --modelalllits=true"; fi
if [ -n "${PEQUIV_SOLVER:-}" ]; then
  SOLVER="$PEQUIV_SOLVER"
  solver_cmd=${SOLVER%% *}
  if [ "$(basename "$solver_cmd")" = cadical ]; then SOLVER="$SOLVER$all_lits"; fi
else
  # CaDiCaL's default configuration, joined by its --unsat configuration when it has not answered
  # after PEQUIV_PORTFOLIO_DELAY seconds (tools/solver-portfolio.pl).
  delay="${PEQUIV_PORTFOLIO_DELAY:-60}"
  case "$delay" in ''|*[!0-9]*) echo "check-pair: PEQUIV_PORTFOLIO_DELAY must be a number of seconds" >&2; exit 4 ;; esac
  SOLVER="$ROOT/tools/solver-portfolio.pl $delay 'cadical$all_lits' 'cadical --unsat$all_lits' --"
fi
work="$(mktemp -d "${TMPDIR:-/tmp}/pequiv-pair.XXXXXX")"
# /bin/bash 3.2 exits 0 when `set -eu` stops at an unset variable and an EXIT trap runs, and
# status 0 means Equal here; so the trap turns a status 0 without a verdict into 4.
trap 'st=$?; rm -rf "$work"; if [ "$st" = 0 ] && [ "${finished:-}" != 1 ]; then echo "check-pair.sh: stopped before a verdict" >&2; st=4; fi; exit "$st"' EXIT
# The translator refuses IR outside the accepted subset; that is a verdict too.
translate() { # FILE FN OUT SIDE
  if ! "$PEQUIV_BIN" tokens --fn "$1" "$2" ${OUT_FLAGS[@]+"${OUT_FLAGS[@]}"} > "$3" 2> "$3.err"; then
    echo "verdict: Refused (side $4: $(head -n 1 "$3.err" | tr -cd '[:print:]'))"
    exit 3
  fi
  if ! "$PEQUIV_BIN" sig --fn "$1" "$2" ${OUT_FLAGS[@]+"${OUT_FLAGS[@]}"} > "$3.sig" 2> "$3.err"; then
    echo "verdict: Refused (side $4: $(head -n 1 "$3.err" | tr -cd '[:print:]'))"
    exit 3
  fi
}
# Snapshot inputs once so tokens and signature always come from the exact same bytes.
cp -- "$A_LL" "$work/a.ll"
cp -- "$B_LL" "$work/b.ll"
translate "$work/a.ll" "$FN_A" "$work/a.tokens" A
translate "$work/b.ll" "$FN_B" "$work/b.tokens" B
SIG_A="$(cat "$work/a.tokens.sig")"
SIG_B="$(cat "$work/b.tokens.sig")"
if [ "$SIG_A" != "$SIG_B" ]; then
  echo "verdict: Refused (signature mismatch: $SIG_A vs $SIG_B)"
  finished=1
  exit 3
fi
if [ "${#OUT_FLAGS[@]}" -gt 0 ]; then
  echo "contract: shared input buffer ($BYTES bytes, 16-byte aligned); disjoint output buffer, 16-byte aligned base, init=$OUT_INIT (${OUT_FLAGS[*]})"
else
  echo "contract: shared input buffer ($BYTES bytes, 16-byte aligned)"
fi
# A run that exceeds the limit proves nothing: report it as Unknown.
limit="${PEQUIV_TIME_LIMIT:-300}"
rc=0
perl "$ROOT/tools/run-limited.pl" "$limit" "$CHECKER" "$work" "$SOLVER" "$BYTES" "$FUEL" "$work/a.tokens" "$work/b.tokens" || rc=$?
if [ "$rc" = 142 ]; then echo "verdict: Unknown (no answer within ${limit}s)"; rc=2; fi
finished=1
exit "$rc"
