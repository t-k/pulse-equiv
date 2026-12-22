#!/bin/bash
# usage: check-pair.sh A.ll FN_A B.ll FN_B BYTES FUEL [--out-param K --out-bytes M [--out-init poison|zero]]
# Translates both functions to number lists (`pequiv tokens`) and runs the checker compiled from
# the verified F* development (build/pair-checker, `make build/pair-checker`) on them.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
if [ -x "$ROOT/build/pair-checker" ]; then
  CHECKER="$ROOT/build/pair-checker"
elif [ -x "$ROOT/bin/pair-checker" ]; then
  CHECKER="$ROOT/bin/pair-checker"
else
  CHECKER="$ROOT/build/pair-checker"
fi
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
if [ -d "$ROOT/proof/fstar" ]; then
  stale="$(find "$ROOT/proof/fstar" -type f \( -name '*.fst' -o -name '*.fsti' \) -newer "$CHECKER" -print -quit)"
  if [ -z "$stale" ]; then
    stale="$(find "$ROOT/tools/driver.ml" "$ROOT/tools/lrat_trim.ml" -type f -newer "$CHECKER" -print -quit)"
  fi
  if [ -n "$stale" ]; then
    echo "check-pair: $CHECKER is older than $stale; run make build/pair-checker" >&2
    exit 4
  fi
fi
# CaDiCaL 3 prints only part of the model unless asked for every literal (--modelalllits), and
# the witness of a NotEqual verdict is read from that model (test/fixtures/witness-model.ll).
probe_cadical_alllits() {
  local bin="$1" cache="$ROOT/build/.cadical-alllits" cached="" flag=""
  [ -n "$bin" ] || return 0
  if [ -f "$cache" ] && [ "$cache" -nt "$bin" ]; then
    cached="$(<"$cache")"
    if [ "${cached%%|*}" = "$bin" ]; then
      printf '%s' "${cached#*|}"
      return 0
    fi
  fi
  if "$bin" --help 2>/dev/null | grep -q -- --modelalllits; then flag=" --modelalllits=true"; fi
  if [ -d "$ROOT/build" ]; then
    printf '%s|%s' "$bin" "$flag" > "$cache.tmp.$$" 2>/dev/null && mv -f "$cache.tmp.$$" "$cache" 2>/dev/null || rm -f "$cache.tmp.$$"
  fi
  printf '%s' "$flag"
}
all_lits=""
if [ -n "${PEQUIV_SOLVER:-}" ]; then
  SOLVER="$PEQUIV_SOLVER"
  solver_cmd=${SOLVER%% *}
  if [ "$(basename "$solver_cmd")" = cadical ]; then
    cadical_bin="$(command -v "$solver_cmd" 2>/dev/null || true)"
    all_lits="$(probe_cadical_alllits "$cadical_bin")"
    SOLVER="$SOLVER$all_lits"
  fi
else
  cadical_bin="$(command -v cadical 2>/dev/null || true)"
  all_lits="$(probe_cadical_alllits "$cadical_bin")"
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
# Translate both functions and verify signature match in a single pequiv invocation
# (each file is read once into memory, avoiding TOCTOU and extra subprocesses).
set +e
"$PEQUIV_BIN" pair-tokens --a "$A_LL" "$FN_A" --b "$B_LL" "$FN_B" \
  --out-a "$work/a.tokens" --out-b "$work/b.tokens" \
  ${OUT_FLAGS[@]+"${OUT_FLAGS[@]}"} 2> "$work/pair.err"
trc=$?
set -e
if [ "$trc" -ne 0 ]; then
  echo "verdict: Refused ($(head -n 1 "$work/pair.err" | tr -cd '[:print:]'))"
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
