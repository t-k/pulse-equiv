#!/bin/bash
# usage: check-pair.sh A.ll FN_A B.ll FN_B BYTES FUEL
# Builds a native checker for one pair from the verified F* development and runs it.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
FSTAR_HOME="${FSTAR_HOME:-$HOME/.local/share/toolchains/fstar/current}"
SOLVER="${PEQUIV_SOLVER:-cadical}"
# CaDiCaL 3 prints only part of the model unless asked for every literal (--modelalllits), and
# the witness of a NotEqual verdict is read from that model (test/fixtures/witness-model.ll).
solver_cmd=${SOLVER%% *}
if [ "$(basename "$solver_cmd")" = cadical ] && "$solver_cmd" --help 2>/dev/null | grep -q -- --modelalllits; then
  SOLVER="$SOLVER --modelalllits=true"
fi
work="$(mktemp -d "${TMPDIR:-/tmp}/pequiv-pair.XXXXXX")"
trap 'rm -rf "$work"' EXIT
# The module name carries a digest of the inputs, so a checked file or an
# extraction left over from another pair can never be taken for this one.
tag="$(cat "$1" "$3" | shasum -a 256 | cut -c1-16)$(printf '%s|%s|%s|%s' "$2" "$4" "$5" "$6" | shasum -a 256 | cut -c1-8)"
mod="Pair$tag"
# The translator refuses IR outside the accepted subset; that is a verdict too.
translate() { # FILE FN OUT SIDE
  if ! "$ROOT/build/pequiv" fstar --fn "$1" "$2" > "$3" 2> "$3.err"; then
    echo "verdict: Refused (side $4: $(head -n 1 "$3.err" | tr -cd '[:print:]'))"
    exit 3
  fi
}
translate "$1" "$2" "$work/fa.txt" A
translate "$3" "$4" "$work/fb.txt" B
{
  echo "module $mod"
  echo "open PEquiv.IR"
  echo "let fa : func ="; cat "$work/fa.txt"
  echo "let fb : func ="; cat "$work/fb.txt"
  echo "let problem (u:unit) = PEquiv.Verdict.problem $5 fa fb $6"
  echo "let check (proof:list PEquiv.Lrat.step) : bool = PEquiv.Verdict.check $5 fa fb $6 proof"
  echo "let refute (m:list nat) (args:list PEquiv.Sem.value) (oa ob:list nat) : bool = PEquiv.Refute.refutes $5 fa fb $6 m args oa ob"
  echo "let params (u:unit) = fa.params"
  echo "let bytes : nat = $5"
} > "$work/$mod.fst"
cp "$ROOT/tools/driver.ml" "$ROOT/tools/lrat_trim.ml" "$work/"
cd "$work"
# The pair's own checked file goes to a private directory: runs in parallel
# would otherwise overwrite each other's Kern.fst.checked.
mkdir cache
"$FSTAR_HOME/bin/fstar.exe" --include "$ROOT/proof/fstar" --include "$ROOT/build/fstar-cache" --cache_dir cache \
  --already_cached 'PEquiv' --cache_checked_modules "$mod.fst" > fstar.log 2>&1 || { cat fstar.log; exit 4; }
"$FSTAR_HOME/bin/fstar.exe" --include "$ROOT/proof/fstar" --include "$ROOT/build/fstar-cache" --cache_dir cache \
  --codegen OCaml --custard_entry "$mod.problem" --custard_entry "$mod.check" --custard_entry "$mod.refute" --custard_entry "$mod.params" --custard_entry "$mod.bytes" -o Kern.ml "$mod.fst" > extract.log 2>&1 || { cat extract.log; exit 4; }
grep -q "pair${tag}_check" Kern.ml || { echo "check-pair: the extraction does not contain this pair"; exit 4; }
sed -i.bak -e "s/pair${tag}_problem/problem/g; s/pair${tag}_check/check/g; s/pair${tag}_refute/refute/g; s/pair${tag}_params/params/g; s/pair${tag}_bytes/bytes/g; s/pEquiv_Lrat_step/step/g" Kern.ml
PATH="/usr/bin:$PATH" OCAMLPATH="$FSTAR_HOME/lib" opam exec --switch pequiv -- \
  ocamlfind ocamlopt -O3 -w -a -package fstar.lib,unix -linkpkg Kern.ml lrat_trim.ml driver.ml -o checker > build.log 2>&1 || { cat build.log; exit 4; }
# A run that exceeds the limit proves nothing: report it as Unknown.
limit="${PEQUIV_TIME_LIMIT:-300}"
rc=0
perl -e 'alarm shift; exec @ARGV' "$limit" ./checker "$work" "$SOLVER" || rc=$?
if [ "$rc" = 142 ]; then echo "verdict: Unknown (no answer within ${limit}s)"; rc=2; fi
exit "$rc"
