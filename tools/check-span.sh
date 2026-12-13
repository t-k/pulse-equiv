#!/bin/bash
# usage: check-span.sh A.ll FN_A B.ll FN_B CERT.fst
# Span mode: the functions take (ptr, i64 length); CERT.fst defines `cert`
# (PEquiv.Span.Thm.cert) with the cut points and their invariants. Builds a
# native checker from the verified F* development and runs it.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
FSTAR_HOME="${FSTAR_HOME:-$HOME/.local/share/toolchains/fstar/current}"
# CaDiCaL's --unsat preset: on the 16-byte loop of span_is_pure_ascii it took
# 25 s instead of 41 s, and no longer on the satisfiable obligations of the
# mutants (2026-12-10).
SOLVER="${PEQUIV_SOLVER:-cadical --unsat}"
# CaDiCaL 3 prints only part of the model unless asked for every literal (--modelalllits), and
# the witness of a NotEqual verdict is read from that model (test/fixtures/witness-model.ll).
solver_cmd=${SOLVER%% *}
if [ "$(basename "$solver_cmd")" = cadical ] && "$solver_cmd" --help 2>/dev/null | grep -q -- --modelalllits; then
  SOLVER="$SOLVER --modelalllits=true"
fi
work="$(mktemp -d "${TMPDIR:-/tmp}/pequiv-span.XXXXXX")"
# /bin/bash 3.2 exits 0 when `set -eu` stops at an unset variable and an EXIT trap runs, and
# status 0 means Equal here; so the trap turns a status 0 without a verdict into 4.
trap 'st=$?; rm -rf "$work"; if [ "$st" = 0 ] && [ "${finished:-}" != 1 ]; then echo "check-span.sh: stopped before a verdict" >&2; st=4; fi; exit "$st"' EXIT
tag="$(cat "$1" "$3" "$5" | shasum -a 256 | cut -c1-16)$(printf '%s|%s' "$2" "$4" | shasum -a 256 | cut -c1-8)"
mod="Span$tag"
# The translator refuses IR outside the accepted subset; that is a verdict too.
if [ -x "$ROOT/build/pequiv" ]; then
  PEQUIV_BIN="$ROOT/build/pequiv"
elif [ -x "$ROOT/bin/pequiv" ]; then
  PEQUIV_BIN="$ROOT/bin/pequiv"
else
  PEQUIV_BIN="$ROOT/build/pequiv"
fi
translate() { # FILE FN OUT SIDE
  if ! "$PEQUIV_BIN" fstar --fn "$1" "$2" > "$3" 2> "$3.err"; then
    echo "verdict: Refused (side $4: $(head -n 1 "$3.err" | tr -cd '[:print:]'))"
    exit 3
  fi
  if ! "$PEQUIV_BIN" sig --fn "$1" "$2" > "$3.sig" 2> "$3.err"; then
    echo "verdict: Refused (side $4: $(head -n 1 "$3.err" | tr -cd '[:print:]'))"
    exit 3
  fi
}
cp -- "$1" "$work/a.ll"
cp -- "$3" "$work/b.ll"
translate "$work/a.ll" "$2" "$work/fa.txt" A
translate "$work/b.ll" "$4" "$work/fb.txt" B
SIG_A="$(cat "$work/fa.txt.sig")"
SIG_B="$(cat "$work/fb.txt.sig")"
if [ "$SIG_A" != "$SIG_B" ]; then
  echo "verdict: Refused (signature mismatch: $SIG_A vs $SIG_B)"
  finished=1
  exit 3
fi
{
  echo "module $mod"
  echo "open PEquiv.IR"
  echo "open PEquiv.Span.Inv"
  echo "let fa : func ="; cat "$work/fa.txt"
  echo "let fb : func ="; cat "$work/fb.txt"
  cat "$5"
  echo "let problems (u:unit) = PEquiv.Verdict.Span.problems fa fb cert"
  echo "let shape (u:unit) : list (nat & nat) = (0, cert.entry_width) :: FStar.List.Tot.map (fun (ct:cut) -> (PEquiv.Span.Obl.lives_len ct, ct.width)) cert.cuts"
  echo "let check (proofs:list (list PEquiv.Lrat.step)) : bool = PEquiv.Verdict.Span.check_span fa fb cert proofs"
} > "$work/$mod.fst"
cp "$ROOT/tools/span-driver.ml" "$ROOT/tools/lrat_trim.ml" "$work/"
cd "$work"
mkdir cache
"$FSTAR_HOME/bin/fstar.exe" --include "$ROOT/proof/fstar" --include "$ROOT/build/fstar-cache" --cache_dir cache \
  --already_cached 'PEquiv' --cache_checked_modules "$mod.fst" > fstar.log 2>&1 || { cat fstar.log; exit 4; }
"$FSTAR_HOME/bin/fstar.exe" --include "$ROOT/proof/fstar" --include "$ROOT/build/fstar-cache" --cache_dir cache \
  --codegen OCaml --custard_entry "$mod.problems" --custard_entry "$mod.shape" --custard_entry "$mod.check" -o Kern.ml "$mod.fst" > extract.log 2>&1 || { cat extract.log; exit 4; }
lower="$(printf '%s' "$mod" | sed 's/^S/s/')"
grep -q "${lower}_check" Kern.ml || { echo "check-span: the extraction does not contain this pair"; exit 4; }
sed -i.bak -e "s/${lower}_problems/problems/g; s/${lower}_shape/shape/g; s/${lower}_check/check/g; s/pEquiv_Lrat_step/step/g" Kern.ml
PATH="/usr/bin:$PATH" OCAMLPATH="$FSTAR_HOME/lib" opam exec --switch pequiv -- \
  ocamlfind ocamlopt -O3 -w -a -package fstar.lib,unix -linkpkg Kern.ml lrat_trim.ml span-driver.ml -o checker > build.log 2>&1 || { cat build.log; exit 4; }
limit="${PEQUIV_TIME_LIMIT:-300}"
rc=0
perl "$ROOT/tools/run-limited.pl" "$limit" ./checker "$work" "$SOLVER" || rc=$?
if [ "$rc" = 142 ]; then echo "verdict: Unknown (no answer within ${limit}s)"; rc=2; fi
finished=1
exit "$rc"
