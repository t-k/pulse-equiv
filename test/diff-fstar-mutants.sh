#!/usr/bin/env bash
# Run the differential check against mutated copies of the F* semantics (about 100 s each).
# Every mutant except "phi" must report mismatching functions: on acyclic control flow a phi
# cannot read another phi of its own block, so that one is caught by PEquiv.Sem.Test instead.
set -u
cd "$(dirname "$0")/.."
S=$(mktemp -d); trap 'rm -rf "$S"' EXIT
F=${FSTAR:-$HOME/.local/share/toolchains/fstar/current/bin/fstar.exe}
run() {
  name=$1; from=$2; to=$3
  d=$S/mut-$name; rm -rf "$d"; mkdir -p "$d/cache"
  cp proof/fstar/PEquiv.IR.fst proof/fstar/PEquiv.Equiv.fst "$d/"
  FROM="$from" TO="$to" python3 -c '
import os,sys
s=open("proof/fstar/PEquiv.Sem.fst").read()
a=os.environ["FROM"]; b=os.environ["TO"]
assert s.count(a)==1, a
open(sys.argv[1],"w").write(s.replace(a,b))' "$d/PEquiv.Sem.fst" || { echo "$name: PATTERN ERROR"; return; }
  for m in IR Sem; do $F --include "$d" --cache_dir "$d/cache" --cache_checked_modules "$d/PEquiv.$m.fst" >/dev/null 2>&1 || { echo "$name: mutant does not typecheck"; return; }; done
  out=$(PEQUIV_PROOF_DIR="$d" PEQUIV_FSTAR_CACHE="$d/cache" python3 test/diff-fstar.py 2>&1 | tail -1)
  echo "$name: $out"
  rm -rf "$d"
}
run ashr 'else Some (wrap w (sa / pow2 b))' 'else Some ((a % pow2 w) / pow2 b)'
run slt '| Sgt -> sa > sb | Sge -> sa >= sb | Slt -> sa < sb' '| Sgt -> sa > sb | Sge -> sa >= sb | Slt -> a < b'
run select 'if c % 2 = 1 then x else y' 'if c % 2 = 1 then y else x'
run cttzpoison '(a % pow2 w = 0 && zero_is_poison) || not' 'not'
run addnuw '(fl.nuw && a + b >= pow2 w) || (fl.nsw && not (in_srange w (sa + sb)))' '(fl.nsw && not (in_srange w (sa + sb)))'
run retrange 'if in_range w f.ret_range x then Ret (VInt (Some x)) else Ret (VInt None)' 'Ret (VInt (Some x))'
run phi 'let? v = eval_operand old p.phi_ty o in' 'let? v = eval_operand acc p.phi_ty o in'
run brpoison '| Ok (VInt None) -> UB      (* branching on poison *)' '| Ok (VInt None) -> Stuck'
run smin-unsigned '| SMin -> Some (if sa <= sb then wrap w a else wrap w b)' '| SMin -> Some (if wrap w a <= wrap w b then wrap w a else wrap w b)'
run usubsat-wraps '| USubSat -> Some (if wrap w a < wrap w b then 0 else wrap w a - wrap w b)' '| USubSat -> Some (wrap w (a - b))'
run ssat-min '  else if v < - (pow2 (w - 1)) then pow2 (w - 1)' '  else if v < - (pow2 (w - 1)) then pow2 (w - 1) + 1'
