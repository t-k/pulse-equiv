#!/bin/bash
# Span mode on pulsetok's span_is_pure_ascii. The cases come from the PICT
# table test/span/span.cases.tsv (model span.pict, required rows
# span.seed.tsv): build pair x edit of the SIMD source x edit of the
# certificate x honest or lying solver. An unedited pair with an honest
# solver must come out "Equal (checked, every length)"; with a lying solver
# the proofs must be rejected; any edit must keep it from coming out Equal.
# Needs ../pulsetok (or PULSETOK_DIR) and the F* checked files from
# `make verify-fstar`.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
P="${PULSETOK_DIR:-$ROOT/../pulsetok}/native"
JOBS="${TEST_JOBS:-8}"
C="$ROOT/test/span"
src="$P/src/ptok_unorm.c"
[ -f "$src" ] || { echo "SKIP span-checked: $src not found"; exit 0; }
work="$ROOT/build/span"
mkdir -p "$work"
out="$(mktemp -d "${TMPDIR:-/tmp}/pequiv-span-checked.XXXXXX")"
trap 'rm -rf "$out"' EXIT
arm=arm64-apple-macos14
x86=x86_64-apple-macos14
inc=(--include-dir "$P/runtime" --include-dir "$P/include" --include-dir "$P/generated" --include-dir "$P/src")
emit() { # SOURCE TARGET OUT [MACRO]
  local def=()
  [ -n "${4:-}" ] && def=(--define "$4")
  "$ROOT/scripts/emit-span-ir.sh" --source "$1" --fn span_is_pure_ascii --target "$2" ${def[@]+"${def[@]}"} "${inc[@]}" -o "$3"
}
emit "$src" $arm "$work/neon.ll"
emit "$src" $arm "$work/scalar.ll" PTOK_SCALAR_SCANS
emit "$src" $x86 "$work/sse2.ll"
emit "$src" $x86 "$work/scalar-x86.ll" PTOK_SCALAR_SCANS
# The index loop against the pointer loop (live pointer registers, icmp on pointers).
pc="$C/ascii-ptr.c"
for f in ascii_index ascii_ptr ascii_ptr_short; do
  "$ROOT/scripts/emit-span-ir.sh" --source "$pc" --fn "$f" --target $arm -o "$work/$f.ll"
done
grep -q 'phi ptr' "$work/ascii_ptr.ll" && grep -q 'icmp ne ptr' "$work/ascii_ptr.ll" || { echo "FAIL: ascii_ptr has no pointer loop"; exit 1; }
grep -q '<16 x i8>' "$work/neon.ll" && grep -q '<16 x i8>' "$work/sse2.ll" || { echo "FAIL: a SIMD build has no vector code"; exit 1; }
if grep -q ' x i8>' "$work/scalar.ll" "$work/scalar-x86.ll"; then echo "FAIL: a scalar build contains vector code"; exit 1; fi

# The edits, as perl substitutions; each must change its input.
src_edit() {
  case "$1" in
    stride15) echo 's/pos \+= 16U;/pos += 15U;/' ;;
    stride32) echo 's/pos \+= 16U;/pos += 32U;/' ;;
    block-result) echo 's/ptok_simd_first_non_ascii16\(text \+ pos\) != 16U/ptok_simd_first_non_ascii16(text + pos) != 15U/' ;;
    tail-threshold) echo 's/if \(text\[pos\] >= 0x80U\)/if (text[pos] > 0x80U)/' ;;
    tail-skip-last) echo 's/while \(pos < len\) \{/while (pos + 1U < len) {/' ;;
    *) return 1 ;;
  esac
}
cert_edit() { # PAIR EDIT
  case "$1/$2" in
    neon/rank-up) echo 's/rank_reg = 10;/rank_reg = 2;/' ;;
    sse2/rank-up) echo 's/inv_reg = 8; rank_reg = 5;/inv_reg = 8; rank_reg = 1;/' ;;
    */width15) echo 's/width = 16;/width = 15;/' ;;
    neon/no-bound) echo 's/\(OReg 8\) \(OReg 9\)/(OReg 8) (OInt 1)/' ;;
    sse2/no-bound) echo 's/IBin 7 And fl0 \(TInt 1\) \(OReg 3\) \(OReg 4\)/IBin 7 And fl0 (TInt 1) (OReg 3) (OInt 1)/' ;;
    *) return 1 ;;
  esac
}
edited() { # IN OUT SUBSTITUTION
  perl -0pe "$3" "$1" > "$2"
  if cmp -s "$1" "$2"; then echo "FAIL: '$3' did not change $1"; exit 1; fi
}

list="$out/list.tsv"
: > "$list"
row=0
while IFS=$'\t' read -r pair sedit cedit solver; do
  row=$((row + 1))
  [ "$row" = 1 ] && continue   # header
  case "$pair" in
    neon) target=$arm; a="$work/neon.ll"; b="$work/scalar.ll"; cert="$C/ascii-neon-scalar.cert.fst" ;;
    sse2) target=$x86; a="$work/sse2.ll"; b="$work/scalar-x86.ll"; cert="$C/ascii-sse2-scalarx86.cert.fst" ;;
    *) echo "FAIL: unknown pair $pair"; exit 1 ;;
  esac
  if [ "$sedit" != none ]; then
    dir="$work/src-$sedit"
    mkdir -p "$dir"
    [ -f "$dir/ptok_unorm.c" ] || edited "$src" "$dir/ptok_unorm.c" "$(src_edit "$sedit")"
    [ -f "$dir/$pair.ll" ] || emit "$dir/ptok_unorm.c" "$target" "$dir/$pair.ll"
    a="$dir/$pair.ll"
  fi
  if [ "$cedit" != none ]; then
    c2="$work/cert-$pair-$cedit.fst"
    edited "$cert" "$c2" "$(cert_edit "$pair" "$cedit")"
    cert="$c2"
  fi
  # Any edit must keep the pair from coming out Equal. Some edits end in
  # Refused: on arm64 stride15 makes clang divide by 15 (urem), which the
  # translator refuses, and edits that renumber blocks no longer match the
  # certificate.
  if [ "$sedit/$cedit" = none/none ]; then
    if [ "$solver" = honest ]; then want="Equal (checked, every length)"; else want="Unknown (a proof was rejected)"; fi
  else want="!Equal"; fi
  printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$pair src=$sedit cert=$cedit solver=$solver" "$want" "$a" "$b" "$cert" "$solver" >> "$list"
done < "$C/span.cases.tsv"

# Pointer loop cases (not combinatorial: one pair, so they are listed).
pcert="$C/ascii-index-ptr.cert.fst"
pa="$work/ascii_index.ll"
pb="$work/ascii_ptr.ll"
edited "$pb" "$work/ascii_ptr-zero.ll" 's/icmp sgt i8 (%\d+), -1/icmp sgt i8 $1, 0/'
edited "$pb" "$work/ascii_ptr-stride2.ll" 's/(getelementptr inbounds nuw i8, ptr %\d+), i64 1\n/$1, i64 2\n/'
edited "$pcert" "$work/cert-ptr-no-end.fst" 's/IBin 9 And fl0 \(TInt 1\) \(OReg 6\) \(OReg 7\)/IBin 9 And fl0 (TInt 1) (OInt 1) (OReg 7)/'
edited "$pcert" "$work/cert-ptr-no-offset.fst" 's/IBin 9 And fl0 \(TInt 1\) \(OReg 6\) \(OReg 7\)/IBin 9 And fl0 (TInt 1) (OReg 6) (OInt 1)/'
for c in \
  "ptr src=none cert=none solver=honest|Equal (checked, every length)|$pb|$pcert|honest" \
  "ptr src=none cert=none solver=lying|Unknown (a proof was rejected)|$pb|$pcert|lying" \
  "ptr src=zero-byte cert=none solver=honest|!Equal|$work/ascii_ptr-zero.ll|$pcert|honest" \
  "ptr src=stride2 cert=none solver=honest|!Equal|$work/ascii_ptr-stride2.ll|$pcert|honest" \
  "ptr src=stop-early cert=none solver=honest|!Equal|$work/ascii_ptr_short.ll|$pcert|honest" \
  "ptr src=none cert=no-end solver=honest|!Equal|$pb|$work/cert-ptr-no-end.fst|honest" \
  "ptr src=none cert=no-offset solver=honest|!Equal|$pb|$work/cert-ptr-no-offset.fst|honest"; do
  IFS='|' read -r name want b cert solver <<< "$c"
  printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$name" "$want" "$pa" "$b" "$cert" "$solver" >> "$list"
done

run_one() {
  local n="$1" name want a b cert solver
  IFS=$'\t' read -r name want a b cert solver < <(sed -n "${n}p" "$list")
  # The honest solver is check-span.sh's default.
  local env=()
  [ "$solver" = lying ] && env=(PEQUIV_SOLVER="$ROOT/test/fake-solver-unsat.sh")
  env ${env[@]+"${env[@]}"} PEQUIV_TIME_LIMIT="${PEQUIV_TIME_LIMIT:-900}" \
    "$ROOT/tools/check-span.sh" "$a" pequiv_entry "$b" pequiv_entry "$cert" > "$out/$n.log" 2>&1
  echo "exit status $?" >> "$out/$n.log"
  local got ok=0
  got="$(grep '^verdict:' "$out/$n.log" | sed 's/^verdict: //')"
  case "$want" in
    "!Equal") case "$got" in Equal*|"") ;; *) ok=1 ;; esac ;;
    *) case "$got" in "$want"*) ok=1 ;; esac ;;
  esac
  if [ "$ok" = 1 ]; then echo "ok   $name: $got" > "$out/$n.res"
  else { echo "FAIL $name: want $want, got ${got:-none}"; sed 's/^/    /' "$out/$n.log"; } > "$out/$n.res"; fi
}

total=$(wc -l < "$list" | tr -d ' ')
for n in $(seq 1 "$total"); do
  run_one "$n" &
  while [ "$(jobs -rp | wc -l | tr -d ' ')" -ge "$JOBS" ]; do sleep 1; done
done
wait
failed=0
for n in $(seq 1 "$total"); do
  if [ -f "$out/$n.res" ]; then cat "$out/$n.res"; grep -q '^FAIL' "$out/$n.res" && failed=$((failed + 1))
  else echo "FAIL case $n: no result"; failed=$((failed + 1)); fi
done
echo "span-checked: $total cases, $failed failed"
[ "$failed" -eq 0 ]
