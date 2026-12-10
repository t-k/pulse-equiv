#!/usr/bin/env bash
# Completeness check of span mode, for mutation testing of the F* checker.
#
# The soundness theorem kills every mutant that makes the checker accept more.
# A mutant that makes it accept less (refuse a certificate, drop an
# obligation's clauses) still verifies; this script kills it by checking that
# the certified pairs are still Equal: the two builds of span_is_pure_ascii,
# and an index loop against a pointer loop (live pointer registers).
#
# usage: test/span-complete.sh
#   SPAN_IR_DIR    directory with neon.ll, scalar.ll, sse2.ll, scalar-x86.ll,
#                  ascii_index.ll, ascii_ptr.ll
#                  (default build/span, as test/span-checked.sh writes it)
#   BASE_CACHE     verified F* cache to start from when build/fstar-cache is
#                  missing (mutation tools copy the source tree without build/)
# Exit 0 when every pair is Equal.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
IR="${SPAN_IR_DIR:-$ROOT/build/span}"
for f in neon scalar sse2 scalar-x86 ascii_index ascii_ptr; do
  [ -f "$IR/$f.ll" ] || { echo "span-complete: $IR/$f.ll is missing (run test/span-checked.sh once)" >&2; exit 1; }
done
if [ ! -d build/fstar-cache ] && [ -n "${BASE_CACHE:-}" ]; then
  mkdir -p build
  cp -c -R "$BASE_CACHE" build/fstar-cache 2>/dev/null || cp -R "$BASE_CACHE" build/fstar-cache
fi
# Re-verifies the edited module and the ones above it; a mutant that no longer
# verifies fails here. Every module is passed to F* in the Makefile's order:
# F* skips a module whose .checked file matches the digests of its sources,
# so staleness is decided by contents, not by modification times (which a
# copied tree does not keep in order). Passing only the top module is not
# enough: F* then rechecks a stale dependency without verifying it and does
# not write the top module's .checked file. The translator is built when the
# copy has no build/.
mkdir -p build
make -s build/pequiv > build/span-complete-make.log 2>&1 || { tail -20 build/span-complete-make.log; exit 1; }
FSTAR="${FSTAR:-$HOME/.local/share/toolchains/fstar/current/bin/fstar.exe}"
: > build/span-complete-verify.log
for m in $(sed -n 's/^FSTAR_MODULES = //p' Makefile); do
  "$FSTAR" --include proof/fstar --cache_dir build/fstar-cache --cache_checked_modules \
    "proof/fstar/PEquiv.$m.fst" >> build/span-complete-verify.log 2>&1 || {
      echo "FAIL PEquiv.$m does not verify"; tail -20 build/span-complete-verify.log; exit 1; }
done
status=0
for pair in "neon scalar ascii-neon-scalar" "sse2 scalar-x86 ascii-sse2-scalarx86" "ascii_index ascii_ptr ascii-index-ptr"; do
  set -- $pair
  out="$(tools/check-span.sh "$IR/$1.ll" pequiv_entry "$IR/$2.ll" pequiv_entry "test/span/$3.cert.fst" 2>&1 || true)"
  verdict="$(printf '%s\n' "$out" | grep '^verdict:' | tail -1 || true)"
  if [ "$verdict" = "verdict: Equal (checked, every length)" ]; then
    echo "ok   $1 = $2"
  else
    echo "FAIL $1 = $2: ${verdict:-no verdict}"
    printf '%s\n' "$out" | tail -8
    status=1
  fi
done
exit $status
