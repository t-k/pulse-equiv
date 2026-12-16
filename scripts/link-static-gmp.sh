#!/bin/sh
# Wrapper for ocamlopt -cc that replaces -lgmp with static libgmp.a so release
# pair-checker / span-checker binaries run without a dynamic libgmp dependency.
set -eu
GMP_A="${PEQUIV_STATIC_GMP_A:-}"
if [ -z "$GMP_A" ]; then
  if [ "$(uname -s)" = "Darwin" ]; then
    for cand in /opt/homebrew/opt/gmp/lib/libgmp.a /usr/local/opt/gmp/lib/libgmp.a; do
      if [ -f "$cand" ]; then
        GMP_A="$cand"
        break
      fi
    done
  else
    GMP_A="$(${PEQUIV_LINK_CC:-cc} -print-file-name=libgmp.a 2>/dev/null || true)"
  fi
fi
if [ -z "$GMP_A" ] || [ ! -f "$GMP_A" ]; then
  echo "link-static-gmp: libgmp.a not found (set PEQUIV_STATIC_GMP_A)" >&2
  exit 1
fi
CC_BIN="${PEQUIV_LINK_CC:-cc}"
n=$#
for a in "$@"; do
  if [ "$a" = "-lgmp" ]; then
    set -- "$@" "$GMP_A"
  else
    set -- "$@" "$a"
  fi
done
shift "$n"
exec "$CC_BIN" "$@"
