#!/usr/bin/env bash
# Compile one function of a C header to LLVM IR through a thin wrapper, so the IR comes from
# the shipped source and not from a transcription.
#
#   emit-ir.sh --header FILE --fn NAME --target TRIPLE -o OUT.ll [--define MACRO]... [--include-dir DIR]...
#
# The function must have the shape `uint32_t NAME(const uint8_t *)`. The wrapper is emitted as
# @pequiv_entry. Auto-vectorization is off so a scalar reference stays scalar; explicit
# intrinsics are unaffected.
set -euo pipefail
cc=${PEQUIV_CC:-/usr/bin/clang}
header="" fn="" target="" out=""
flags=()
while [ $# -gt 0 ]; do
  case "$1" in
    --header) header=$2; shift 2 ;;
    --fn) fn=$2; shift 2 ;;
    --target) target=$2; shift 2 ;;
    -o) out=$2; shift 2 ;;
    --define) flags+=("-D$2"); shift 2 ;;
    --include-dir) flags+=("-I$2"); shift 2 ;;
    *) echo "emit-ir.sh: unknown argument $1" >&2; exit 2 ;;
  esac
done
[ -n "$header" ] && [ -n "$fn" ] && [ -n "$target" ] && [ -n "$out" ] || { echo "emit-ir.sh: missing argument" >&2; exit 2; }
case "$fn" in *[!A-Za-z0-9_]*) echo "emit-ir.sh: bad function name" >&2; exit 2 ;; esac

printf '#include <stdint.h>\n#include "%s"\nuint32_t pequiv_entry(const uint8_t *p) { return %s(p); }\n' "$(basename "$header")" "$fn" |
  "$cc" -x c -std=c11 -target "$target" -O2 -fno-strict-aliasing -fno-vectorize -fno-slp-vectorize \
    -I"$(dirname "$header")" ${flags[@]+"${flags[@]}"} -S -emit-llvm -o "$out" -
{
  echo "; pequiv provenance"
  echo "; compiler: $("$cc" --version | head -n 1)"
  echo "; target: $target"
  echo "; header: $header sha256=$(shasum -a 256 "$header" | cut -d' ' -f1)"
  echo "; function: $fn flags: ${flags[*]+"${flags[*]}"}"
} >> "$out"
