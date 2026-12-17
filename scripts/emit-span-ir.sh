#!/usr/bin/env bash
# Compile a span function of a C source file to LLVM IR for span mode, so the IR comes from the
# shipped source and not from a transcription.
#
#   emit-span-ir.sh --source FILE --fn NAME --target TRIPLE -o OUT.ll [--define MACRO]... [--include-dir DIR]...
#
# The function must have the shape `bool NAME(const uint8_t *, size_t)` and may be static. The
# source is compiled together with a wrapper @pequiv_entry(ptr, i64) that calls it; the wrapper
# is marked flatten so the function's loops end up in its body. Auto-vectorization is off so a
# scalar build stays scalar; explicit intrinsics are unaffected.
set -euo pipefail
cc=${PEQUIV_CC:-/usr/bin/clang}
source="" fn="" target="" out=""
flags=()
while [ $# -gt 0 ]; do
  case "$1" in
    --source) source=$2; shift 2 ;;
    --fn) fn=$2; shift 2 ;;
    --target) target=$2; shift 2 ;;
    -o) out=$2; shift 2 ;;
    --define) flags+=("-D$2"); shift 2 ;;
    --include-dir) flags+=("-I$2"); shift 2 ;;
    *) echo "emit-span-ir.sh: unknown argument $1" >&2; exit 2 ;;
  esac
done
[ -n "$source" ] && [ -n "$fn" ] && [ -n "$target" ] && [ -n "$out" ] || { echo "emit-span-ir.sh: missing argument" >&2; exit 2; }
case "$fn" in *[!A-Za-z0-9_]*) echo "emit-span-ir.sh: bad function name" >&2; exit 2 ;; esac

{
  cat "$source"
  printf '\n__attribute__((flatten)) bool pequiv_entry(const uint8_t *p, size_t n) { return %s(p, n); }\n' "$fn"
} | "$cc" -x c -std=c11 -target "$target" -O2 -fno-strict-aliasing -fno-vectorize -fno-slp-vectorize \
    -I"$(dirname "$source")" ${flags[@]+"${flags[@]}"} -S -emit-llvm -o "$out" -
sha256_file() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum < "$1" | cut -d' ' -f1
  else
    shasum -a 256 < "$1" | cut -d' ' -f1
  fi
}
{
  echo "; pequiv provenance"
  echo "; compiler: $("$cc" --version | head -n 1)"
  echo "; target: $target"
  echo "; source: $source sha256=$(sha256_file "$source")"
  echo "; function: $fn flags: ${flags[*]+"${flags[*]}"}"
} >> "$out"
