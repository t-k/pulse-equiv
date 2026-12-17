#!/usr/bin/env bash
# Compile a C source file to LLVM IR for comparing one of its functions as it is, so the IR comes
# from the shipped source and not from a transcription.
#
#   emit-fn-ir.sh --source FILE --target TRIPLE -o OUT.ll [--define MACRO]... [--include-dir DIR]... [--isa NAME]...
#
# The functions keep their names and parameters (pair mode accepts integer parameters, which
# range over every value of their width). Auto-vectorization is off so a scalar build stays
# scalar; explicit intrinsics are unaffected.
set -euo pipefail
cc=${PEQUIV_CC:-/usr/bin/clang}
source="" target="" out=""
flags=()
while [ $# -gt 0 ]; do
  case "$1" in
    --source) source=$2; shift 2 ;;
    --target) target=$2; shift 2 ;;
    -o) out=$2; shift 2 ;;
    --define) flags+=("-D$2"); shift 2 ;;
    --include-dir) flags+=("-I$2"); shift 2 ;;
    --isa)
      case "$2" in
        avx512f|avx512vl|avx2|avx|sse4.2|sse4.1|ssse3|bmi|bmi2|popcnt|crc32|pclmul|aes|sha2) flags+=("-m$2"); shift 2 ;;
        *) echo "emit-fn-ir.sh: unsupported --isa $2" >&2; exit 2 ;;
      esac ;;
    *) echo "emit-fn-ir.sh: unknown argument $1" >&2; exit 2 ;;
  esac
done
[ -n "$source" ] && [ -n "$target" ] && [ -n "$out" ] || { echo "emit-fn-ir.sh: missing argument" >&2; exit 2; }

"$cc" -x c -std=c11 -target "$target" -O2 -fno-strict-aliasing -fno-vectorize -fno-slp-vectorize \
  -I"$(dirname "$source")" ${flags[@]+"${flags[@]}"} -S -emit-llvm -o "$out" "$source"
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
  echo "; flags: ${flags[*]+"${flags[*]}"}"
} >> "$out"
