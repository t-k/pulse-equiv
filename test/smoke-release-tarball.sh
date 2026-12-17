#!/usr/bin/env bash
# Smoke-test an unpacked PulseEquiv release tarball in an isolated temp directory
# (completely outside the source tree and with no build/ directory).
#
# Usage: test/smoke-release-tarball.sh <tarball.tar.gz> <expected_version_line>
set -euo pipefail

if [ "$#" -ne 2 ]; then
  echo "usage: $0 <tarball.tar.gz> <expected_version_line>" >&2
  exit 2
fi

TARBALL="$1"
EXPECTED_VER="$2"

smoke="$(mktemp -d)"
trap 'rm -rf "$smoke"' EXIT

tar -C "$smoke" -xzf "$TARBALL"
pkg_dir="$(find "$smoke" -mindepth 1 -maxdepth 1 -type d | head -n 1)"
if [ -z "$pkg_dir" ] || [ ! -d "$pkg_dir" ]; then
  echo "error: failed to locate unpacked package directory in $TARBALL" >&2
  exit 1
fi

echo "==> Checking unpacked release package: $(basename "$pkg_dir")"

# 1. Version check
got_ver="$("$pkg_dir/bin/pequiv" --version)"
if [ "$got_ver" != "$EXPECTED_VER" ]; then
  echo "error: version mismatch: expected '$EXPECTED_VER', got '$got_ver'" >&2
  exit 1
fi
echo "PASS pequiv --version ($got_ver)"

# 2. Direct binary launch and bundled-GMP resolution check (catches glibc / RUNPATH errors)
require_bundled_gmp="${SMOKE_REQUIRE_BUNDLED_GMP:-1}"
for bin in pair-checker span-checker; do
  if [ "$require_bundled_gmp" = "1" ]; then
    if [ "$(uname -s)" = "Darwin" ]; then
      if ! otool -L "$pkg_dir/bin/$bin" | grep -Fq "@loader_path/../lib/libgmp."; then
        echo "error: $bin does not reference bundled @loader_path/../lib/libgmp" >&2
        otool -L "$pkg_dir/bin/$bin" >&2
        exit 1
      fi
    else
      resolved_gmp="$(ldd "$pkg_dir/bin/$bin" | awk '/libgmp\.so/{print $3; exit}')"
      if [ -z "$resolved_gmp" ]; then
        echo "error: could not find libgmp.so resolution for $bin" >&2
        ldd "$pkg_dir/bin/$bin" >&2
        exit 1
      fi
      real_gmp="$(python3 -c 'import os,sys; print(os.path.realpath(sys.argv[1]))' "$resolved_gmp")"
      real_lib="$(python3 -c 'import os,sys; print(os.path.realpath(sys.argv[1]))' "$pkg_dir/lib")"
      case "$real_gmp" in
        "$real_lib"/*) ;;
        *)
          echo "error: $bin resolved libgmp to '$real_gmp' instead of bundled '$real_lib/'" >&2
          ldd "$pkg_dir/bin/$bin" >&2
          exit 1
          ;;
      esac
    fi
  fi
  set +e
  "$pkg_dir/bin/$bin" >/dev/null 2>&1
  rc=$?
  set -e
  if [ "$rc" -ne 4 ]; then
    echo "error: expected $bin usage exit 4, got $rc" >&2
    "$pkg_dir/bin/$bin" || true
    exit 1
  fi
  echo "PASS bin/$bin launches cleanly (usage rc=4)"
done

# 3. Prepare non-trivial equal, non-equal, and output-buffer C functions
cat > "$smoke/demo.c" <<'EOF'
#include <stdint.h>
uint32_t ref_fn(const uint8_t *p) { return (uint32_t)p[0] * 2u; }
uint32_t opt_fn(const uint8_t *p) { return (uint32_t)p[0] << 1; }
uint32_t bad_fn(const uint8_t *p) { return ((uint32_t)p[0] << 1) ^ 1u; }
void out_ref(const uint8_t *p, uint8_t *out) {
  out[0] = p[0];
  out[1] = (uint8_t)(p[0] ^ 0x5au);
  out[2] = (uint8_t)(p[0] + 1u);
  out[3] = (uint8_t)~p[0];
}
void out_opt(const uint8_t *p, uint8_t *out) {
  uint8_t b = p[0];
  out[3] = (uint8_t)(b ^ 0xffu);
  out[2] = (uint8_t)(b + 1u);
  out[1] = (uint8_t)(b ^ 0x5au);
  out[0] = b;
}
void out_sym_ref(const uint8_t *p, uint8_t *out) {
  out[0] = (uint8_t)(out[0] ^ p[0]);
}
void out_sym_opt(const uint8_t *p, uint8_t *out) {
  out[0] ^= p[0];
}
EOF

if [ "$(uname -s)" = "Darwin" ]; then
  if [ "$(uname -m)" = "arm64" ] || [ "$(uname -m)" = "aarch64" ]; then
    target_triple="arm64-apple-macos14"
  else
    target_triple="x86_64-apple-macos14"
  fi
else
  if [ "$(uname -m)" = "arm64" ] || [ "$(uname -m)" = "aarch64" ]; then
    target_triple="aarch64-unknown-linux-gnu"
  else
    target_triple="x86_64-unknown-linux-gnu"
  fi
fi

# 4. SMT compare on distinct implementations
out_smt="$(python3 "$pkg_dir/tools/pequiv-compare.py" --mode smt \
  --a "$smoke/demo.c" ref_fn --b "$smoke/demo.c" opt_fn --bytes 1)"
echo "$out_smt"
printf '%s\n' "$out_smt" | grep -q "verdict: OracleEqual"
echo "PASS SMT compare (ref_fn vs opt_fn)"

# 5. Checked compare on distinct equal pair + non-equal pair + output-buffer contract JSON
out_chk_eq="$(python3 "$pkg_dir/tools/pequiv-compare.py" --mode checked \
  --a "$smoke/demo.c" ref_fn --b "$smoke/demo.c" opt_fn --bytes 1 --fuel 8 --json)"
python3 -c '
import json, sys
d = json.loads(sys.argv[1])
assert d["verdict"] == "Equal (checked)", d
assert d["exit_code"] == 0 and d["checked"] is True, d
' "$out_chk_eq"
echo "PASS Checked compare equal (ref_fn vs opt_fn)"

set +e
out_chk_ne="$(python3 "$pkg_dir/tools/pequiv-compare.py" --mode checked \
  --a "$smoke/demo.c" ref_fn --b "$smoke/demo.c" bad_fn --bytes 1 --fuel 8 --json)"
ne_rc=$?
set -e
if [ "$ne_rc" -ne 1 ]; then
  echo "error: expected rc=1 for NotEqual (replayed), got $ne_rc: $out_chk_ne" >&2
  exit 1
fi
python3 -c '
import json, sys
d = json.loads(sys.argv[1])
assert d["verdict"] == "NotEqual (replayed)", d
assert d["exit_code"] == 1 and d["checked"] is False, d
' "$out_chk_ne"
echo "PASS Checked compare NotEqual (ref_fn vs bad_fn)"

out_buf_json="$(python3 "$pkg_dir/tools/pequiv-compare.py" --mode checked \
  --a "$smoke/demo.c" out_ref --b "$smoke/demo.c" out_opt \
  --bytes 1 --fuel 16 --out-param 1 --out-bytes 4 --json)"
python3 -c '
import json, sys
d = json.loads(sys.argv[1])
assert d["verdict"] == "Equal (checked)", d
assert d["exit_code"] == 0 and d["checked"] is True, d
c = d["contract"]
assert c["out_param"] == 1 and c["out_bytes"] == 4 and c["out_init"] == "poison", c
' "$out_buf_json"
echo "PASS Checked compare output-buffer contract JSON poison (out_ref vs out_opt)"

out_sym_json="$(python3 "$pkg_dir/tools/pequiv-compare.py" --mode checked \
  --a "$smoke/demo.c" out_sym_ref --b "$smoke/demo.c" out_sym_opt \
  --bytes 1 --fuel 16 --out-param 1 --out-bytes 1 --out-init symbolic --json)"
python3 -c '
import json, sys
d = json.loads(sys.argv[1])
assert d["verdict"] == "Equal (checked)", d
assert d["exit_code"] == 0 and d["checked"] is True, d
c = d["contract"]
assert c["out_param"] == 1 and c["out_bytes"] == 1 and c["out_init"] == "symbolic", c
' "$out_sym_json"
echo "PASS Checked compare output-buffer contract JSON symbolic (out_sym_ref vs out_sym_opt)"

# 6. Non-trivial proof bundle prove-pair + solver-free replay-pair (distinct circuits requiring SAT + LRAT)
cat > "$smoke/nontrivial.ll" <<'EOF'
target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"
define i8 @assoc_lhs(ptr %p) {
  %a = load i8, ptr %p, align 1
  %p1 = getelementptr inbounds i8, ptr %p, i64 1
  %b = load i8, ptr %p1, align 1
  %p2 = getelementptr inbounds i8, ptr %p, i64 2
  %c = load i8, ptr %p2, align 1
  %ab = add i8 %a, %b
  %r = add i8 %ab, %c
  ret i8 %r
}
define i8 @assoc_rhs(ptr %p) {
  %a = load i8, ptr %p, align 1
  %p1 = getelementptr inbounds i8, ptr %p, i64 1
  %b = load i8, ptr %p1, align 1
  %p2 = getelementptr inbounds i8, ptr %p, i64 2
  %c = load i8, ptr %p2, align 1
  %bc = add i8 %b, %c
  %r = add i8 %a, %bc
  ret i8 %r
}
EOF
python3 "$pkg_dir/tools/pequiv-bundle.py" prove-pair \
  --a "$smoke/nontrivial.ll" assoc_lhs --b "$smoke/nontrivial.ll" assoc_rhs --bytes 3 --fuel 8 \
  --emit-bundle "$smoke/bundle"
if [ ! -s "$smoke/bundle/proof.lrat" ]; then
  echo "error: expected non-empty LRAT proof in $smoke/bundle/proof.lrat" >&2
  exit 1
fi
rep="$(python3 "$pkg_dir/tools/pequiv-bundle.py" replay-pair --bundle "$smoke/bundle")"
echo "$rep"
printf '%s\n' "$rep" | grep -q "verdict: Equal (replayed)"
echo "PASS Bundle prove-pair + solver-free replay-pair (assoc_lhs vs assoc_rhs, non-empty LRAT)"

# 7. Real Span verification (automatic 2-cut 16-byte SIMD synthesis + F*-extracted span-checker)
if [ "$(uname -m)" = "arm64" ] || [ "$(uname -m)" = "aarch64" ]; then
  simd_fn="ascii16_neon"
  cat > "$smoke/span.c" <<'EOF'
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <arm_neon.h>
static bool ascii16_neon(const uint8_t *p, size_t n) {
  size_t i = 0;
  size_t lim = n & ~(size_t)15;
  for (; i < lim; i += 16) {
    uint8x16_t v = vld1q_u8(p + i);
    uint64x2_t u = vreinterpretq_u64_u8(v);
    if (((vgetq_lane_u64(u, 0) | vgetq_lane_u64(u, 1)) & 0x8080808080808080ULL) != 0) return false;
  }
  for (; i < n; i++) {
    if (p[i] >= 0x80) return false;
  }
  return true;
}
static bool ascii16_scalar(const uint8_t *p, size_t n) {
  size_t i = 0;
  size_t lim = n & ~(size_t)15;
  for (; i < lim; i += 16) {
    uint8_t acc = 0;
    for (size_t k = 0; k < 16; k++) acc |= p[i + k];
    if (acc >= 0x80) return false;
  }
  for (; i < n; i++) {
    if (p[i] >= 0x80) return false;
  }
  return true;
}
EOF
else
  simd_fn="ascii16_sse2"
  cat > "$smoke/span.c" <<'EOF'
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <emmintrin.h>
static bool ascii16_sse2(const uint8_t *p, size_t n) {
  size_t i = 0;
  size_t lim = n & ~(size_t)15;
  for (; i < lim; i += 16) {
    __m128i v = _mm_loadu_si128((const __m128i *)(p + i));
    if (_mm_movemask_epi8(v) != 0) return false;
  }
  for (; i < n; i++) {
    if (p[i] >= 0x80) return false;
  }
  return true;
}
static bool ascii16_scalar(const uint8_t *p, size_t n) {
  size_t i = 0;
  size_t lim = n & ~(size_t)15;
  for (; i < lim; i += 16) {
    uint8_t acc = 0;
    for (size_t k = 0; k < 16; k++) acc |= p[i + k];
    if (acc >= 0x80) return false;
  }
  for (; i < n; i++) {
    if (p[i] >= 0x80) return false;
  }
  return true;
}
EOF
fi
"$pkg_dir/scripts/emit-span-ir.sh" --source "$smoke/span.c" --fn "$simd_fn" --target "$target_triple" -o "$smoke/simd.ll"
"$pkg_dir/scripts/emit-span-ir.sh" --source "$smoke/span.c" --fn ascii16_scalar --target "$target_triple" -o "$smoke/scal.ll"
span_out="$(python3 "$pkg_dir/tools/span-synth.py" \
  --a "$smoke/simd.ll" pequiv_entry --b "$smoke/scal.ll" pequiv_entry \
  --out "$smoke/verified.cert.fst")"
echo "$span_out"
printf '%s\n' "$span_out" | grep -q "verdict: Equal (checked, every length)"
echo "PASS Span synthesis + verification ($simd_fn vs ascii16_scalar)"
