/* Specification of pulsec's tmt_ident_run (native/runtime/tmt_simd_scan.h): the number of leading
   ASCII identifier-continue bytes, [A-Za-z0-9_$], among sixteen. It replaces part 1 of
   verification/smt/verify_simd_equiv.smt2, which stated the NEON and SSE2 lane classifications
   against these ranges; the shipped NEON and SSE2 builds are compared with each other as well
   (tmt_ident_run neon=sse2). */
#include <stdbool.h>
#include <stdint.h>

static bool is_ident_byte(uint8_t c) {
  return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_' || c == '$';
}

uint32_t pequiv_entry(const uint8_t *p) {
  for (uint32_t i = 0; i < 16; i++)
    if (!is_ident_byte(p[i])) return i;
  return 16;
}
