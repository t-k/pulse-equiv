/* Specification of pulsetok's UTF-8 step: what the Pulse-extracted decoder
   PtokWire_utf8_decode_step (verified against RFC 3629 in F*) returns for the same window, with
   the code point cleared on failure as ptok_utf8_cat_step does. This replaces theorem 7 of
   verification/smt/verify_simd_equiv.smt2, which restated the fast path by hand. */
#pragma clang attribute push(__attribute__((always_inline)), apply_to = function)
#include "PtokWire.c"
#pragma clang attribute pop

uint64_t spec_utf8_step(const uint8_t *buf, uint32_t sel) {
  uint32_t len = 1U + (sel & 3U);
  uint32_t cp = 0U;
  uint8_t step = PtokWire_utf8_decode_step((uint8_t *)buf, len, 0U, &cp);
  if (step == 0U) cp = 0U;
  return (uint64_t)step | (uint64_t)cp << 8;
}
