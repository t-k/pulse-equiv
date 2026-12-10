/* pulsetok's ptok_utf8_cat_step (native/src/ptok_utf8_ucat.c), with its ASCII shortcut and its
   3-byte fast path for 0xE1..0xEC and 0xEE..0xEF, for comparison with the Pulse-extracted RFC 3629
   decoder in test/specs/pulsetok-utf8.c. The category lookup is dropped; the code point and the
   length are returned as step | cp << 8. The buffer holds 4 bytes, of which 1 to 4 are passed. */
/* Inline everything included so the out-parameters become registers. */
#pragma clang attribute push(__attribute__((always_inline)), apply_to = function)
#include "ptok_utf8_ucat.c"
#include "PtokWire.c"
#pragma clang attribute pop

uint64_t impl_utf8_step(const uint8_t *buf, uint32_t sel) {
  size_t len = 1U + (sel & 3U);
  uint32_t cp = 7U;
  uint8_t cat = 7U;
  uint8_t step = ptok_utf8_cat_step(buf, len, 0U, &cp, &cat);
  return (uint64_t)step | (uint64_t)cp << 8;
}
