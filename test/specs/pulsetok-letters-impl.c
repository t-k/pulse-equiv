/* pulsetok's carry-free 8-byte letter scan ascii_lower_run8 (native/src/ptok_pretok.c, built for
   AArch64 only), with the two fold masks it is called with: none (lowercase) and 0x20 (both
   cases). Compared with the byte loop in test/specs/pulsetok-letters.c. */
#include "ptok_pretok.c"

uint64_t impl_letter_run8(const uint8_t *text, uint32_t both_cases) {
  return ascii_lower_run8(text, (both_cases & 1U) ? 0x2020202020202020ULL : 0ULL);
}
