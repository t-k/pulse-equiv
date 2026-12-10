/* Specification of the 8-byte letter scan: the number of leading bytes, at most 8, that are
   ASCII and, after or-ing the fold bit, lie in 'a'..'z'. It replaces theorems 8 and 9 of
   verification/smt/verify_simd_equiv.smt2. */
#include <stdint.h>

uint64_t spec_letter_run8(const uint8_t *text, uint32_t both_cases) {
  uint8_t fold = (both_cases & 1U) ? 0x20U : 0U;
  uint64_t n = 0;
  while (n < 8 && text[n] < 0x80U && (uint8_t)(text[n] | fold) >= 'a' && (uint8_t)(text[n] | fold) <= 'z') n++;
  return n;
}
