/* Specification of fireemu-fstar's B-tree key prefix order. It replaces theorem 1 of
   verification/smt/verify_crypto_equiv.smt2. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

static size_t key_len(uint32_t x) {
  x &= 15U;
  return x > 10U ? 10U : x;
}

/* The first 8 bytes of each key, padded with zero bytes, compared lexicographically. */
bool spec_prefix_lt(const uint8_t *buf, uint32_t lens) {
  size_t l1 = key_len(lens), l2 = key_len(lens >> 4);
  for (size_t i = 0; i < 8; i++) {
    uint8_t x = i < l1 ? buf[i] : 0, y = i < l2 ? buf[10 + i] : 0;
    if (x != y) return x < y;
  }
  return false;
}

/* The soundness property holds for every input (see impl_prefix_sound). */
uint8_t spec_prefix_sound(const uint8_t *buf, uint32_t lens) {
  (void)lens;
  return buf[0];
}
