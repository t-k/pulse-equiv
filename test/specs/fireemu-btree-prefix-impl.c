/* fireemu-fstar's B-tree key prefix femu_btree_key_prefix_be64 (native/store/femu_cow_btree.h) on
   two keys of 0 to 10 bytes in a 20-byte buffer (k1 at 0, k2 at 10; the lengths come in `lens`). */
#include "femu_cow_btree.h"

static size_t key_len(uint32_t x) {
  x &= 15U;
  return x > 10U ? 10U : x;
}

/* The prefixes compared as integers. */
bool impl_prefix_lt(const uint8_t *buf, uint32_t lens) {
  return femu_btree_key_prefix_be64(buf, key_len(lens)) < femu_btree_key_prefix_be64(buf + 10, key_len(lens >> 4));
}

/* The order soundness the B-tree relies on: a smaller prefix means a smaller key. */
static bool key_lt(const uint8_t *a, size_t la, const uint8_t *b, size_t lb) {
  for (size_t i = 0; i < la && i < lb; i++)
    if (a[i] != b[i]) return a[i] < b[i];
  return la < lb;
}

/* Returns buf[0] when the property holds and its complement otherwise, so that the specification
   (which returns buf[0]) reads the buffer too. */
uint8_t impl_prefix_sound(const uint8_t *buf, uint32_t lens) {
  size_t l1 = key_len(lens), l2 = key_len(lens >> 4);
  bool p_lt = femu_btree_key_prefix_be64(buf, l1) < femu_btree_key_prefix_be64(buf + 10, l2);
  bool sound = !p_lt || key_lt(buf, l1, buf + 10, l2);
  return sound ? buf[0] : (uint8_t)~buf[0];
}
