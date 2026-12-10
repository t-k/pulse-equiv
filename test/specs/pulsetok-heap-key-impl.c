/* pulsetok's BPE merge heap orders (rank, left) pairs by one 64-bit key (pack_heap_key in
   native/src/ptok_bpe.c) compared with `<`. Compared with the lexicographic order in
   test/specs/pulsetok-heap-key.c. */
#include "ptok_bpe.c"

bool impl_heap_key_lt(uint32_t r1, uint32_t l1, uint32_t r2, uint32_t l2) {
  return pack_heap_key(r1, l1) < pack_heap_key(r2, l2);
}
