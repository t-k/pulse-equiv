/* Specification of the BPE merge order: a lower rank first, then the leftmost pair. It replaces
   theorem 6 of verification/smt/verify_simd_equiv.smt2. */
#include <stdbool.h>
#include <stdint.h>

bool spec_heap_key_lt(uint32_t r1, uint32_t l1, uint32_t r2, uint32_t l2) {
  return r1 < r2 || (r1 == r2 && l1 < l2);
}
