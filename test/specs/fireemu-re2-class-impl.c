/* fireemu-fstar's femu_re2_bitset256_test (femu_re2.h) and cp_in_range_folded (femu_re2.c), as the
   class building loop uses it for a single character under (?i) (lo = hi = pat, b below 128), for
   comparison with test/specs/fireemu-re2-class.c. The source is included so that the static
   function and the generated ASCII lower case (FemuRe2Spec.c) can be inlined: the checked path
   does not follow calls. */
#include "femu_re2.c"
#include "FemuRe2Spec.c"

bool impl_test(const uint64_t *words, uint8_t b) { return femu_re2_bitset256_test(words, b); }

/* femu_re2_bitset256_set writes the words, and the checked path writes only local objects: the
   words are copied into one, bit b is set there, and bit q is read back. */
bool impl_set(const uint64_t *w, uint8_t b, uint8_t q) {
  uint64_t words[4] = {w[0], w[1], w[2], w[3]};
  femu_re2_bitset256_set(words, b);
  return femu_re2_bitset256_test(words, q);
}

bool impl_fold(uint8_t pat, uint8_t b) {
  [[clang::always_inline]] return cp_in_range_folded(pat, pat, b & 127U, true);
}
