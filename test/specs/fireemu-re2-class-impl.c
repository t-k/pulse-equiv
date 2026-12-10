/* fireemu-fstar's femu_re2_bitset256_test (femu_re2.h) and cp_in_range_folded (femu_re2.c), as the
   class building loop uses it for a single character under (?i) (lo = hi = pat, b below 128), for
   comparison with test/specs/fireemu-re2-class.c. The source is included so that the static
   function and the generated ASCII lower case (FemuRe2Spec.c) can be inlined: the checked path
   does not follow calls. */
#include "femu_re2.c"
#include "FemuRe2Spec.c"

bool impl_test(const uint64_t *words, uint8_t b) { return femu_re2_bitset256_test(words, b); }

bool impl_fold(uint8_t pat, uint8_t b) {
  [[clang::always_inline]] return cp_in_range_folded(pat, pat, b & 127U, true);
}
