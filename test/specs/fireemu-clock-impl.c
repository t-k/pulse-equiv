/* fireemu-fstar's 128-bit clock helpers with integer parameters and results, for comparing
   against test/specs/fireemu-clock.c. femu_clock.c is compiled in the same unit, so at -O2
   the calls are inlined and the out-parameter leaves no store. It starts at a value the
   helpers never write (hi = lo = 7), so a path that left it unwritten would differ from the
   specification on some input. */
#include "femu_clock.c"

int32_t impl_i128_cmp(int64_t hi_a, uint64_t lo_a, int64_t hi_b, uint64_t lo_b) {
  return femu_i128_cmp_limbs(hi_a, lo_a, hi_b, lo_b);
}

#define BINARY(name, fn)                                                                   \
  bool impl_i128_##name##_fits(int64_t hi_a, uint64_t lo_a, int64_t hi_b, uint64_t lo_b) { \
    femu_i128_t a = {hi_a, lo_a}, b = {hi_b, lo_b}, out = {7, 7};                          \
    return fn(a, b, &out);                                                                 \
  }                                                                                        \
  int64_t impl_i128_##name##_hi(int64_t hi_a, uint64_t lo_a, int64_t hi_b, uint64_t lo_b) { \
    femu_i128_t a = {hi_a, lo_a}, b = {hi_b, lo_b}, out = {7, 7};                          \
    (void)fn(a, b, &out);                                                                  \
    return out.hi;                                                                         \
  }                                                                                        \
  uint64_t impl_i128_##name##_lo(int64_t hi_a, uint64_t lo_a, int64_t hi_b, uint64_t lo_b) { \
    femu_i128_t a = {hi_a, lo_a}, b = {hi_b, lo_b}, out = {7, 7};                          \
    (void)fn(a, b, &out);                                                                  \
    return out.lo;                                                                         \
  }

BINARY(add, femu_i128_checked_add)
BINARY(sub, femu_i128_checked_sub)
