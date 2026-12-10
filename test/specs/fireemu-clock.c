/* Specification of fireemu-fstar's 128-bit clock helpers (native/io/femu_clock.{h,c}) in
   native 128-bit arithmetic. It replaces parts 1-3 of verification/smt/verify_clock_wire_equiv.smt2,
   which restated the limb code by hand: here both sides are compiled from C. A value is the
   two's-complement pair hi * 2^64 + lo. */
#include <stdbool.h>
#include <stdint.h>

static __int128 join(int64_t hi, uint64_t lo) {
  return (__int128)(((unsigned __int128)(uint64_t)hi << 64) | (unsigned __int128)lo);
}

#define I128_MAX ((__int128)(((unsigned __int128)1 << 127) - 1))
#define I128_MIN (-I128_MAX - 1)

/* -1, 0 or 1 as a < b, a = b, a > b. */
int32_t spec_i128_cmp(int64_t hi_a, uint64_t lo_a, int64_t hi_b, uint64_t lo_b) {
  __int128 a = join(hi_a, lo_a);
  __int128 b = join(hi_b, lo_b);
  return a < b ? -1 : (a > b ? 1 : 0);
}

/* a + b fits in 128 bits (no wrapping arithmetic: each bound is checked before it is used). */
static bool add_fits(__int128 a, __int128 b) {
  return b >= 0 ? a <= I128_MAX - b : a >= I128_MIN - b;
}

static bool sub_fits(__int128 a, __int128 b) {
  return b >= 0 ? a >= I128_MIN + b : a <= I128_MAX + b;
}

bool spec_i128_add_fits(int64_t hi_a, uint64_t lo_a, int64_t hi_b, uint64_t lo_b) {
  return add_fits(join(hi_a, lo_a), join(hi_b, lo_b));
}

/* The out-parameter: the sum when it fits, zero otherwise. */
int64_t spec_i128_add_hi(int64_t hi_a, uint64_t lo_a, int64_t hi_b, uint64_t lo_b) {
  __int128 a = join(hi_a, lo_a), b = join(hi_b, lo_b);
  return add_fits(a, b) ? (int64_t)(uint64_t)((unsigned __int128)(a + b) >> 64) : 0;
}

uint64_t spec_i128_add_lo(int64_t hi_a, uint64_t lo_a, int64_t hi_b, uint64_t lo_b) {
  __int128 a = join(hi_a, lo_a), b = join(hi_b, lo_b);
  return add_fits(a, b) ? (uint64_t)(unsigned __int128)(a + b) : 0;
}

bool spec_i128_sub_fits(int64_t hi_a, uint64_t lo_a, int64_t hi_b, uint64_t lo_b) {
  return sub_fits(join(hi_a, lo_a), join(hi_b, lo_b));
}

int64_t spec_i128_sub_hi(int64_t hi_a, uint64_t lo_a, int64_t hi_b, uint64_t lo_b) {
  __int128 a = join(hi_a, lo_a), b = join(hi_b, lo_b);
  return sub_fits(a, b) ? (int64_t)(uint64_t)((unsigned __int128)(a - b) >> 64) : 0;
}

uint64_t spec_i128_sub_lo(int64_t hi_a, uint64_t lo_a, int64_t hi_b, uint64_t lo_b) {
  __int128 a = join(hi_a, lo_a), b = join(hi_b, lo_b);
  return sub_fits(a, b) ? (uint64_t)(unsigned __int128)(a - b) : 0;
}
