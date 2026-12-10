/* Specification of fireemu-fstar's checked 64-bit integer division, remainder and negation in CEL.
   It replaces part 4 of verification/smt/verify_re2_cel_equiv.smt2, which restated the guard
   femu_cel_i64_div_safe as an SMT formula. An operation fails exactly when the divisor is zero or
   the exact result is not a 64-bit value (Rust's checked_div, checked_rem and checked_neg, which
   CEL follows). The *_ok functions say whether it succeeds, the others give the result (0 on
   failure).

   Division truncates toward zero (C11 6.5.5): the magnitude of the quotient is |a| / |b|, and it is
   negative when the signs differ; the remainder has the magnitude |a| % |b| and the sign of a. The
   magnitudes are computed as unsigned 64-bit values, where |INT64_MIN| = 2^63 fits. (Doing the
   division in 128 bits instead is closer to the SMT file, but a 128-bit divider against the 64-bit
   one does not finish within the checker's time limit.) */
#include <stdbool.h>
#include <stdint.h>

static uint64_t mag(int64_t x) { return x < 0 ? 0U - (uint64_t)x : (uint64_t)x; }

static bool quotient_negative(int64_t a, int64_t b) { return (a < 0) != (b < 0); }

/* A negative quotient fits down to -2^63, a non-negative one up to 2^63 - 1. */
bool spec_div_ok(int64_t a, int64_t b) {
  if (b == 0) return false;
  uint64_t q = mag(a) / mag(b);
  return quotient_negative(a, b) ? q <= (uint64_t)1 << 63 : q < (uint64_t)1 << 63;
}

int64_t spec_div(int64_t a, int64_t b) {
  if (!spec_div_ok(a, b)) return 0;
  uint64_t q = mag(a) / mag(b);
  return (int64_t)(quotient_negative(a, b) ? 0U - q : q);
}

/* checked_rem fails where the division overflows (spec_div_ok), although the remainder itself would
   fit. The value on failure is 0 without asking spec_div_ok: with a divisor other than 0, the
   division overflows only for INT64_MIN / -1 (the pair spec_div_ok = impl_div_ok shows that the
   guard says exactly this), and |INT64_MIN| % 1 is 0. Asking spec_div_ok here makes clang compute
   the remainder as |a| - q * |b|, and a 64-bit multiplier against the divider does not finish
   within the checker's time limit. */
int64_t spec_rem(int64_t a, int64_t b) {
  if (b == 0) return 0;
  uint64_t r = mag(a) % mag(b);
  return (int64_t)(a < 0 ? 0U - r : r);
}

/* In 128 bits the negation cannot overflow; it fails when the result is not a 64-bit value. */
bool spec_neg_ok(int64_t a) {
  __int128 n = -(__int128)a;
  return n >= INT64_MIN && n <= INT64_MAX;
}

int64_t spec_neg(int64_t a) { return spec_neg_ok(a) ? (int64_t)(-(__int128)a) : 0; }
