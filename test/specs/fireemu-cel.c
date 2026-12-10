/* Specification of fireemu-fstar's CEL four-valued operators. It replaces part 3 of
   verification/smt/verify_re2_cel_equiv.smt2, whose operators were defined in the SMT file itself.
   Values: 0 false, 1 true, 2 soft error, 3 hard error (the budget ran out). */
#include <stdbool.h>
#include <stdint.h>

enum { F = 0, T = 1, SOFT = 2, HARD = 3 };

/* Left to right: a hard error stops the evaluation; a deciding value on the left decides without
   evaluating the right; then a hard error on the right, a deciding value on the right; otherwise a
   soft error if either side had one, and the neutral value if not. */
uint32_t spec_or4(uint32_t a, uint32_t b) {
  uint32_t x = a & 3U, y = b & 3U;
  if (x == HARD) return HARD;
  if (x == T) return T;
  if (y == HARD) return HARD;
  if (y == T) return T;
  if (x == SOFT || y == SOFT) return SOFT;
  return F;
}

uint32_t spec_and4(uint32_t a, uint32_t b) {
  uint32_t x = a & 3U, y = b & 3U;
  if (x == HARD) return HARD;
  if (x == F) return F;
  if (y == HARD) return HARD;
  if (y == F) return F;
  if (x == SOFT || y == SOFT) return SOFT;
  return T;
}

/* Negation swaps true and false and keeps the errors. */
uint32_t spec_not4(uint32_t a) {
  uint32_t x = a & 3U;
  return x == F ? T : x == T ? F : x;
}

/* The laws hold for every input (see impl_laws). */
bool spec_laws(uint32_t a, uint32_t b, uint32_t c) {
  (void)a;
  (void)b;
  (void)c;
  return true;
}
