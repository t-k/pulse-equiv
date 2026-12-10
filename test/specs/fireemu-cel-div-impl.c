/* fireemu-fstar's guards femu_cel_i64_div_safe and femu_cel_i64_neg_safe (femu_cel.h), used the way
   femu_cel.c uses them for CEL's `/`, `%` and unary `-` on integers, for comparison with
   test/specs/fireemu-cel-div.c. The division runs only when the guard allows it, so a guard that
   lets an overflowing or zero divisor through makes the function undefined, which the checked path
   reports. */
#include "femu_cel.h"

bool impl_div_ok(int64_t a, int64_t b) { return femu_cel_i64_div_safe(a, b); }

int64_t impl_div(int64_t a, int64_t b) { return femu_cel_i64_div_safe(a, b) ? a / b : 0; }

int64_t impl_rem(int64_t a, int64_t b) { return femu_cel_i64_div_safe(a, b) ? a % b : 0; }

bool impl_neg_ok(int64_t a) { return femu_cel_i64_neg_safe(a); }

int64_t impl_neg(int64_t a) { return femu_cel_i64_neg_safe(a) ? -a : 0; }
