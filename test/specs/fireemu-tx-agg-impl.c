/* The out-parameter of FemuTxAggSpec_tx_i64_checked_add as return values. The extracted
   source is compiled in the same unit, so at -O2 the call is inlined and no store is left.
   The out-parameter starts at 1, so a path that left it unwritten would differ from the
   specification on some input. */
#include "FemuTxAggSpec.c"

bool impl_checked_add_fits(int64_t a, int64_t b) {
  int64_t s = 1;
  return FemuTxAggSpec_tx_i64_checked_add(a, b, &s);
}

int64_t impl_checked_add_out(int64_t a, int64_t b) {
  int64_t s = 1;
  (void)FemuTxAggSpec_tx_i64_checked_add(a, b, &s);
  return s;
}
