/* Specifications for fireemu-fstar's FemuTxAggSpec (native/services/generated/FemuTxAggSpec.c),
   written as the plain mathematical definition. They replace the hand-written formulas of
   verification/smt/verify_tx_agg_equiv.smt2: the checker compares them with the extracted C
   as compiled, not with a transcription of it. */
#include <stdbool.h>
#include <stdint.h>

/* FieldTransform.increment on Int64 + Int64: the exact sum, clamped to the int64 range. */
int64_t spec_sat_add(int64_t a, int64_t b) {
  __int128 s = (__int128)a + (__int128)b;
  if (s > (__int128)INT64_MAX) return INT64_MAX;
  if (s < (__int128)INT64_MIN) return INT64_MIN;
  return (int64_t)s;
}

/* RunAggregationQuery SUM: whether a + b fits in int64 (verify_tx_agg_equiv.smt2, theorem 2). */
bool spec_add_fits(int64_t a, int64_t b) {
  __int128 s = (__int128)a + (__int128)b;
  return s >= (__int128)INT64_MIN && s <= (__int128)INT64_MAX;
}

/* What FemuTxAggSpec_tx_i64_checked_add writes to its out-parameter: the sum when it
   fits, else 0. */
int64_t spec_checked_add_out(int64_t a, int64_t b) {
  __int128 s = (__int128)a + (__int128)b;
  return s >= (__int128)INT64_MIN && s <= (__int128)INT64_MAX ? (int64_t)s : 0;
}
