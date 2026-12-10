/* Specifications for fireemu-fstar's FemuTxAggSpec (native/services/generated/FemuTxAggSpec.c),
   written as the plain mathematical definition. They replace the hand-written formulas of
   verification/smt/verify_tx_agg_equiv.smt2: the checker compares them with the extracted C
   as compiled, not with a transcription of it. */
#include <stdint.h>

/* FieldTransform.increment on Int64 + Int64: the exact sum, clamped to the int64 range. */
int64_t spec_sat_add(int64_t a, int64_t b) {
  __int128 s = (__int128)a + (__int128)b;
  if (s > (__int128)INT64_MAX) return INT64_MAX;
  if (s < (__int128)INT64_MIN) return INT64_MIN;
  return (int64_t)s;
}
