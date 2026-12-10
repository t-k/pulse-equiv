/* Specification of two fireemu-fstar kernels from native/functions in arithmetic wide enough
   not to wrap. It replaces parts 1 and 5 of verification/smt/verify_functions_equiv.smt2, which
   restated the C code by hand: here both sides are compiled from C. */
#include <stdbool.h>
#include <stdint.h>

/* The next retry delay: double it or add 2 s, and never exceed max_ms. */
uint64_t spec_retry_step_ms(uint64_t cur_ms, uint64_t max_ms, bool do_double) {
  unsigned __int128 cur = cur_ms, max = max_ms;
  unsigned __int128 next = do_double ? cur + cur : cur + 2000;
  return (uint64_t)(next <= max ? next : max);
}

/* The two-phase outbox admits a batch when the counts and the sizes, added without wrapping,
   stay within 4096 records and 64 MiB. */
bool spec_outbox_can_admit(uint32_t active_records, uint32_t add_records, uint64_t active_bytes,
                           uint64_t add_bytes) {
  uint64_t records = (uint64_t)active_records + add_records;
  unsigned __int128 bytes = (unsigned __int128)active_bytes + add_bytes;
  return records <= 4096 && bytes <= 67108864;
}
