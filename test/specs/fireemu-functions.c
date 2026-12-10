/* Specification of three fireemu-fstar kernels from native/functions in arithmetic wide enough
   not to wrap. It replaces parts 1, 4 and 5 of verification/smt/verify_functions_equiv.smt2,
   which restated the C code by hand: here both sides are compiled from C. */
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

/* One byte of the runner's `<decimal length>\n` frame prefix. Status 0: a digit was taken;
   1: the newline ends a prefix of at least one digit; 2: refused (more than 8 digits, a length
   over 16 MiB, any other byte). The length is computed in 64 bits, so it cannot wrap; part 4 of
   the SMT file stated that the shipped 32-bit accumulator agrees. Packed as the impl wrapper. */
static uint64_t frame_result(uint64_t status, uint64_t len, uint64_t digits) {
  return status << 40 | digits << 32 | len;
}

uint64_t spec_frame_prefix_step(uint32_t b32, uint32_t cur_len, uint32_t digits32) {
  uint8_t b = (uint8_t)b32, digits = (uint8_t)digits32;
  if (cur_len > 16777216 || digits > 8) return frame_result(2, 0, 0);
  if (b == '\n') return digits >= 1 ? frame_result(1, cur_len, digits) : frame_result(2, 0, 0);
  if (b < '0' || b > '9' || digits >= 8) return frame_result(2, 0, 0);
  uint64_t len = (uint64_t)cur_len * 10 + (uint64_t)(b - '0');
  return len <= 16777216 ? frame_result(0, len, digits + 1u) : frame_result(2, 0, 0);
}
