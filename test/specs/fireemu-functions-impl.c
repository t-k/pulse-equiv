/* fireemu-fstar's retry step and runner frame-prefix step (extracted by KaRaMeL from
   FemuFunctionsSpec.fst) and outbox admission check (a C-with-PAL kernel), compiled from their
   sources for comparison with test/specs/fireemu-functions.c. */
#include "FemuFunctionsSpec.c"
#include "femu_functions_pal.h"

uint64_t impl_retry_step_ms(uint64_t cur_ms, uint64_t max_ms, bool do_double) {
  return FemuFunctionsSpec_fn_retry_step_ms(cur_ms, max_ms, do_double);
}

bool impl_outbox_can_admit(uint32_t active_records, uint32_t add_records, uint64_t active_bytes,
                           uint64_t add_bytes) {
  return femu_fn_outbox_can_admit(active_records, add_records, active_bytes, add_bytes);
}

/* The out-parameters go into the result: status in bits 40-47, digit count in bits 32-39, length
   in bits 0-31. The extracted function is in this file, so they disappear at -O2. */
uint64_t impl_frame_prefix_step(uint32_t b, uint32_t cur_len, uint32_t cur_digits) {
  uint32_t len;
  uint8_t digits;
  uint8_t status = FemuFunctionsSpec_fn_frame_prefix_step((uint8_t)b, cur_len, (uint8_t)cur_digits, &len, &digits);
  return (uint64_t)status << 40 | (uint64_t)digits << 32 | len;
}
