/* fireemu-fstar's retry step (extracted by KaRaMeL from FemuFunctionsSpec.fst) and outbox
   admission check (a C-with-PAL kernel), compiled from their sources for comparison with
   test/specs/fireemu-functions.c. */
#include "FemuFunctionsSpec.c"
#include "femu_functions_pal.h"

uint64_t impl_retry_step_ms(uint64_t cur_ms, uint64_t max_ms, bool do_double) {
  return FemuFunctionsSpec_fn_retry_step_ms(cur_ms, max_ms, do_double);
}

bool impl_outbox_can_admit(uint32_t active_records, uint32_t add_records, uint64_t active_bytes,
                           uint64_t add_bytes) {
  return femu_fn_outbox_can_admit(active_records, add_records, active_bytes, add_bytes);
}
