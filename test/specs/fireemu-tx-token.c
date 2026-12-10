/* Specification of fireemu-fstar's write-stream token helpers. It replaces parts 3 and 4 of
   verification/smt/verify_tx_agg_equiv.smt2. */
#include <stdbool.h>
#include <stdint.h>

/* The same bytes. */
uint64_t spec_be64_repack(const uint8_t *src) {
  uint64_t r = 0;
  for (int i = 0; i < 8; i++) r |= (uint64_t)src[i] << (8 * i);
  return r;
}

/* A token names a write that was issued and not yet acknowledged before: ack <= got <= issued,
   with sequence numbers starting at 1. */
bool spec_seq_valid(uint64_t ack, uint64_t issued, uint64_t got) {
  return ack != 0 && ack <= got && got <= issued;
}

/* maximum takes the operand when the stored value is below it, minimum when above; a tie keeps
   the stored value. */
bool spec_take_operand(bool is_max, int32_t c) {
  return is_max ? c < 0 : c > 0;
}
