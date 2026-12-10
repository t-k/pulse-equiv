/* fireemu-fstar's write-stream token helpers: femu_tx_pack_u64_be / femu_tx_unpack_u64_be
   (C-with-PAL, native/services/femu_tx_pal.h), the sequence window and the extremum selector
   (KaRaMeL output, FemuTxAggSpec.c), for comparison with test/specs/fireemu-tx-token.c. */
#include "femu_tx_pal.h"
#include "FemuTxAggSpec.c"

/* Unpack any 8 bytes then pack again; the bytes are returned as one little-endian word. When this
   is the identity on all 2^64 byte strings, unpack is injective, so both maps are bijections and
   unpack(pack(v)) == v follows. (Checked directly, clang folds pack-then-unpack to the argument.) */
uint64_t impl_be64_repack(const uint8_t *src) {
  uint8_t buf[8];
  femu_tx_pack_u64_be(buf, femu_tx_unpack_u64_be(src));
  uint64_t r = 0;
  for (int i = 0; i < 8; i++) r |= (uint64_t)buf[i] << (8 * i);
  return r;
}

bool impl_seq_valid(uint64_t ack, uint64_t issued, uint64_t got) {
  return FemuTxAggSpec_tx_write_seq_valid(ack, issued, got);
}

/* The caller (fs_apply_transform in femu_services.c) maps the comparison of the stored value with
   the operand to a tag: 0 below, 1 equal, 2 above. The mapping is copied here. */
bool impl_take_operand(bool is_max, int32_t c) {
  uint8_t tag = c < 0 ? 0U : (c == 0 ? 1U : 2U);
  return FemuTxAggSpec_tx_extremum_take_operand(is_max, tag);
}
