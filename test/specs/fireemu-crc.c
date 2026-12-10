/* fireemu-fstar's femu_crc32c_update (native/crypto/femu_crypto.c). Compiled as shipped for arm64
   it feeds each 8 bytes to __crc32cd and the rest to __crc32cb; with -DFEMU_SCALAR_SCANS it runs
   the shipped femu_crc32c_byte_sw once per byte. The two builds are compared on 8 bytes (one
   __crc32cd step: theorem 4 of verification/smt/verify_crypto_equiv.smt2), on 1 byte (one
   __crc32cb step) and on 9 bytes (both loops in sequence). Every longer input is a sequence of
   these steps on the same state, so the builds agree on every length. A length that is not a
   constant is not used: the tail loop then starts at a merged index, and the checked path
   cannot bound it.

   The buffer is non-null on both sides (pair mode has no null pointer), so the shipped NULL
   check folds away. */
#include "femu_crypto.c"

__attribute__((nonnull)) uint32_t crc_update1(uint32_t crc, const uint8_t *data) {
  return femu_crc32c_update(crc, data, 1U);
}

__attribute__((nonnull)) uint32_t crc_update8(uint32_t crc, const uint8_t *data) {
  return femu_crc32c_update(crc, data, 8U);
}

__attribute__((nonnull)) uint32_t crc_update9(uint32_t crc, const uint8_t *data) {
  return femu_crc32c_update(crc, data, 9U);
}
