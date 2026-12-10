/* pulsetok's ptok_crc32c_compute (native/src/ptok_vocab.c, the image checksum). Compiled as shipped
   for arm64 its update loop feeds each 8 bytes to __crc32cd and the rest to __crc32cb; with
   -DPTOK_SCALAR_SCANS it runs the shipped ptok_crc32c_byte_sw once per byte. The two builds are
   compared on 1, 8 and 9 bytes, as in test/specs/fireemu-crc.c: one byte step, one 8-byte step
   (theorem 5 of verification/smt/verify_simd_equiv.smt2, here on the instruction itself rather
   than a model of it) and both loops in sequence. The buffer is non-null on both sides. */
#include "ptok_vocab.c"

__attribute__((nonnull)) uint32_t crc_compute1(const uint8_t *data) { return ptok_crc32c_compute(data, 1U); }

__attribute__((nonnull)) uint32_t crc_compute8(const uint8_t *data) { return ptok_crc32c_compute(data, 8U); }

__attribute__((nonnull)) uint32_t crc_compute9(const uint8_t *data) { return ptok_crc32c_compute(data, 9U); }
