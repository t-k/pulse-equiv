/* Specification of fireemu-fstar's HTTP/2 frame header (RFC 9113 section 4.1): 9 bytes, a
   24-bit big-endian length, the type, the flags, one reserved bit and a 31-bit big-endian
   stream id. It replaces part 4 of verification/smt/verify_clock_wire_equiv.smt2. */
#include <stdint.h>


typedef unsigned __int128 u128;

/* Writing and reading back gives the fields again (status 0, next position 9). */
static u128 spec_h2_roundtrip_128(uint32_t len, uint8_t type, uint8_t flags, uint32_t sid) {
  len &= 0xFFFFFFu;
  sid &= 0x7FFFFFFFu;
  return (u128)len << 8 | (u128)type << 32 | (u128)flags << 40 | (u128)sid << 48 | (u128)9 << 80;
}

/* Reading and writing back gives the same bytes with the reserved bit cleared. */
static u128 spec_h2_reread_128(uint8_t *in) {
  u128 r = (u128)9 << 80;
  for (int i = 0; i < 9; i++) r |= (u128)(i == 5 ? in[i] & 0x7F : in[i]) << (8 * i);
  return r;
}

/* Reading takes the length and the stream id big-endian and drops the reserved bit. */
static u128 spec_h2_read_128(uint8_t *in) {
  uint32_t len = (uint32_t)in[0] << 16 | (uint32_t)in[1] << 8 | in[2];
  uint32_t sid = (uint32_t)(in[5] & 0x7F) << 24 | (uint32_t)in[6] << 16 | (uint32_t)in[7] << 8 | in[8];
  return (u128)len << 8 | (u128)in[3] << 32 | (u128)in[4] << 40 | (u128)sid << 48 | (u128)9 << 80;
}

/* The x86_64 Darwin ABI returns a 128-bit value as a pair, which the checked path does not take,
   so each result is compared in two 64-bit halves chosen by an extra argument. */
uint64_t spec_h2_roundtrip(uint32_t len, uint8_t type, uint8_t flags, uint32_t sid, uint32_t half) {
  u128 r = spec_h2_roundtrip_128(len, type, flags, sid);
  return half & 1 ? (uint64_t)(r >> 64) : (uint64_t)r;
}

uint64_t spec_h2_reread(uint8_t *in, uint32_t half) {
  u128 r = spec_h2_reread_128(in);
  return half & 1 ? (uint64_t)(r >> 64) : (uint64_t)r;
}

uint64_t spec_h2_read(uint8_t *in, uint32_t half) {
  u128 r = spec_h2_read_128(in);
  return half & 1 ? (uint64_t)(r >> 64) : (uint64_t)r;
}
