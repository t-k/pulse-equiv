/* fireemu-fstar's HTTP/2 frame header writer (C-with-PAL, femu_wire.c) and reader (KaRaMeL
   output, FemuWireSpec.c), composed for comparison with test/specs/fireemu-h2.c. The writer's
   precondition (len24 < 2^24, stream_id31 < 2^31) is imposed by masking, as in the spec. Results
   are packed into one 128-bit value: status, length, type, flags, stream id, next position. */
#include "femu_wire.c"
#include "FemuWireSpec.c"

typedef unsigned __int128 u128;

static u128 pack(uint8_t status, uint32_t len, uint8_t type, uint8_t flags, uint32_t sid, uint32_t next) {
  return (u128)status | (u128)len << 8 | (u128)type << 32 | (u128)flags << 40 | (u128)sid << 48 |
         (u128)next << 80;
}

/* Write a header into 9 bytes, then read it back. */
static u128 impl_h2_roundtrip_128(uint32_t len, uint8_t type, uint8_t flags, uint32_t sid) {
  uint8_t buf[9];
  femu_h2_write_frame_header(buf, len & 0xFFFFFFu, type, flags, sid & 0x7FFFFFFFu);
  uint32_t out_len = 1, out_sid = 1, out_next = 1;
  uint8_t out_type = 1, out_flags = 1;
  uint8_t st = FemuWireSpec_h2_read_frame_header(buf, 9, 0, 9, &out_len, &out_type, &out_flags, &out_sid, &out_next);
  return pack(st, out_len, out_type, out_flags, out_sid, out_next);
}

/* Read any 9 bytes, then write the header back; the bytes are returned in order. */
static u128 impl_h2_reread_128(uint8_t *in) {
  uint32_t out_len = 1, out_sid = 1, out_next = 1;
  uint8_t out_type = 1, out_flags = 1;
  uint8_t st = FemuWireSpec_h2_read_frame_header(in, 9, 0, 9, &out_len, &out_type, &out_flags, &out_sid, &out_next);
  uint8_t buf[9];
  femu_h2_write_frame_header(buf, out_len, out_type, out_flags, out_sid);
  u128 r = (u128)st << 72 | (u128)out_next << 80;
  for (int i = 0; i < 9; i++) r |= (u128)buf[i] << (8 * i);
  return r;
}

/* Read any 9 bytes. */
static u128 impl_h2_read_128(uint8_t *in) {
  uint32_t out_len = 1, out_sid = 1, out_next = 1;
  uint8_t out_type = 1, out_flags = 1;
  uint8_t st = FemuWireSpec_h2_read_frame_header(in, 9, 0, 9, &out_len, &out_type, &out_flags, &out_sid, &out_next);
  return pack(st, out_len, out_type, out_flags, out_sid, out_next);
}

/* The x86_64 Darwin ABI returns a 128-bit value as a pair, which the checked path does not take,
   so each result is compared in two 64-bit halves chosen by an extra argument. */
uint64_t impl_h2_roundtrip(uint32_t len, uint8_t type, uint8_t flags, uint32_t sid, uint32_t half) {
  u128 r = impl_h2_roundtrip_128(len, type, flags, sid);
  return half & 1 ? (uint64_t)(r >> 64) : (uint64_t)r;
}

uint64_t impl_h2_reread(uint8_t *in, uint32_t half) {
  u128 r = impl_h2_reread_128(in);
  return half & 1 ? (uint64_t)(r >> 64) : (uint64_t)r;
}

uint64_t impl_h2_read(uint8_t *in, uint32_t half) {
  u128 r = impl_h2_read_128(in);
  return half & 1 ? (uint64_t)(r >> 64) : (uint64_t)r;
}
