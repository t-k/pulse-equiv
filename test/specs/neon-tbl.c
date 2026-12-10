/* NEON TBL (vqtbl1q_u8 .. vqtbl4q_u8, vqtbl1_u8) against a byte loop that reads the table at a
   variable index. The buffer holds the n tables, then the index bytes. The 128-bit forms return
   their 16 result lanes as one 128-bit number (lane 0 lowest; a bitcast, where vgetq_lane would
   be an extractelement), the 64-bit form its 8 lanes. Compiled for arm64 only;
   test/e2e-checked.sh compares tblN with refN. */
#include <arm_neon.h>
#include <stdint.h>

typedef unsigned __int128 u128;

static u128 wide(uint8x16_t r) {
  u128 x;
  __builtin_memcpy(&x, &r, sizeof x);
  return x;
}

/* The tables are loaded one by one: vld1q_u8_x2 and its kin return a structure. */
static uint8x16x2_t two(const uint8_t *p) { uint8x16x2_t t = {{vld1q_u8(p), vld1q_u8(p + 16)}}; return t; }
static uint8x16x3_t three(const uint8_t *p) {
  uint8x16x3_t t = {{vld1q_u8(p), vld1q_u8(p + 16), vld1q_u8(p + 32)}};
  return t;
}
static uint8x16x4_t four(const uint8_t *p) {
  uint8x16x4_t t = {{vld1q_u8(p), vld1q_u8(p + 16), vld1q_u8(p + 32), vld1q_u8(p + 48)}};
  return t;
}

u128 tbl1(const uint8_t *p) { return wide(vqtbl1q_u8(vld1q_u8(p), vld1q_u8(p + 16))); }
u128 tbl2(const uint8_t *p) { return wide(vqtbl2q_u8(two(p), vld1q_u8(p + 32))); }
u128 tbl3(const uint8_t *p) { return wide(vqtbl3q_u8(three(p), vld1q_u8(p + 48))); }
u128 tbl4(const uint8_t *p) { return wide(vqtbl4q_u8(four(p), vld1q_u8(p + 64))); }
uint64_t tbl1d(const uint8_t *p) {
  uint8x8_t r = vqtbl1_u8(vld1q_u8(p), vld1_u8(p + 16));
  uint64_t x;
  __builtin_memcpy(&x, &r, sizeof x);
  return x;
}

/* The first `lanes` lanes of a lookup in the n tables at p, with the index after them. */
static u128 ref(const uint8_t *p, unsigned n, unsigned lanes) {
  u128 r = 0;
  for (unsigned i = 0; i < lanes; i++) {
    uint8_t j = p[16 * n + i];
    uint8_t v = j < 16 * n ? p[j] : 0;
    r |= (u128)v << (8 * i);
  }
  return r;
}

u128 ref1(const uint8_t *p) { return ref(p, 1, 16); }
u128 ref2(const uint8_t *p) { return ref(p, 2, 16); }
u128 ref3(const uint8_t *p) { return ref(p, 3, 16); }
u128 ref4(const uint8_t *p) { return ref(p, 4, 16); }
uint64_t ref1d(const uint8_t *p) { return (uint64_t)ref(p, 1, 8); }

/* Wrong on purpose: an index one past the end of two tables reads the first index byte. */
u128 ref2_past(const uint8_t *p) {
  u128 r = 0;
  for (unsigned i = 0; i < 16; i++) {
    uint8_t j = p[32 + i];
    uint8_t v = j <= 32 ? p[j] : 0;
    r |= (u128)v << (8 * i);
  }
  return r;
}
