/* Rows of proof/fstar/PEquiv.Sem.TestDiv.fst: udiv, sdiv, urem and srem run natively.

     clang -O0 -o build/gen-div-rows test/gen-div-rows.c && build/gen-div-rows

   C's / and % on unsigned and signed integers are LLVM's udiv/urem and sdiv/srem (both truncate
   toward zero, and the remainder has the sign of the dividend); at -O0 clang emits them as they
   are, and the 128-bit forms call the compiler runtime. Each row is
   (signed, remainder, width, dividend, divisor, result) with the operands and the result as
   unsigned bit patterns of the width. Undefined cases (a zero divisor, the smallest signed value
   divided by -1) are not run. The values are boundary patterns paired with each other and the
   output of a fixed linear congruential generator, so the rows do not change between runs. */
#include <stdint.h>
#include <stdio.h>

typedef unsigned __int128 u128;
typedef __int128 i128;

static uint64_t state = 0x9E3779B97F4A7C15ull;
static uint64_t next(void) {
  state = state * 6364136223846793005ull + 1442695040888963407ull;
  return state ^ (state >> 29);
}

static void put_u128(u128 x) {
  char buf[48];
  int n = 0;
  do {
    buf[n++] = (char)('0' + (int)(x % 10));
    x /= 10;
  } while (x != 0);
  while (n > 0) {
    putchar(buf[--n]);
  }
}

static u128 mask(unsigned w) { return w == 128 ? ~(u128)0 : (((u128)1 << w) - 1); }

/* The operation on width w, with a and b as w-bit patterns; returns 0 when it is undefined. */
static int run(int sg, int rm, unsigned w, u128 a, u128 b, u128 *r) {
  u128 m = mask(w);
  a &= m;
  b &= m;
  if (b == 0) {
    return 0;
  }
  u128 smin = (u128)1 << (w - 1);
  if (sg && b == m && a == smin) {
    return 0;
  }
  switch (w) {
  case 8:
    *r = sg ? (u128)(uint8_t)(rm ? (int8_t)a % (int8_t)b : (int8_t)a / (int8_t)b)
            : (u128)(uint8_t)(rm ? (uint8_t)a % (uint8_t)b : (uint8_t)a / (uint8_t)b);
    break;
  case 16:
    *r = sg ? (u128)(uint16_t)(rm ? (int16_t)a % (int16_t)b : (int16_t)a / (int16_t)b)
            : (u128)(uint16_t)(rm ? (uint16_t)a % (uint16_t)b : (uint16_t)a / (uint16_t)b);
    break;
  case 32:
    *r = sg ? (u128)(uint32_t)(rm ? (int32_t)a % (int32_t)b : (int32_t)a / (int32_t)b)
            : (u128)(uint32_t)(rm ? (uint32_t)a % (uint32_t)b : (uint32_t)a / (uint32_t)b);
    break;
  case 64:
    *r = sg ? (u128)(uint64_t)(rm ? (int64_t)a % (int64_t)b : (int64_t)a / (int64_t)b)
            : (u128)(uint64_t)(rm ? (uint64_t)a % (uint64_t)b : (uint64_t)a / (uint64_t)b);
    break;
  default:
    *r = sg ? (u128)(rm ? (i128)a % (i128)b : (i128)a / (i128)b) : (rm ? a % b : a / b);
    break;
  }
  return 1;
}

static void row(int sg, int rm, unsigned w, u128 a, u128 b) {
  u128 r;
  if (!run(sg, rm, w, a, b, &r)) {
    return;
  }
  printf("  (%s, %s, %u, ", sg ? "true" : "false", rm ? "true" : "false", w);
  put_u128(a & mask(w));
  printf(", ");
  put_u128(b & mask(w));
  printf(", ");
  put_u128(r);
  printf(");\n");
}

int main(void) {
  static const unsigned widths[] = {8, 16, 32, 64, 128};
  for (unsigned wi = 0; wi < 5; wi++) {
    unsigned w = widths[wi];
    u128 m = mask(w);
    u128 smin = (u128)1 << (w - 1);
    u128 edges[] = {0, 1, 2, 3, 7, 10, smin - 2, smin - 1, smin, smin + 1, m - 6, m - 1, m, m / 3 /* 0x55.. */};
    unsigned n = sizeof edges / sizeof edges[0];
    for (int op = 0; op < 4; op++) {
      int sg = op & 1, rm = op >> 1;
      for (unsigned i = 0; i < n; i++) {
        for (unsigned j = 0; j < n; j++) {
          row(sg, rm, w, edges[i], edges[j]);
        }
      }
      for (unsigned k = 0; k < 20; k++) {
        u128 a = ((u128)next() << 64) | next();
        u128 b = ((u128)next() << 64) | next();
        /* Small divisors as well, so that the quotients are not all 0 or 1. */
        if (k % 2 == 1) {
          b &= 0xFFFF;
        }
        row(sg, rm, w, a, b);
      }
    }
  }
  return 0;
}
