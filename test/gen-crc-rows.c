/* Rows of proof/fstar/PEquiv.Sem.TestCrc.fst: the CRC instructions run natively.

   arm64 (CRC32B/H/W/X and CRC32CB/CH/CW/CX through the ACLE intrinsics):
     clang -O0 -march=armv8-a+crc -o build/gen-crc-rows test/gen-crc-rows.c && build/gen-crc-rows
   x86_64 (SSE4.2 CRC32, the Castagnoli polynomial only; runs under Rosetta on Apple silicon):
     clang -O0 -arch x86_64 -msse4.2 -o build/gen-crc-rows-x86 test/gen-crc-rows.c && build/gen-crc-rows-x86

   Each row is (poly, bits fed, accumulator, data, result), with the accumulator and data as the
   instruction takes them (the x86 64-bit form takes a 64-bit accumulator; the result is printed
   as returned). The values are boundary patterns and the output of a fixed linear congruential
   generator, so the rows do not change between runs. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>

#if defined(__aarch64__)
#include <arm_acle.h>
#elif defined(__x86_64__)
#include <nmmintrin.h>
#else
#error "arm64 or x86_64 only"
#endif

static uint64_t state = 0x9E3779B97F4A7C15ull;
static uint64_t next(void) {
  state = state * 6364136223846793005ull + 1442695040888963407ull;
  return state ^ (state >> 29);
}

static const uint64_t edges[] = {0, 1, 2, 0x7F, 0x80, 0xFF, 0x8000, 0xFFFF, 0x80000000u, 0xFFFFFFFFu,
                                 0x8000000000000000ull, 0xFFFFFFFFFFFFFFFFull, 0x0123456789ABCDEFull};
#define EDGES (sizeof edges / sizeof edges[0])

static void row(const char *poly, unsigned fed, uint64_t acc, uint64_t data, uint64_t result) {
  printf("  (%s, %u, %" PRIu64 ", %" PRIu64 ", %" PRIu64 ");\n", poly, fed, acc, data, result);
}

int main(void) {
  for (unsigned k = 0; k < EDGES * EDGES + 40; k++) {
    uint64_t acc = k < EDGES * EDGES ? edges[k / EDGES] : next();
    uint64_t data = k < EDGES * EDGES ? edges[k % EDGES] : next();
    uint32_t a32 = (uint32_t)acc;
#if defined(__aarch64__)
    row("castagnoli", 8, a32, (uint32_t)data, __crc32cb(a32, (uint8_t)data));
    row("castagnoli", 16, a32, (uint32_t)data, __crc32ch(a32, (uint16_t)data));
    row("castagnoli", 32, a32, (uint32_t)data, __crc32cw(a32, (uint32_t)data));
    row("castagnoli", 64, a32, data, __crc32cd(a32, data));
    row("ieee", 8, a32, (uint32_t)data, __crc32b(a32, (uint8_t)data));
    row("ieee", 16, a32, (uint32_t)data, __crc32h(a32, (uint16_t)data));
    row("ieee", 32, a32, (uint32_t)data, __crc32w(a32, (uint32_t)data));
    row("ieee", 64, a32, data, __crc32d(a32, data));
#else
    row("castagnoli", 8, a32, (uint8_t)data, _mm_crc32_u8(a32, (uint8_t)data));
    row("castagnoli", 16, a32, (uint16_t)data, _mm_crc32_u16(a32, (uint16_t)data));
    row("castagnoli", 32, a32, (uint32_t)data, _mm_crc32_u32(a32, (uint32_t)data));
    row("castagnoli", 64, acc, data, _mm_crc32_u64(acc, data));
#endif
  }
  return 0;
}
