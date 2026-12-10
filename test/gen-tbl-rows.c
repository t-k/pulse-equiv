/* Ground truth for NEON TBL (PEquiv.Sem, ITbl): runs vqtbl1q_u8 .. vqtbl4q_u8 and vqtbl1_u8 ..
   vqtbl4_u8 natively and prints one F* row per call: (tables, index lanes, result lanes), every byte as a
   number. The tables hold distinct bytes, so a row tells which table byte each lane took; the
   index vectors cover all 256 index values for every table count.

     /usr/bin/clang -O1 -o build/gen-tbl-rows test/gen-tbl-rows.c && build/gen-tbl-rows

   (PEquiv.Sem.TestTbl holds this output between its helpers and the rows of test/gen-tbl-pict.py.)

   arm64 only (Apple silicon). */
#include <arm_neon.h>
#include <stdint.h>
#include <stdio.h>

static void print_bytes(const uint8_t *p, unsigned n) {
  printf("[");
  for (unsigned i = 0; i < n; i++) printf("%s%u", i ? "; " : "", (unsigned)p[i]);
  printf("]");
}

static void row(unsigned tables, const uint8_t *table, const uint8_t *idx, const uint8_t *out, unsigned lanes, int last) {
  printf("  (");
  print_bytes(table, 16 * tables);
  printf(", ");
  print_bytes(idx, lanes);
  printf(", ");
  print_bytes(out, lanes);
  printf(")%s\n", last ? "" : ";");
}

int main(void) {
  uint8_t table[64];
  /* 151 is odd, so i -> 151 i + 7 is a bijection on bytes: 64 distinct, non-sequential values. */
  for (unsigned i = 0; i < 64; i++) table[i] = (uint8_t)(151U * i + 7U);
  uint8_t idx[16], out[16];
  for (unsigned n = 1; n <= 4; n++) {
    printf("let rows%u : list (list nat & list nat & list nat) = [\n", n);
    for (unsigned v = 0; v < 16; v++) {
      /* Lane i of vector v holds 16 i + v, scrambled so that neighbouring lanes are far apart. */
      for (unsigned i = 0; i < 16; i++) idx[i] = (uint8_t)(16U * ((i * 7U + v) % 16U) + v);
      uint8x16_t ix = vld1q_u8(idx), r;
      switch (n) {
        case 1: r = vqtbl1q_u8(vld1q_u8(table), ix); break;
        case 2: r = vqtbl2q_u8(vld1q_u8_x2(table), ix); break;
        case 3: r = vqtbl3q_u8(vld1q_u8_x3(table), ix); break;
        default: r = vqtbl4q_u8(vld1q_u8_x4(table), ix); break;
      }
      vst1q_u8(out, r);
      row(n, table, idx, out, 16, v == 15);
    }
    printf("]\n\n");
  }
  /* The 64-bit forms (llvm.aarch64.neon.tblN.v8i8): 8 index lanes. */
  for (unsigned n = 1; n <= 4; n++) {
    printf("let rows%ud : list (list nat & list nat & list nat) = [\n", n);
    for (unsigned v = 0; v < 32; v++) {
      for (unsigned i = 0; i < 8; i++) idx[i] = (uint8_t)(32U * ((i * 3U + v) % 8U) + v);
      uint8x8_t ix = vld1_u8(idx), r;
      switch (n) {
        case 1: r = vqtbl1_u8(vld1q_u8(table), ix); break;
        case 2: r = vqtbl2_u8(vld1q_u8_x2(table), ix); break;
        case 3: r = vqtbl3_u8(vld1q_u8_x3(table), ix); break;
        default: r = vqtbl4_u8(vld1q_u8_x4(table), ix); break;
      }
      vst1_u8(out, r);
      row(n, table, idx, out, 8, v == 31);
    }
    printf("]\n\n");
  }
  return 0;
}
