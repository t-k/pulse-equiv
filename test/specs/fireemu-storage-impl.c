/* fireemu-fstar's storage kernels (KaRaMeL output of FemuStorageAuthSpec.fst), for comparison with
   test/specs/fireemu-storage.c. Kernels with out-parameters return one of their results chosen by
   `sel`: 0 the status, 1 the new received count, 2 the final flag. The out-parameters start at
   values the kernels never leave in place unless they write them. */
#pragma clang attribute push(__attribute__((always_inline)), apply_to = function)
#include "FemuStorageAuthSpec.c"
#pragma clang attribute pop

/* The five flags come in one argument (bit 0 exists, then has_gm, has_mm, has_gnm, has_mnm): the
   checked path takes at most 8 parameters. */
uint8_t impl_check_precond(uint32_t flags, uint64_t cur_gen, uint64_t cur_meta, uint64_t gm, uint64_t mm, uint64_t gnm,
                           uint64_t mnm) {
  return FemuStorageAuthSpec_st_check_precond(flags & 1U, cur_gen, cur_meta, (flags >> 1) & 1U, gm, (flags >> 2) & 1U, mm,
                                              (flags >> 3) & 1U, gnm, (flags >> 4) & 1U, mnm);
}

uint64_t impl_resumable_step(uint64_t received, uint64_t offset, uint64_t chunk_len, uint64_t max_bytes, uint32_t sel) {
  uint64_t next = 0x5A5A5A5A5A5A5A5AULL;
  uint8_t rc = FemuStorageAuthSpec_st_resumable_chunk_step(received, offset, chunk_len, max_bytes, &next);
  return (sel & 1U) ? next : rc;
}

uint64_t impl_gcs_range_step(uint64_t received, uint64_t start, uint64_t end, uint64_t body_len, bool has_total,
                             uint64_t total, uint64_t max_bytes, uint32_t sel) {
  uint64_t next = 0x5A5A5A5A5A5A5A5AULL;
  bool final = true;
  uint8_t rc = FemuStorageAuthSpec_st_gcs_range_step(received, start, end, body_len, has_total, total, max_bytes, &next,
                                                     &final);
  sel &= 3U;
  return sel == 0U ? rc : sel == 1U ? next : (uint64_t)final;
}
