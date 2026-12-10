/* Specification of fireemu-fstar's storage kernels, with offsets and sizes added in 128 bits. It
   replaces parts 1-3 of verification/smt/verify_storage_auth_equiv.smt2. Statuses: 0 proceed,
   1 412 Precondition Failed (or a malformed range), 2 304 Not Modified (or too large). */
#include <stdbool.h>
#include <stdint.h>

typedef unsigned __int128 u128;

/* A failed match condition gives 412 and takes precedence over a not-match condition that hits,
   which gives 304. A missing object fails every condition except ifGenerationMatch=0. */
uint8_t spec_check_precond(uint32_t flags, uint64_t cur_gen, uint64_t cur_meta, uint64_t gm, uint64_t mm, uint64_t gnm,
                           uint64_t mnm) {
  bool exists = flags & 1U, has_gm = (flags >> 1) & 1U, has_mm = (flags >> 2) & 1U, has_gnm = (flags >> 3) & 1U,
       has_mnm = (flags >> 4) & 1U;
  bool fails = (has_gm && (exists ? cur_gen != gm : gm != 0)) || (has_mm && (!exists || cur_meta != mm)) ||
               (!exists && (has_gnm || has_mnm));
  bool not_modified = exists && ((has_gnm && cur_gen == gnm) || (has_mnm && cur_meta == mnm));
  return fails ? 1 : not_modified ? 2 : 0;
}

/* A chunk must start where the upload stands, and the upload must stay within max_bytes. */
uint64_t spec_resumable_step(uint64_t received, uint64_t offset, uint64_t chunk_len, uint64_t max_bytes, uint32_t sel) {
  uint8_t rc = offset != received ? 1 : (u128)received + chunk_len > max_bytes ? 2 : 0;
  uint64_t next = rc == 0 ? received + chunk_len : received;
  return (sel & 1U) ? next : rc;
}

/* Content-Range: bytes start-end/total. The range must be non-empty, start where the upload
   stands and match the body; the end must be within the total and both within max_bytes. */
uint64_t spec_gcs_range_step(uint64_t received, uint64_t start, uint64_t end, uint64_t body_len, bool has_total,
                             uint64_t total, uint64_t max_bytes, uint32_t sel) {
  u128 s = start, e = end, n = body_len;
  u128 next = e + 1;
  uint8_t rc;
  if (n == 0 || start != received || e < s || next > UINT64_MAX || e - s + 1 != n) rc = 1;
  else if (has_total && next > total) rc = 1;
  else if (next > max_bytes || (has_total && total > max_bytes)) rc = 2;
  else rc = 0;
  uint64_t out = rc == 0 ? (uint64_t)next : received;
  bool final = rc == 0 && has_total && next == total;
  sel &= 3U;
  return sel == 0U ? rc : sel == 1U ? out : (uint64_t)final;
}
