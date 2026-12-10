/* fireemu-fstar's femu_align_up_u64 (native/base/femu_arena.h). Compiled as shipped it takes the
   mask fast path; with -DFEMU_ALIGN_SPEC it takes the `%` definition that C-with-PAL verifies
   (the header's C2PULSE branch, copied here because C2PULSE also changes pal.h). This replaces
   theorem 4 of verification/smt/verify_simd_equiv.smt2. The precondition (align a power of two
   up to 16, no overflow) is imposed the same way on both sides. */
#include "femu_arena.h"

uint64_t align_up(uint64_t val, uint32_t k) {
  uint32_t e = k & 7U;
  uint64_t align = 1ULL << (e > 4U ? 4U : e);
  if (val > UINT64_MAX - (align - 1ULL)) return 0;
#ifdef FEMU_ALIGN_SPEC
  uint64_t rem = val % align;
  if (rem == 0ULL) return val;
  return val + (align - rem);
#else
  return femu_align_up_u64(val, align);
#endif
}
