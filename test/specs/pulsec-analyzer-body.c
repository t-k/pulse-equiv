/* pulsec's analyzer body scanner an_simd_body_run (static in native/compiler/analyzer.c) in its
   four configurations, for comparing its NEON, SSE2 and scalar (TMT_SCALAR_SCANS) builds; it
   replaces verify_analyzer_simd.smt2 parts 1-4. The calls are inlined on purpose: the scalar
   build is a loop that clang otherwise keeps as a call (the checked path does not follow calls).
   The scanner reads 17 bytes: 16 lanes and the byte after them for the two-byte keywords. */
#include "analyzer.c"

uint32_t body_cjs_jsx(const uint8_t *p) { [[clang::always_inline]] return an_simd_body_run(p, true, false); }
uint32_t body_esm_jsx(const uint8_t *p) { [[clang::always_inline]] return an_simd_body_run(p, false, false); }
uint32_t body_cjs_tsx(const uint8_t *p) { [[clang::always_inline]] return an_simd_body_run(p, true, true); }
uint32_t body_esm_tsx(const uint8_t *p) { [[clang::always_inline]] return an_simd_body_run(p, false, true); }
