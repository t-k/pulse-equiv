/* Specification of fireemu-fstar's ASCII character classes in its regular expressions (femu_re2).
   It replaces parts 1 and 2 of verification/smt/verify_re2_cel_equiv.smt2.

   A class keeps its ASCII members as a 256-bit set in four 64-bit words, word 0 holding bits
   0 .. 63. spec_test says whether byte b is in the set: bit b of the 256-bit number w3:w2:w1:w0,
   read here from two 128-bit halves instead of picking a word.

   Under (?i), a class built from the single character pat holds every byte b below 128 whose
   ASCII lower case equals that of pat (spec_fold, with b taken below 128 as the class building loop
   does). The .smt2 file stated this for a set with pat and its swapped case; the shipped code builds
   the set by asking cp_in_range_folded for each b, so that is what is compared.

   Setting bit b (femu_re2_bitset256_set) and then looking up q finds q in the set exactly when it
   was there before or q is b (spec_set). The shipped function writes the words in place, so the
   wrapper in test/specs/fireemu-re2-class-impl.c copies them into a local array first. */
#include <stdbool.h>
#include <stdint.h>

bool spec_test(const uint64_t *w, uint8_t b) {
  unsigned __int128 lo = ((unsigned __int128)w[1] << 64) | w[0];
  unsigned __int128 hi = ((unsigned __int128)w[3] << 64) | w[2];
  return (((b < 128U ? lo : hi) >> (b % 128U)) & 1U) != 0U;
}

static uint8_t lower(uint8_t x) { return (x >= 'A' && x <= 'Z') ? (uint8_t)(x | 0x20U) : x; }

bool spec_fold(uint8_t pat, uint8_t b) { return lower((uint8_t)(b & 127U)) == lower(pat); }

bool spec_set(const uint64_t *w, uint8_t b, uint8_t q) { return spec_test(w, q) || q == b; }
