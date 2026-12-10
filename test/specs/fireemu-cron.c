/* Specification of fireemu-fstar's cron helpers. It replaces parts 2 and 3 of
   verification/smt/verify_functions_equiv.smt2, and adds the Groc ordinal day match. */
#include <stdbool.h>
#include <stdint.h>

/* The least k with v <= k < 64 whose bit is set in mask. */
uint64_t spec_next_from(uint64_t mask, uint32_t v) {
  for (uint32_t k = 0; k < 64; k++)
    if (k >= v && ((mask >> k) & 1U)) return 1U | (uint64_t)k << 8;
  return 0;
}

/* Vixie cron: a day matches when no day field is restricted, or a restricted field matches
   (either one when both are restricted). */
bool spec_day_matches(uint32_t dom_mask, uint32_t dow_mask, uint32_t flags, uint32_t day, uint32_t weekday) {
  uint32_t d = (day & 31U) == 0U ? 1U : day & 31U;
  uint32_t w = (weekday & 7U) == 7U ? 6U : weekday & 7U;
  bool dom_restricted = flags & 1U, dow_restricted = (flags >> 1) & 1U;
  bool dom = (dom_mask >> d) & 1U, dow = (dow_mask >> w) & 1U;
  return (!dom_restricted && !dow_restricted) || (dom_restricted && dom) || (dow_restricted && dow);
}

/* Groc "<ordinal> <weekday> of month": the weekday is allowed, and so is the ordinal of the day
   among the days of the month with its weekday (days 1..7 are the first, 8..14 the second, and
   so on; 29..31 the fifth). Not part of the SMT file; the shipped code computes the ordinal with a
   division by 7, the specification by comparisons. */
static uint32_t ordinal_of_day(uint32_t d) { return d <= 7U ? 1U : d <= 14U ? 2U : d <= 21U ? 3U : d <= 28U ? 4U : 5U; }

bool spec_groc_day_matches(uint32_t dow_mask, uint32_t ord_mask, uint32_t day, uint32_t weekday) {
  uint32_t d = (day & 31U) == 0U ? 1U : day & 31U;
  uint32_t w = (weekday & 7U) == 7U ? 6U : weekday & 7U;
  bool weekday_ok = ((dow_mask & 0xFFU) >> w) & 1U;
  bool ordinal_ok = ((ord_mask & 0xFFU) >> ordinal_of_day(d)) & 1U;
  return weekday_ok && ordinal_ok;
}
