/* fireemu-fstar's cron helpers fn_bitset_next_from and fn_schedule_day_matches (static in
   native/functions/femu_functions.c), for comparison with test/specs/fireemu-cron.c. */
#include "femu_functions.c"

/* The first allowed value at or after v: found | bit << 8, or 0. */
uint64_t impl_next_from(uint64_t mask, uint32_t v) {
  uint32_t bit = 77U;
  bool found = fn_bitset_next_from(mask, v, &bit);
  return found ? 1U | (uint64_t)bit << 8 : 0U;
}

/* A day of a cron schedule (not the Groc ordinal kind), for days 1..31 and weekdays 0..6, which
   the caller guarantees; the arguments are reduced into those ranges the same way in the spec. */
bool impl_day_matches(uint32_t dom_mask, uint32_t dow_mask, uint32_t flags, uint32_t day, uint32_t weekday) {
  femu_fn_schedule_t s = {0};
  s.kind = FEMU_FN_SCHED_CRON;
  s.cron_dom = dom_mask;
  s.cron_dow = (uint8_t)dow_mask;
  s.dom_restricted = flags & 1U;
  s.dow_restricted = (flags >> 1) & 1U;
  fn_civil_t c = {0};
  c.day = (day & 31U) == 0U ? 1U : day & 31U;
  c.weekday = (weekday & 7U) == 7U ? 6U : weekday & 7U;
  return fn_schedule_day_matches(&s, &c);
}
