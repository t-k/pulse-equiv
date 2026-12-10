/* fireemu-fstar's CEL four-valued operators FemuCelSpec_cel_or4 / cel_and4 / cel_not4 (KaRaMeL output
   of FemuCelSpec.fst; femu_cel.c evaluates || && ! with them), for comparison with
   test/specs/fireemu-cel.c. Values: 0 false, 1 true, 2 soft error, 3 hard error (budget). */
#include "FemuCelSpec.c"

static uint8_t v(uint32_t x) { return (uint8_t)(x & 3U); }

uint32_t impl_or4(uint32_t x, uint32_t y) { return FemuCelSpec_cel_or4(v(x), v(y)); }
uint32_t impl_and4(uint32_t x, uint32_t y) { return FemuCelSpec_cel_and4(v(x), v(y)); }
uint32_t impl_not4(uint32_t x) { return FemuCelSpec_cel_not4(v(x)); }

/* The laws of verify_re2_cel_equiv.smt2 part 3, on the shipped operators: true when they hold. On
   {false, true, soft error}: || and && commute and associate, De Morgan holds, and a deciding
   value absorbs a soft error. A hard error is never absorbed, except by a deciding value on the
   left, which stops the evaluation before the right side runs. */
bool impl_laws(uint32_t a, uint32_t b, uint32_t c) {
  uint8_t x = v(a), y = v(b), z = v(c);
  bool ok = true;
  if (x != 3U && y != 3U) {
    ok = ok && FemuCelSpec_cel_or4(x, y) == FemuCelSpec_cel_or4(y, x);
    ok = ok && FemuCelSpec_cel_and4(x, y) == FemuCelSpec_cel_and4(y, x);
    ok = ok && FemuCelSpec_cel_not4(FemuCelSpec_cel_and4(x, y)) ==
                   FemuCelSpec_cel_or4(FemuCelSpec_cel_not4(x), FemuCelSpec_cel_not4(y));
    ok = ok && FemuCelSpec_cel_not4(FemuCelSpec_cel_or4(x, y)) ==
                   FemuCelSpec_cel_and4(FemuCelSpec_cel_not4(x), FemuCelSpec_cel_not4(y));
    if (z != 3U) {
      ok = ok && FemuCelSpec_cel_or4(FemuCelSpec_cel_or4(x, y), z) == FemuCelSpec_cel_or4(x, FemuCelSpec_cel_or4(y, z));
      ok = ok && FemuCelSpec_cel_and4(FemuCelSpec_cel_and4(x, y), z) == FemuCelSpec_cel_and4(x, FemuCelSpec_cel_and4(y, z));
    }
  }
  ok = ok && FemuCelSpec_cel_or4(2U, 1U) == 1U && FemuCelSpec_cel_or4(1U, 2U) == 1U;
  ok = ok && FemuCelSpec_cel_and4(2U, 0U) == 0U && FemuCelSpec_cel_and4(0U, 2U) == 0U;
  ok = ok && FemuCelSpec_cel_or4(3U, y) == 3U && FemuCelSpec_cel_and4(3U, y) == 3U;
  ok = ok && (x == 1U || FemuCelSpec_cel_or4(x, 3U) == 3U);
  ok = ok && (x == 0U || FemuCelSpec_cel_and4(x, 3U) == 3U);
  return ok;
}
