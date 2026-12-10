/* The same scan written with an index and with a pointer. clang keeps the shapes
   apart: an i64 phi with a variable getelementptr, and a ptr phi that stops when it
   meets the end pointer (icmp ne ptr). */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

static bool ascii_index(const uint8_t *s, size_t n) {
  for (size_t i = 0; i < n; i++) {
    if (s[i] & 0x80) {
      return false;
    }
  }
  return true;
}

static bool ascii_ptr(const uint8_t *s, size_t n) {
  const uint8_t *e = s + n;
  for (const uint8_t *p = s; p != e; p++) {
    if (*p & 0x80) {
      return false;
    }
  }
  return true;
}

/* A mutant: the pointer loop stops one byte early. */
static bool ascii_ptr_short(const uint8_t *s, size_t n) {
  const uint8_t *e = s + n;
  for (const uint8_t *p = s; p + 1 < e; p++) {
    if (*p & 0x80) {
      return false;
    }
  }
  return true;
}
