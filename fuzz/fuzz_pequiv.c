/* Fuzz harness (libFuzzer / targeted-fuzzing drop-in compatible) for PulseEquiv's
 * C translator (parser, validator, attributes, slot resolution, token, Fstar, and SMT emitters).
 *
 * Build via `make build/pequiv-fuzz` (uses `tf-cc` when available) and run via `make test-fuzz-smoke`.
 */
#define PEQUIV_FUZZ 1
#include "../src/pequiv.c"

/* Extract the first plausible `@name(` from a `define` line so existing .ll fixtures
 * work directly as seed corpus inputs without renaming functions. */
static void find_first_define_name(const char *text, size_t len, char *out, size_t out_cap) {
  size_t i = 0;
  while (i < len) {
    size_t line_start = i;
    while (i < len && text[i] != '\n') {
      i++;
    }
    size_t line_end = i;
    if (i < len) {
      i++;
    }
    size_t p = line_start;
    while (p < line_end && (text[p] == ' ' || text[p] == '\t')) {
      p++;
    }
    if (line_end - p < 7 || strncmp(text + p, "define ", 7) != 0) {
      continue;
    }
    for (size_t j = p + 7; j < line_end; j++) {
      if (text[j] == '@') {
        size_t s = j + 1;
        size_t e = s;
        while (e < line_end && is_word_char(text[e])) {
          e++;
        }
        if (e > s && e < line_end && text[e] == '(' && (e - s) + 1 < out_cap) {
          memcpy(out, text + s, e - s);
          out[e - s] = '\0';
          if (is_function_name(out)) {
            return;
          }
        }
      }
    }
  }
  snprintf(out, out_cap, "f");
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
  if (size == 0 || size > 65536) {
    return 0;
  }
  char fn_name[128];
  find_first_define_name((const char *)data, size, fn_name, sizeof(fn_name));

  /* 1. Parse + dump_tokens + dump_fstar (default mode) */
  g_out_cfg = (out_cfg_t){-1, 0, OUT_INIT_POISON};
  if (setjmp(g_fuzz_jmp) == 0) {
    char *copy = arena_alloc(size + 1);
    memcpy(copy, data, size);
    const fn_t *fn = parse_module_text("<fuzz>", copy, size, fn_name);
    sb_t tok = {0};
    dump_tokens(fn, &tok);
    sb_t fst = {0};
    dump_fstar(fn, &fst);
    arena_release();
  }

  /* 2. Parse + SMT emit (independent setjmp so SMT-only refusals don't mask step 1) */
  g_out_cfg = (out_cfg_t){-1, 0, OUT_INIT_POISON};
  if (setjmp(g_fuzz_jmp) == 0) {
    char *copy = arena_alloc(size + 1);
    memcpy(copy, data, size);
    const fn_t *fn = parse_module_text("<fuzz>", copy, size, fn_name);
    sb_t smt = {0};
    emit_function(fn, "A", 16, &smt);
    arena_release();
  }

  /* 3. Parse + dump_tokens + dump_fstar in writable output buffer mode (poison / zero / symbolic) */
  out_init_t im = (data[0] % 3 == 0) ? OUT_INIT_POISON : (data[0] % 3 == 1) ? OUT_INIT_ZERO : OUT_INIT_SYMBOLIC;
  g_out_cfg = (out_cfg_t){(int)(data[0] % 3), (uint32_t)((data[0] % 8) + 1), im};
  if (setjmp(g_fuzz_jmp) == 0) {
    char *copy = arena_alloc(size + 1);
    memcpy(copy, data, size);
    const fn_t *fn = parse_module_text("<fuzz>", copy, size, fn_name);
    sb_t tok = {0};
    dump_tokens(fn, &tok);
    sb_t fst = {0};
    dump_fstar(fn, &fst);
    arena_release();
  }
  g_out_cfg = (out_cfg_t){-1, 0, OUT_INIT_POISON};

  return 0;
}
