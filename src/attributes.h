/* LLVM function attribute and attribute-group validation for pequiv.
 *
 * Included by src/pequiv.c after fn_t, cur_t, and the tokenizer helpers are defined.
 * Only attributes whose contracts are guaranteed by the accepted IR subset (or do not
 * affect semantics) are accepted; unknown or unmodelled contracts such as `noreturn`
 * are refused so the translator never drops a UB condition before checking.
 */
#ifndef PEQUIV_ATTRIBUTES_H
#define PEQUIV_ATTRIBUTES_H

typedef struct {
  uint32_t id;
  int line;
  const char *text;
  size_t len;
  bool duplicate;
} attr_group_def_t;

typedef struct {
  attr_group_def_t *defs;
  int count;
  int cap;
} attr_table_t;

static void record_attr_group_ref(fn_t *fn, uint32_t id, int line, bool is_call, bool is_memset) {
  for (int i = 0; i < fn->attr_group_count; i++) {
    if (fn->attr_groups[i] == id && fn->attr_group_is_call[i] == is_call) {
      if (is_memset) {
        fn->attr_group_is_memset[i] = true;
      }
      return;
    }
  }
  if (fn->attr_group_count == MAX_ATTR_REFS) {
    unsupported(line, "more than %d attribute group references in one function", MAX_ATTR_REFS);
  }
  fn->attr_groups[fn->attr_group_count] = id;
  fn->attr_group_lines[fn->attr_group_count] = line;
  fn->attr_group_is_call[fn->attr_group_count] = is_call;
  fn->attr_group_is_memset[fn->attr_group_count] = is_memset;
  fn->attr_group_count++;
}

static void attr_table_add(attr_table_t *t, const char *text, size_t len, int line) {
  cur_t cur = tokenize(text, len, line);
  if (cur.count < 5 || strcmp(cur.tok[0], "attributes") != 0 || strcmp(cur.tok[1], "#") != 0) {
    return;
  }
  cur.pos = 2;
  uint32_t id = parse_small(&cur, "an attribute group number");
  if (!accept(&cur, "=") || !accept(&cur, "{")) {
    return;
  }
  for (int i = 0; i < t->count; i++) {
    if (t->defs[i].id == id) {
      t->defs[i].duplicate = true;
      return;
    }
  }
  if (t->count == t->cap) {
    int new_cap = t->cap == 0 ? 32 : t->cap * 2;
    attr_group_def_t *grown = arena_alloc(sizeof(attr_group_def_t) * (size_t)new_cap);
    if (t->count > 0) {
      memcpy(grown, t->defs, sizeof(attr_group_def_t) * (size_t)t->count);
    }
    t->defs = grown;
    t->cap = new_cap;
  }
  t->defs[t->count++] = (attr_group_def_t){id, line, text, len, false};
}

typedef enum { MEM_UNSET = 0, MEM_NONE, MEM_READ, MEM_WRITE, MEM_READWRITE } mem_mode_t;

static mem_mode_t parse_mem_mode(cur_t *cur) {
  const char *m = next_tok(cur);
  if (strcmp(m, "none") == 0) {
    return MEM_NONE;
  }
  if (strcmp(m, "read") == 0) {
    return MEM_READ;
  }
  if (strcmp(m, "write") == 0) {
    return MEM_WRITE;
  }
  if (strcmp(m, "readwrite") == 0) {
    return MEM_READWRITE;
  }
  unsupported(cur->line, "unsupported memory attribute access mode '%s'", m);
  return MEM_NONE;
}

/* Parse `memory(...)` and check whether argument-memory reads/writes are permitted.
 * When `allow_write` is false (no writable output parameter), `memory(write)` is refused
 * as before; when `allow_write` is true, `memory(argmem: write)` forbids argument-memory
 * reads while permitting stores into the output buffer parameter. */
static void parse_memory_attr(cur_t *cur, bool *forbids_argmem_read, bool *forbids_argmem_write, bool allow_write) {
  expect(cur, "(");
  mem_mode_t def_mode = MEM_UNSET;
  mem_mode_t arg_mode = MEM_UNSET;
  bool first = true;
  while (!accept(cur, ")")) {
    if (!first) {
      expect(cur, ",");
    }
    first = false;
    const char *tok = peek(cur);
    if (strcmp(tok, "argmem") == 0 || strcmp(tok, "inaccessiblemem") == 0 || strcmp(tok, "errnomem") == 0) {
      bool is_argmem = strcmp(tok, "argmem") == 0;
      cur->pos++;
      expect(cur, ":");
      mem_mode_t mode = parse_mem_mode(cur);
      if (is_argmem) {
        arg_mode = mode;
      }
    } else {
      def_mode = parse_mem_mode(cur);
    }
  }
  if (first) {
    unsupported(cur->line, "empty memory() attribute is not supported");
  }
  mem_mode_t eff = arg_mode != MEM_UNSET ? arg_mode : (def_mode != MEM_UNSET ? def_mode : MEM_NONE);
  if (eff == MEM_NONE) {
    *forbids_argmem_read = true;
    *forbids_argmem_write = true;
  } else if (eff == MEM_READ) {
    *forbids_argmem_write = true;
  } else if (eff == MEM_WRITE && allow_write) {
    *forbids_argmem_read = true;
  } else if (eff != MEM_READWRITE) {
    unsupported(cur->line, "memory() attribute forbids argument-memory reads with an unsupported contract");
  }
}

static bool is_known_quoted_attr(const char *quoted) {
  static const char *const allowed[] = {
      "\"darwin-stkchk-strong-link\"",
      "\"frame-pointer\"",
      "\"min-legal-vector-width\"",
      "\"no-trapping-math\"",
      "\"probe-stack\"",
      "\"stack-protector-buffer-size\"",
      "\"target-cpu\"",
      "\"target-features\"",
      "\"tune-cpu\"",
  };
  for (size_t i = 0; i < sizeof(allowed) / sizeof(allowed[0]); i++) {
    if (strcmp(quoted, allowed[i]) == 0) {
      return true;
    }
  }
  return false;
}

static void parse_attr_item(cur_t *cur, bool *forbids_argmem_read, bool *forbids_argmem_write, bool allow_write,
                            bool is_group) {
  static const char *const harmless[] = {
      "unnamed_addr", "local_unnamed_addr", "nounwind",   "nofree",      "nosync",
      "norecurse",    "mustprogress",       "willreturn", "inlinehint",  "noinline",
      "alwaysinline", "optsize",            "minsize",    "cold",        "hot",
      "optnone",      "ssp",                "sspreq",     "sspstrong",
  };
  const char *tok = peek(cur);
  for (size_t i = 0; i < sizeof(harmless) / sizeof(harmless[0]); i++) {
    if (strcmp(tok, harmless[i]) == 0) {
      cur->pos++;
      return;
    }
  }
  if (accept(cur, "readonly")) {
    *forbids_argmem_write = true;
    return;
  }
  if (accept(cur, "readnone")) {
    *forbids_argmem_read = true;
    *forbids_argmem_write = true;
    return;
  }
  if (allow_write && accept(cur, "writeonly")) {
    *forbids_argmem_read = true;
    return;
  }
  if (accept(cur, "uwtable")) {
    if (accept(cur, "(")) {
      if (!accept(cur, "sync") && !accept(cur, "async")) {
        unsupported(cur->line, "unsupported uwtable kind '%s'", peek(cur));
      }
      expect(cur, ")");
    }
    return;
  }
  if (accept(cur, "memory")) {
    parse_memory_attr(cur, forbids_argmem_read, forbids_argmem_write, allow_write);
    return;
  }
  if (tok[0] == '"') {
    if (!is_known_quoted_attr(tok)) {
      unsupported(cur->line, "unsupported quoted function attribute %s", tok);
    }
    cur->pos++;
    if (accept(cur, "=")) {
      const char *val = next_tok(cur);
      if (val[0] != '"') {
        unsupported(cur->line, "expected quoted value for function attribute, found '%s'", val);
      }
    }
    return;
  }
  (void)is_group;
  unsupported(cur->line, "unsupported function attribute '%s'", tok);
}

static void parse_fn_trailing_attrs(cur_t *cur, fn_t *fn) {
  while (cur->pos < cur->count && strcmp(peek(cur), "{") != 0 && peek(cur)[0] != '!') {
    if (accept(cur, "#")) {
      uint32_t id = parse_small(cur, "an attribute group number");
      record_attr_group_ref(fn, id, cur->line, false, false);
    } else {
      parse_attr_item(cur, &fn->forbids_argmem_read, &fn->forbids_argmem_write, fn->out_bytes > 0, false);
    }
  }
  /* Function metadata attachments (LLVM grammar: after all attributes, right before '{').
     Like instruction trailers (!dbg/!prof/!llvm.loop), only the attachment syntax (!guid !<digits>)
     is validated here because top-level metadata definitions are skipped; valid LLVM IR is assumed. */
  while (cur->pos < cur->count && strcmp(peek(cur), "{") != 0) {
    if (accept(cur, "!guid")) {
      const char *node = next_tok(cur);
      if (node[0] != '!' || !all_digits(node + 1)) {
        unsupported(cur->line, "expected a metadata node after !guid but found '%s'", node);
      }
    } else {
      unsupported(cur->line, "unsupported function attribute '%s'", peek(cur));
    }
  }
  if (!accept(cur, "{")) {
    unsupported(cur->line, "function header must end with '{'");
  }
  if (cur->pos != cur->count) {
    unsupported(cur->line, "unexpected token '%s' after '{' in function header", peek(cur));
  }
}

static void inspect_attr_group(const attr_table_t *table, uint32_t id, int ref_line, bool allow_write,
                               bool *forbids_read, bool *forbids_write) {
  const attr_group_def_t *def = NULL;
  for (int i = 0; i < table->count; i++) {
    if (table->defs[i].id == id) {
      def = &table->defs[i];
      break;
    }
  }
  if (def == NULL) {
    unsupported(ref_line, "undefined attribute group #%u", id);
  }
  if (def->duplicate) {
    unsupported(def->line, "duplicate definition of attribute group #%u", id);
  }
  cur_t cur = tokenize(def->text, def->len, def->line);
  expect(&cur, "attributes");
  expect(&cur, "#");
  (void)parse_small(&cur, "an attribute group number");
  expect(&cur, "=");
  expect(&cur, "{");
  while (cur.pos < cur.count && strcmp(peek(&cur), "}") != 0) {
    parse_attr_item(&cur, forbids_read, forbids_write, allow_write, true);
  }
  expect(&cur, "}");
  if (cur.pos != cur.count) {
    unsupported(def->line, "unexpected token '%s' after attribute group #%u", peek(&cur), id);
  }
}

static void validate_fn_attr_groups(const attr_table_t *table, fn_t *fn) {
  for (int r = 0; r < fn->attr_group_count; r++) {
    uint32_t id = fn->attr_groups[r];
    int ref_line = fn->attr_group_lines[r];
    bool dummy_read = false;
    bool dummy_write = false;
    bool *read_ptr = fn->attr_group_is_call[r] ? &dummy_read : &fn->forbids_argmem_read;
    bool *write_ptr = fn->attr_group_is_call[r] ? &dummy_write : &fn->forbids_argmem_write;
    inspect_attr_group(table, id, ref_line, fn->out_bytes > 0, read_ptr, write_ptr);
    if (fn->attr_group_is_memset[r] && dummy_write) {
      unsupported(ref_line, "memset call-site attribute group #%u forbids memory writes", id);
    }
  }
  if (fn->forbids_argmem_read) {
    for (int i = 0; i < fn->ins_count; i++) {
      if (fn->ins[i].op == OP_LOAD && fn->ins[i].global_name == NULL && fn->ins[i].slot1 <= 0) {
        unsupported(fn->ins[i].line,
                    "function attribute forbids argument-memory reads, but body loads from argument pointer");
      }
    }
  }
  if (fn->forbids_argmem_write) {
    for (int i = 0; i < fn->ins_count; i++) {
      if (fn->ins[i].op == OP_STORE && fn->ins[i].slot1 < 0) {
        unsupported(fn->ins[i].line,
                    "function attribute forbids argument-memory writes, but body stores to output pointer");
      }
    }
  }
}

#endif /* PEQUIV_ATTRIBUTES_H */
