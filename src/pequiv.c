/*
 * pequiv: translate two functions from a small, strict subset of textual LLVM IR into one
 * SMT-LIB2 (QF_BV) script that asks whether they are observably equal under the contract
 * "the pointer argument addresses `bytes` readable, initialized bytes".
 *
 * The script holds three queries, each expected to be unsat:
 *   1. function A can do something undefined (out-of-range load, branch on poison, poison return)
 *   2. function B can do the same
 *   3. the two return values differ
 *
 * Anything outside the accepted subset stops with "unsupported" (exit 2). Nothing is skipped
 * silently: an unknown attribute or instruction may carry meaning this translator does not model.
 *
 * Value encoding: iN is a bit-vector of N bits. <L x iN> is one bit-vector of L*N bits with
 * lane 0 in the lowest bits, so a little-endian bitcast is the identity. Poison is one Bool
 * per value; for vectors it over-approximates (any poisoned lane poisons the whole value),
 * which can only turn an equal verdict into an undefined one, never the reverse.
 */
#include <stdarg.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define PEQUIV_VERSION "0.10.2"
#ifdef PEQUIV_FUZZ
#include <setjmp.h>
static jmp_buf g_fuzz_jmp;
#endif

/* Constants of up to 128 bits (clang's __int128 extension). */
typedef unsigned __int128 u128;

enum {
  MAX_FILE_BYTES = 4 * 1024 * 1024,
  MAX_TOKENS = 4096,
  MAX_INSTRUCTIONS = 20000,
  MAX_BLOCKS = 2048,
  MAX_ARGS = 8,
  MAX_PHI_INCOMING = 256,
  MAX_SWITCH_CASES = 256,
  MAX_SCALAR_BITS = 128,
  MAX_LANES = 64,
  MAX_CONTRACT_BYTES = 4096,
  MAX_SLOT_BYTES = 1024,
  MAX_OUT_BYTES = 64,
  MAX_ATTR_REFS = 64,
  MAX_CONST_GLOBALS = 64,
  MAX_CONST_GLOBAL_BYTES = 256,
  MAX_INLINE_DEPTH = 8,
  MAX_INLINE_CALLS = 64
};

typedef enum { CC_CCC = 0, CC_FASTCC = 1, CC_COLDCC = 2 } cconv_t;

/* ---------- arena: every allocation is released at exit, on success and on error ---------- */

typedef struct arena_chunk {
  struct arena_chunk *next;
  /* The block handed out: aligned for every type stored here, u128 included (the structures
     holding constants need 16 bytes; the header alone gave 8). */
  _Alignas(u128) unsigned char data[];
} arena_chunk_t;

static arena_chunk_t *g_arena;

static void arena_release(void) {
  while (g_arena != NULL) {
    arena_chunk_t *next = g_arena->next;
    free(g_arena);
    g_arena = next;
  }
}

static void fail_exit(void) {
  arena_release();
#ifdef PEQUIV_FUZZ
  longjmp(g_fuzz_jmp, 1);
#else
  exit(2);
#endif
}

static void *arena_alloc(size_t size) {
  if (size > (size_t)64 * 1024 * 1024) {
    fprintf(stderr, "unsupported: allocation too large\n");
    fail_exit();
  }
  size_t align = _Alignof(arena_chunk_t);
  size_t total = (sizeof(arena_chunk_t) + size + align - 1) / align * align;
  arena_chunk_t *chunk = aligned_alloc(align, total);
  if (chunk == NULL) {
    fprintf(stderr, "unsupported: out of memory\n");
    fail_exit();
  }
  chunk->next = g_arena;
  g_arena = chunk;
  memset(chunk->data, 0, size);
  return chunk->data;
}

static char *arena_strndup(const char *text, size_t len) {
  char *copy = arena_alloc(len + 1);
  memcpy(copy, text, len);
  return copy;
}

/* ---------- diagnostics ---------- */

static const char *g_file = "";

static void unsupported(int line, const char *fmt, ...) {
#ifdef PEQUIV_FUZZ
  (void)line;
  (void)fmt;
#else
  va_list args;
  fprintf(stderr, "unsupported: %s:%d: ", g_file, line);
  va_start(args, fmt);
  vfprintf(stderr, fmt, args);
  va_end(args);
  fputc('\n', stderr);
#endif
  fail_exit();
}

/* ---------- string builder ---------- */

typedef struct {
  char *text;
  size_t len;
  size_t cap;
} sb_t;

static void sb_reserve(sb_t *sb, size_t extra) {
  if (sb->len + extra + 1 <= sb->cap) {
    return;
  }
  size_t cap = sb->cap == 0 ? 256 : sb->cap;
  while (cap < sb->len + extra + 1) {
    cap *= 2;
  }
  char *grown = arena_alloc(cap);
  if (sb->len > 0) {
    memcpy(grown, sb->text, sb->len);
  }
  sb->text = grown;
  sb->cap = cap;
}

static void sb_add(sb_t *sb, const char *fmt, ...) {
  va_list args;
  va_start(args, fmt);
  int need = vsnprintf(NULL, 0, fmt, args);
  va_end(args);
  if (need < 0) {
    unsupported(0, "formatting failed");
  }
  sb_reserve(sb, (size_t)need);
  va_start(args, fmt);
  vsnprintf(sb->text + sb->len, (size_t)need + 1, fmt, args);
  va_end(args);
  sb->len += (size_t)need;
}

static const char *sb_text(sb_t *sb) {
  sb_reserve(sb, 0);
  return sb->text;
}

static char *fmt_text(const char *fmt, ...) {
  va_list args;
  va_start(args, fmt);
  int need = vsnprintf(NULL, 0, fmt, args);
  va_end(args);
  if (need < 0) {
    unsupported(0, "formatting failed");
  }
  char *text = arena_alloc((size_t)need + 1);
  va_start(args, fmt);
  vsnprintf(text, (size_t)need + 1, fmt, args);
  va_end(args);
  return text;
}

/* ---------- types ---------- */

typedef enum { TY_INT, TY_VEC, TY_PTR } ty_kind_t;

typedef struct {
  ty_kind_t kind;
  uint32_t lanes; /* 1 for TY_INT */
  uint32_t bits;  /* bits per lane */
  bool is_float;  /* true for IEEE 754 binary64 `double` (bits == 64, lanes == 1) */
} ty_t;

static bool ty_eq(ty_t a, ty_t b) {
  return a.kind == b.kind && a.lanes == b.lanes && a.bits == b.bits && a.is_float == b.is_float;
}

static uint32_t ty_total_bits(ty_t ty) {
  return ty.lanes * ty.bits;
}

static const char *ty_name(ty_t ty) {
  if (ty.kind == TY_PTR) {
    return "ptr";
  }
  if (ty.is_float) {
    return "double";
  }
  if (ty.kind == TY_VEC) {
    return fmt_text("<%u x i%u>", ty.lanes, ty.bits);
  }
  return fmt_text("i%u", ty.bits);
}

/* ---------- operands and instructions ---------- */

typedef struct {
  const char *ref; /* SSA name including '%', or NULL for a constant */
  const char *lit; /* SMT literal when ref == NULL */
  const u128 *lane_value; /* numeric lanes of a constant, lane 0 first */
  uint32_t lane_count;
} opnd_t;

typedef enum {
  OP_ADD,
  OP_SUB,
  OP_MUL,
  OP_AND,
  OP_OR,
  OP_XOR,
  OP_SHL,
  OP_LSHR,
  OP_ASHR,
  /* llvm.{u,s}{max,min} and llvm.{u,s}{add,sub}.sat: binary operators without flags.
     They follow OP_ASHR so that the binary-operator tables index them too. */
  OP_UMAX,
  OP_UMIN,
  OP_SMAX,
  OP_SMIN,
  OP_UADDSAT,
  OP_USUBSAT,
  OP_SADDSAT,
  OP_SSUBSAT,
  OP_ICMP,
  OP_FCMP,
  OP_ZEXT,
  OP_SEXT,
  OP_TRUNC,
  OP_BITCAST,
  OP_SELECT,
  OP_LOAD,
  OP_GEP,
  OP_PHI,
  OP_CTTZ,
  OP_REDUCE,
  OP_UN,   /* llvm.bswap, llvm.ctpop, llvm.abs: un_op indexes un_names */
  OP_FSH,  /* llvm.fshl (fsh_left) and llvm.fshr on scalars: a, b, c */
  OP_CMP3, /* llvm.ucmp and llvm.scmp (cmp3_signed): src_ty operands, ty result */
  OP_CRC,  /* llvm.aarch64.crc32[c]{b,h,w,x}, llvm.x86.sse42.crc32.*: a of type ty, b of type src_ty */
  OP_DIV,  /* udiv, sdiv, urem, srem (div_signed, div_rem; exact) on scalar integers */
  OP_TBL,  /* llvm.aarch64.neon.tbl1..tbl4: tables tbl[0..tbl_count) of <16 x i8>, index a of type ty */
  OP_ALLOCA, /* a local object of alloca_size bytes aligned to 2^load_lg (checked path only) */
  OP_STORE,  /* store of a (type ty) through the pointer b, align 2^load_lg; no dst */
  OP_LIFE,   /* llvm.lifetime.start (life_start) or .end on the pointer a, life_size bytes; no dst */
  OP_FREEZE,
  OP_OVF,     /* call { iN, i1 } @llvm.{u,s}{add,sub,mul}.with.overflow.iN (lowered before emit) */
  OP_EXTRACT, /* extractvalue { iN, i1 } %ovf, 0|1 (lowered before emit) */
  OP_INSERTELEMENT, /* insertelement <N x iW> <vec>, iW <elt>, iK <idx> (lowered before emit) */
  OP_EXTRACTELEMENT, /* extractelement <N x iW> <vec>, iK <idx> (lowered before emit) */
  OP_SHUFFLEVECTOR, /* shufflevector <N x iW> <v1>, <N x iW> <v2>, <M x i32> <mask> (lowered before emit) */
  OP_PTESTZ,  /* call i32 @llvm.x86.avx.ptestz.256(<4 x i64>, <4 x i64>) (lowered before emit) */
  OP_PTERNLOG, /* call <L x iW> @llvm.x86.avx512.pternlog.{d,q}.{128,256,512} (lowered before emit) */
  OP_ADDP, /* call <L x iW> @llvm.aarch64.neon.addp.vLiW(<L x iW>, <L x iW>) (lowered before emit) */
  OP_DOT,  /* call <L x i32> @llvm.aarch64.neon.{sdot,udot}.vLi32.v4Li8 (lowered before emit) */
  OP_MEMSET,  /* call void @llvm.memset.p0.{i64,i32}(ptr, i8, len, i1 false) (lowered before emit) */
  OP_USER_CALL, /* call <int_ty> @internal_helper(...) (inlined before lowering) */
  OP_BR,
  OP_CONDBR,
  OP_SWITCH,
  OP_RET
} op_t;

typedef struct {
  bool present;
  uint32_t bits;
  u128 lo;
  u128 hi;
} range_t;

typedef struct {
  op_t op;
  int line;
  const char *dst;
  ty_t ty;     /* result type */
  ty_t src_ty; /* operand type of icmp, casts, select arms; condition type lives in cond_ty */
  ty_t cond_ty;
  opnd_t a, b, c;
  bool nuw, nsw, exact, disjoint, nneg, samesign;
  const char *pred;
  int fpred;     /* index into fpred_names for OP_FCMP */
  int ovf_kind;  /* 0=uadd, 1=sadd, 2=usub, 3=ssub, 4=umul, 5=smul for OP_OVF; 0|1 index for OP_EXTRACT */
  uint32_t vec_lane; /* constant lane index for OP_INSERTELEMENT / uniform mask index for OP_SHUFFLEVECTOR */
  uint32_t *shuf_mask; /* non-uniform constant mask (length ty.lanes) for OP_SHUFFLEVECTOR, or NULL if uniform */
  uint8_t pternlog_imm; /* 8-bit truth table immediate for OP_PTERNLOG */
  bool dot_signed;   /* true for sdot, false for udot (OP_DOT) */
  bool a_poison;     /* OP_INSERTELEMENT base or OP_SHUFFLEVECTOR v1 is poison/undef */
  bool b_poison;     /* OP_SHUFFLEVECTOR v2 is poison/undef */
  const char *global_name; /* @name for constant global array GEP or direct load (lowered before emit) */
  uint32_t global_gep_len; /* N in getelementptr [N x i8], ptr @name, 0, idx; 0 for i8 element GEP or direct load */
  uint32_t memset_len;     /* constant byte length for OP_MEMSET */
  bool is_tail_call;       /* tail call marker on OP_MEMSET (carried to lowered OP_STORE for alloca check) */
  bool zero_is_poison; /* also is_int_min_poison of llvm.abs */
  int reduce_op; /* index into reduce_names */
  int un_op;     /* index into un_names */
  bool fsh_left;
  bool cmp3_signed;
  uint32_t crc_poly; /* the reflected polynomial */
  uint32_t crc_fed;  /* data bits taken from b, least significant first */
  bool div_signed;
  bool div_rem;
  range_t result_range;
  range_t arg_range;
  bool result_noundef;
  bool arg_noundef[3];
  bool tbl_noundef[4];
  uint64_t gep_offset;
  bool gep_var;       /* variable index (operand b, type src_ty) */
  uint32_t gep_shift; /* log2 of the element size of a variable index */
  bool inbounds;
  bool nusw;
  uint32_t load_lg; /* log2 of the alignment of a load, a store or an alloca */
  uint32_t alloca_size; /* bytes of an alloca */
  bool alloca_live;     /* the alloca has no llvm.lifetime.start, so it is alive from the start */
  bool life_start;
  uint64_t life_size;
  /* The local object a pointer addresses: the index of its alloca in fn->ins plus 1, or 0 for the
     input buffer (resolve_slots). On a load or a store, the object accessed. */
  int slot1;
  opnd_t tbl[4];
  int tbl_count;
  int incoming_count;
  opnd_t *incoming;
  const char **incoming_label;
  const char *callee_name; /* callee name without leading '@' for OP_USER_CALL */
  cconv_t call_cconv;
  int call_attr_group_count;
  uint32_t *call_attr_groups;
  int call_arg_count;
  ty_t *call_arg_ty;       /* array of call_arg_count types for OP_USER_CALL */
  opnd_t *call_args;       /* array of call_arg_count operands for OP_USER_CALL */
  bool *call_arg_noundef;  /* array of call_arg_count noundef flags for OP_USER_CALL */
  bool *call_arg_readonly; /* array of call_arg_count readonly flags for OP_USER_CALL */
  bool *call_arg_readnone; /* array of call_arg_count readnone flags for OP_USER_CALL */
  bool *call_arg_noalias;  /* array of call_arg_count noalias flags for OP_USER_CALL */
  const char *target_true; /* br target, condbr true target, switch default */
  const char *target_false;
  int case_count;
  const char **case_value; /* SMT literals */
  u128 *case_number;
  const char **case_label;
} ins_t;

typedef struct {
  const char *label;
  int first;
  int count;
  int label_line;
} block_t;

typedef struct {
  ty_t ty;
  const char *name;
  bool is_noundef;
  bool is_readonly;
  bool is_readnone;
  bool is_noalias;
} arg_t;

typedef enum { OUT_INIT_POISON = 0, OUT_INIT_ZERO = 1, OUT_INIT_SYMBOLIC = 2 } out_init_t;

typedef struct {
  int param;          /* 0-based parameter index for writable output buffer, or -1 */
  uint32_t bytes;     /* output buffer size in bytes (0 = disabled, 1..MAX_OUT_BYTES) */
  out_init_t init;    /* poison = uninitialized, zero = zero-initialized, symbolic = arbitrary initial bytes */
} out_cfg_t;

typedef struct {
  const char *name; /* includes leading '@' */
  uint32_t len;     /* 1..MAX_CONST_GLOBAL_BYTES */
  uint8_t *bytes;
  bool ambiguous;   /* true if redefined; refused if referenced */
} const_global_t;

typedef struct {
  const char *name;
  int line;
  cconv_t cconv;
  bool is_local_linkage; /* true if defined with `internal` or `private` linkage */
  bool ret_noundef;      /* true if return attributes include `noundef` */
  ty_t ret_ty;
  bool ret_void;
  range_t ret_range;
  arg_t args[MAX_ARGS];
  int arg_count;
  ins_t *ins;
  int ins_count;
  block_t *blocks;
  int block_count;
  const_global_t const_globals[MAX_CONST_GLOBALS];
  int const_global_count;
  bool forbids_argmem_read;
  bool forbids_argmem_write;
  int out_param;
  uint32_t out_bytes;
  out_init_t out_init;
  bool out_writeonly;
  bool out_readonly;
  bool in_readnone;
  bool out_readnone;
  int returned_param; /* 0-based parameter index with `returned` attribute, or -1 */
  uint32_t attr_groups[MAX_ATTR_REFS];
  int attr_group_lines[MAX_ATTR_REFS];
  bool attr_group_is_call[MAX_ATTR_REFS];
  bool attr_group_is_memset[MAX_ATTR_REFS];
  int attr_group_count;
} fn_t;

static out_cfg_t g_out_cfg = {-1, 0, OUT_INIT_POISON};

/* ---------- reading and tokenizing ---------- */

typedef struct {
  char **tok;
  int count;
  int pos;
  int line;
  bool has_quoted_name; /* a %"..." or @"..." name, which this translator does not accept */
} cur_t;

static bool is_word_char(char ch) {
  return (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || (ch >= '0' && ch <= '9') || ch == '.' ||
         ch == '_' || ch == '$' || ch == '-';
}

static void check_input_bytes(const char *text, size_t len) {
  if (len > MAX_FILE_BYTES) {
    unsupported(0, "file is larger than %d bytes", MAX_FILE_BYTES);
  }
  int line = 1;
  for (size_t i = 0; i < len; i++) {
    unsigned char ch = (unsigned char)text[i];
    if (ch == '\n') {
      line++;
    } else if ((ch < 0x20 && ch != '\t' && ch != '\r') || ch == 0x7F) {
      unsupported(line, "control character 0x%02x in input", ch);
    }
  }
}

static char *read_file(const char *path, size_t *out_len) {
  FILE *fp = fopen(path, "rb");
  if (fp == NULL) {
    unsupported(0, "cannot open file");
  }
  char *text = arena_alloc(MAX_FILE_BYTES + 1);
  size_t len = fread(text, 1, MAX_FILE_BYTES + 1, fp);
  bool read_error = ferror(fp) != 0;
  fclose(fp);
  if (read_error) {
    unsupported(0, "cannot read file");
  }
  check_input_bytes(text, len);
  *out_len = len;
  return text;
}

/* Split one line into tokens. A ';' starts a comment. */
static cur_t tokenize(const char *text, size_t len, int line) {
  cur_t cur = {arena_alloc(sizeof(char *) * 64), 0, 0, line, false};
  int cap = 64;
  size_t i = 0;
  while (i < len) {
    char ch = text[i];
    if (ch == ' ' || ch == '\t' || ch == '\r') {
      i++;
      continue;
    }
    if (ch == ';') {
      break;
    }
    size_t start = i;
    if (ch == '"') {
      i++;
      while (i < len && text[i] != '"') {
        i++;
      }
      if (i == len) {
        unsupported(line, "unterminated string");
      }
      i++;
    } else if (ch == '%' || ch == '@' || ch == '!') {
      i++;
      if (i < len && text[i] == '"' && ch != '!') {
        /* Reported only if the line belongs to the requested function. */
        cur.has_quoted_name = true;
      }
      while (i < len && is_word_char(text[i])) {
        i++;
      }
    } else if (is_word_char(ch)) {
      while (i < len && is_word_char(text[i])) {
        i++;
      }
    } else {
      i++;
    }
    if (cur.count == MAX_TOKENS) {
      unsupported(line, "more than %d tokens on one line", MAX_TOKENS);
    }
    if (cur.count == cap) {
      char **grown = arena_alloc(sizeof(char *) * (size_t)cap * 2);
      memcpy(grown, cur.tok, sizeof(char *) * (size_t)cap);
      cur.tok = grown;
      cap *= 2;
    }
    cur.tok[cur.count++] = arena_strndup(text + start, i - start);
  }
  return cur;
}

static const char *peek(const cur_t *cur) {
  return cur->pos < cur->count ? cur->tok[cur->pos] : "";
}

static const char *next_tok(cur_t *cur) {
  if (cur->pos >= cur->count) {
    unsupported(cur->line, "unexpected end of line");
  }
  return cur->tok[cur->pos++];
}

static bool accept(cur_t *cur, const char *word) {
  if (strcmp(peek(cur), word) == 0) {
    cur->pos++;
    return true;
  }
  return false;
}

static void expect(cur_t *cur, const char *word) {
  if (!accept(cur, word)) {
    unsupported(cur->line, "expected '%s' but found '%s'", word, peek(cur));
  }
}

static bool all_digits(const char *text) {
  if (*text == '\0') {
    return false;
  }
  for (const char *p = text; *p != '\0'; p++) {
    if (*p < '0' || *p > '9') {
      return false;
    }
  }
  return true;
}

/* Parse a decimal number that fits in 32 bits (lane counts, widths, alignments). */
static uint32_t parse_small(cur_t *cur, const char *what) {
  const char *text = next_tok(cur);
  if (!all_digits(text) || strlen(text) > 9) {
    unsupported(cur->line, "expected %s but found '%s'", what, text);
  }
  return (uint32_t)strtoul(text, NULL, 10);
}

#include "attributes.h"

static u128 mask_bits(uint32_t bits) {
  return bits >= 128 ? ~(u128)0 : (((u128)1 << bits) - 1);
}

/* Decimal text of a 128-bit value (no printf conversion exists for it). */
static const char *u128_text(u128 value) {
  char buf[40];
  int pos = (int)sizeof(buf) - 1;
  buf[pos] = '\0';
  do {
    buf[--pos] = (char)('0' + (int)(value % 10));
    value /= 10;
  } while (value != 0);
  return fmt_text("%s", buf + pos);
}

/* Parse an integer constant of the given width and reduce it modulo 2^bits. */
static u128 parse_int_const(cur_t *cur, uint32_t bits) {
  const char *text = next_tok(cur);
  if (strcmp(text, "true") == 0 || strcmp(text, "false") == 0) {
    if (bits != 1) {
      unsupported(cur->line, "'%s' used with type i%u", text, bits);
    }
    return text[0] == 't' ? 1 : 0;
  }
  bool negative = text[0] == '-';
  const char *digits = negative ? text + 1 : text;
  if (!all_digits(digits) || strlen(digits) > 39) {
    unsupported(cur->line, "expected an integer constant but found '%s'", text);
  }
  u128 value = 0;
  for (const char *p = digits; *p != '\0'; p++) {
    u128 digit = (u128)(*p - '0');
    if (value > (~(u128)0 - digit) / 10) {
      unsupported(cur->line, "integer constant '%s' does not fit in i%u", text, bits);
    }
    value = value * 10 + digit;
  }
  /* The constant must fit the type, as an unsigned or a negative signed value. */
  bool fits = negative ? value <= ((u128)1 << (bits - 1)) : value <= mask_bits(bits);
  if (!fits) {
    unsupported(cur->line, "integer constant '%s' does not fit in i%u", text, bits);
  }
  if (negative) {
    value = (u128)0 - value;
  }
  return value & mask_bits(bits);
}

static const char *bv_lit(uint32_t bits, u128 value) {
  return fmt_text("(_ bv%s %u)", u128_text(value & mask_bits(bits)), bits);
}

static ty_t parse_int_type(cur_t *cur) {
  const char *text = next_tok(cur);
  if (text[0] != 'i' || !all_digits(text + 1) || strlen(text) > 5) {
    unsupported(cur->line, "expected an integer type but found '%s'", text);
  }
  unsigned long bits = strtoul(text + 1, NULL, 10);
  if (bits < 1 || bits > MAX_SCALAR_BITS) {
    unsupported(cur->line, "integer type %s is outside i1..i%d", text, MAX_SCALAR_BITS);
  }
  ty_t ty = {TY_INT, 1, (uint32_t)bits, false};
  return ty;
}

static u128 parse_f64_const(cur_t *cur) {
  const char *text = next_tok(cur);
  uint64_t bits = 0;
  if (text[0] == '0' && (text[1] == 'x' || text[1] == 'X') && text[2] != '\0') {
    const char *hex = text + 2;
    size_t hlen = strlen(hex);
    if (hlen == 0 || hlen > 16) {
      unsupported(cur->line, "invalid hex double constant '%s'", text);
    }
    for (size_t i = 0; i < hlen; i++) {
      char c = hex[i];
      bool ok = (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F');
      if (!ok) {
        unsupported(cur->line, "invalid hex double constant '%s'", text);
      }
    }
    char *end = NULL;
    bits = (uint64_t)strtoull(hex, &end, 16);
    if (end != hex + hlen) {
      unsupported(cur->line, "invalid hex double constant '%s'", text);
    }
    return (u128)bits;
  }
  /* Decimal/scientific float literal; tokenize splits '+' after 'e'/'E'. */
  if (!(text[0] == '-' || (text[0] >= '0' && text[0] <= '9'))) {
    unsupported(cur->line, "invalid double constant '%s'", text);
  }
  sb_t buf = {0};
  sb_add(&buf, "%s", text);
  size_t tlen = strlen(text);
  if (tlen > 0 && (text[tlen - 1] == 'e' || text[tlen - 1] == 'E') && strcmp(peek(cur), "+") == 0) {
    cur->pos++;
    sb_add(&buf, "+%s", next_tok(cur));
  }
  const char *s = sb_text(&buf);
  char *end = NULL;
  double val = strtod(s, &end);
  if (end == s || *end != '\0') {
    unsupported(cur->line, "invalid double constant '%s'", s);
  }
  memcpy(&bits, &val, sizeof(bits));
  return (u128)bits;
}

static ty_t parse_type(cur_t *cur) {
  if (accept(cur, "ptr")) {
    ty_t ty = {TY_PTR, 1, 0, false};
    return ty;
  }
  if (accept(cur, "double")) {
    ty_t ty = {TY_INT, 1, 64, true};
    return ty;
  }
  if (accept(cur, "<")) {
    uint32_t lanes = parse_small(cur, "a lane count");
    if (lanes < 1 || lanes > MAX_LANES) {
      unsupported(cur->line, "vector lane count %u is outside 1..%d", lanes, MAX_LANES);
    }
    expect(cur, "x");
    ty_t lane = parse_int_type(cur);
    expect(cur, ">");
    ty_t ty = {TY_VEC, lanes, lane.bits, false};
    return ty;
  }
  return parse_int_type(cur);
}

static opnd_t parse_operand(cur_t *cur, ty_t ty) {
  opnd_t opnd = {NULL, NULL, NULL, 0};
  const char *text = peek(cur);
  if (text[0] == '%') {
    opnd.ref = next_tok(cur);
    if (opnd.ref[1] == '\0') {
      unsupported(cur->line, "empty value name");
    }
    return opnd;
  }
  if (strcmp(text, "undef") == 0 || strcmp(text, "poison") == 0) {
    unsupported(cur->line, "'%s' operands are not supported", text);
  }
  if (ty.kind == TY_PTR) {
    unsupported(cur->line, "pointer operand must be a value, found '%s'", text);
  }
  if (ty.kind == TY_INT) {
    u128 *value = arena_alloc(sizeof(u128));
    *value = ty.is_float ? parse_f64_const(cur) : parse_int_const(cur, ty.bits);
    opnd.lit = bv_lit(ty.bits, *value);
    opnd.lane_value = value;
    opnd.lane_count = 1;
    return opnd;
  }
  ty_t lane_ty = {TY_INT, 1, ty.bits, false};
  const char **lanes = arena_alloc(sizeof(char *) * ty.lanes);
  u128 *lane_value = arena_alloc(sizeof(u128) * ty.lanes);
  opnd.lane_value = lane_value;
  opnd.lane_count = ty.lanes;
  if (accept(cur, "zeroinitializer")) {
    for (uint32_t i = 0; i < ty.lanes; i++) {
      lanes[i] = bv_lit(ty.bits, 0);
    }
  } else if (accept(cur, "splat")) {
    expect(cur, "(");
    if (!ty_eq(parse_int_type(cur), lane_ty)) {
      unsupported(cur->line, "splat lane type does not match %s", ty_name(ty));
    }
    u128 value = parse_int_const(cur, ty.bits);
    const char *lit = bv_lit(ty.bits, value);
    expect(cur, ")");
    for (uint32_t i = 0; i < ty.lanes; i++) {
      lanes[i] = lit;
      lane_value[i] = value;
    }
  } else if (accept(cur, "<")) {
    for (uint32_t i = 0; i < ty.lanes; i++) {
      if (i > 0) {
        expect(cur, ",");
      }
      if (!ty_eq(parse_int_type(cur), lane_ty)) {
        unsupported(cur->line, "vector constant lane type does not match %s", ty_name(ty));
      }
      if (strcmp(peek(cur), "undef") == 0 || strcmp(peek(cur), "poison") == 0) {
        unsupported(cur->line, "'%s' operands are not supported", peek(cur));
      }
      lane_value[i] = parse_int_const(cur, ty.bits);
      lanes[i] = bv_lit(ty.bits, lane_value[i]);
    }
    expect(cur, ">");
  } else {
    unsupported(cur->line, "unsupported vector operand '%s'", text);
  }
  if (ty.lanes == 1) {
    opnd.lit = lanes[0];
    return opnd;
  }
  sb_t sb = {0};
  sb_add(&sb, "(concat");
  for (uint32_t i = ty.lanes; i > 0; i--) {
    sb_add(&sb, " %s", lanes[i - 1]);
  }
  sb_add(&sb, ")");
  opnd.lit = sb_text(&sb);
  return opnd;
}

/* range(iN lo, hi): the value is poison unless it lies in the wrapping interval [lo, hi). */
static range_t parse_range(cur_t *cur) {
  range_t range = {true, 0, 0, 0};
  expect(cur, "(");
  range.bits = parse_int_type(cur).bits;
  range.lo = parse_int_const(cur, range.bits);
  expect(cur, ",");
  range.hi = parse_int_const(cur, range.bits);
  expect(cur, ")");
  if (range.lo == range.hi) {
    unsupported(cur->line, "range with equal bounds is not supported");
  }
  return range;
}

static const char *parse_label_ref(cur_t *cur) {
  expect(cur, "label");
  const char *text = next_tok(cur);
  if (text[0] != '%' || text[1] == '\0') {
    unsupported(cur->line, "expected a label but found '%s'", text);
  }
  return text + 1;
}

/* After an instruction only harmless metadata may follow.
   !tbaa is NOT harmless: conflicting TBAA tags on overlapping accesses are UB in LLVM,
   so !tbaa is refused unless the C code is compiled with -fno-strict-aliasing. */
static void parse_trailer_ex(cur_t *cur, fn_t *fn, bool is_memset, ins_t *call_ins) {
  static const char *const harmless[] = {"!llvm.loop", "!prof", "!dbg"};
  while (cur->pos < cur->count) {
    if (accept(cur, "#")) {
      uint32_t id = parse_small(cur, "an attribute group number");
      record_attr_group_ref(fn, id, cur->line, true, is_memset);
      if (call_ins != NULL) {
        if (call_ins->call_attr_groups == NULL) {
          call_ins->call_attr_groups = arena_alloc(sizeof(uint32_t) * MAX_ATTR_REFS);
        }
        if (call_ins->call_attr_group_count >= MAX_ATTR_REFS) {
          unsupported(cur->line, "call has more than %d attribute group references", MAX_ATTR_REFS);
        }
        call_ins->call_attr_groups[call_ins->call_attr_group_count++] = id;
      }
      continue;
    }
    expect(cur, ",");
    const char *kind = next_tok(cur);
    if (strcmp(kind, "!tbaa") == 0) {
      unsupported(cur->line, "!tbaa metadata is not modelled (compile with -fno-strict-aliasing)");
    }
    bool known = false;
    for (size_t i = 0; i < sizeof(harmless) / sizeof(harmless[0]); i++) {
      known = known || strcmp(kind, harmless[i]) == 0;
    }
    if (!known) {
      unsupported(cur->line, "unsupported trailing token '%s'", kind);
    }
    const char *node = next_tok(cur);
    if (node[0] != '!' || !all_digits(node + 1)) {
      unsupported(cur->line, "expected a metadata node but found '%s'", node);
    }
  }
}

static void parse_trailer(cur_t *cur, fn_t *fn) { parse_trailer_ex(cur, fn, false, NULL); }

static bool binop_from_name(const char *name, op_t *op) {
  static const struct {
    const char *name;
    op_t op;
  } table[] = {{"add", OP_ADD}, {"sub", OP_SUB},   {"mul", OP_MUL},   {"and", OP_AND},  {"or", OP_OR},
               {"xor", OP_XOR}, {"shl", OP_SHL},   {"lshr", OP_LSHR}, {"ashr", OP_ASHR}};
  for (size_t i = 0; i < sizeof(table) / sizeof(table[0]); i++) {
    if (strcmp(name, table[i].name) == 0) {
      *op = table[i].op;
      return true;
    }
  }
  return false;
}

static void parse_binop(cur_t *cur, ins_t *ins) {
  for (;;) {
    if (accept(cur, "nuw")) {
      ins->nuw = true;
    } else if (accept(cur, "nsw")) {
      ins->nsw = true;
    } else if (accept(cur, "exact")) {
      ins->exact = true;
    } else if (accept(cur, "disjoint")) {
      ins->disjoint = true;
    } else {
      break;
    }
  }
  bool wraps = ins->op == OP_ADD || ins->op == OP_SUB || ins->op == OP_MUL || ins->op == OP_SHL;
  bool shifts_right = ins->op == OP_LSHR || ins->op == OP_ASHR;
  if (((ins->nuw || ins->nsw) && !wraps) || (ins->exact && !shifts_right) || (ins->disjoint && ins->op != OP_OR)) {
    unsupported(cur->line, "flag does not apply to this instruction");
  }
  ins->ty = parse_type(cur);
  if (ins->ty.kind == TY_PTR || ins->ty.is_float) {
    unsupported(cur->line, "integer arithmetic on a non-integer type");
  }
  ins->a = parse_operand(cur, ins->ty);
  expect(cur, ",");
  ins->b = parse_operand(cur, ins->ty);
}

/* udiv/sdiv/urem/srem: scalar integers only. Kept apart from the other binary operators because a
   division can be undefined (PEquiv.IR.IDiv). */
static bool div_from_name(const char *name, ins_t *ins) {
  if (strcmp(name, "udiv") != 0 && strcmp(name, "sdiv") != 0 && strcmp(name, "urem") != 0 && strcmp(name, "srem") != 0) {
    return false;
  }
  ins->op = OP_DIV;
  ins->div_signed = name[0] == 's';
  ins->div_rem = name[1] == 'r';
  return true;
}

static void parse_div(cur_t *cur, ins_t *ins) {
  if (accept(cur, "exact")) {
    if (ins->div_rem) {
      unsupported(cur->line, "flag does not apply to this instruction");
    }
    ins->exact = true;
  }
  ins->ty = parse_type(cur);
  if (ins->ty.kind != TY_INT || ins->ty.lanes != 1 || ins->ty.is_float) {
    unsupported(cur->line, "division is only supported on scalar integers");
  }
  ins->a = parse_operand(cur, ins->ty);
  expect(cur, ",");
  ins->b = parse_operand(cur, ins->ty);
}

static void parse_icmp(cur_t *cur, ins_t *ins) {
  static const char *const preds[] = {"eq", "ne", "ugt", "uge", "ult", "ule", "sgt", "sge", "slt", "sle"};
  ins->samesign = accept(cur, "samesign");
  const char *pred = next_tok(cur);
  for (size_t i = 0; i < sizeof(preds) / sizeof(preds[0]); i++) {
    if (strcmp(pred, preds[i]) == 0) {
      ins->pred = preds[i];
    }
  }
  if (ins->pred == NULL) {
    unsupported(cur->line, "unsupported icmp predicate '%s'", pred);
  }
  ins->src_ty = parse_type(cur);
  if (ins->src_ty.is_float) {
    unsupported(cur->line, "icmp on floating-point type is not supported");
  }
  /* Pointers are offsets from the buffer's base; only comparisons whose result does not
     depend on the base address are in the subset (PEquiv.Sem.cmp_ptr). */
  if (ins->src_ty.kind == TY_PTR && (ins->samesign || ins->pred[0] == 's')) {
    unsupported(cur->line, "signed or samesign icmp on pointers is not supported");
  }
  ins->a = parse_operand(cur, ins->src_ty);
  expect(cur, ",");
  ins->b = parse_operand(cur, ins->src_ty);
  ins->ty = ins->src_ty;
  ins->ty.bits = 1;
}

static const char *const fpred_names[] = {"false", "oeq", "ogt", "oge", "olt", "ole", "one", "ord",
                                          "ueq",   "ugt", "uge", "ult", "ule", "une", "uno", "true"};
static const char *const fpred_fstar[] = {"FFalse", "FOeq", "FOgt", "FOge", "FOlt", "FOle", "FOne", "FOrd",
                                          "FUeq",   "FUgt", "FUge", "FUlt", "FUle", "FUne", "FUno", "FTrue"};

static void parse_fcmp(cur_t *cur, ins_t *ins) {
  const char *pred = next_tok(cur);
  ins->fpred = -1;
  for (int i = 0; i < 16; i++) {
    if (strcmp(pred, fpred_names[i]) == 0) {
      ins->fpred = i;
      break;
    }
  }
  if (ins->fpred < 0) {
    unsupported(cur->line, "unsupported fcmp predicate or fast-math flag '%s'", pred);
  }
  ins->src_ty = parse_type(cur);
  if (!ins->src_ty.is_float || ins->src_ty.bits != 64) {
    unsupported(cur->line, "fcmp is only supported on scalar double");
  }
  ins->a = parse_operand(cur, ins->src_ty);
  expect(cur, ",");
  ins->b = parse_operand(cur, ins->src_ty);
  ins->ty = (ty_t){TY_INT, 1, 1, false};
}

static void parse_cast(cur_t *cur, ins_t *ins) {
  for (;;) {
    if (ins->op == OP_ZEXT && accept(cur, "nneg")) {
      ins->nneg = true;
    } else if (ins->op == OP_TRUNC && accept(cur, "nuw")) {
      ins->nuw = true;
    } else if (ins->op == OP_TRUNC && accept(cur, "nsw")) {
      ins->nsw = true;
    } else {
      break;
    }
  }
  ins->src_ty = parse_type(cur);
  ins->a = parse_operand(cur, ins->src_ty);
  expect(cur, "to");
  ins->ty = parse_type(cur);
  if (ins->src_ty.kind == TY_PTR || ins->ty.kind == TY_PTR) {
    unsupported(cur->line, "casts involving pointers are not supported");
  }
  if (ins->op == OP_BITCAST) {
    if (ty_total_bits(ins->src_ty) != ty_total_bits(ins->ty)) {
      unsupported(cur->line, "bitcast between types of different size");
    }
    if (ty_total_bits(ins->ty) > MAX_SCALAR_BITS && ins->ty.kind == TY_INT) {
      unsupported(cur->line, "bitcast result type is too wide");
    }
    return;
  }
  bool widening = ins->op != OP_TRUNC;
  if (ins->src_ty.is_float || ins->ty.is_float || ins->src_ty.kind != ins->ty.kind ||
      ins->src_ty.lanes != ins->ty.lanes ||
      (widening ? ins->src_ty.bits >= ins->ty.bits : ins->src_ty.bits <= ins->ty.bits)) {
    unsupported(cur->line, "cast between incompatible types %s and %s", ty_name(ins->src_ty), ty_name(ins->ty));
  }
}

static void parse_select(cur_t *cur, ins_t *ins) {
  ins->cond_ty = parse_type(cur);
  ins->c = parse_operand(cur, ins->cond_ty);
  expect(cur, ",");
  ins->ty = parse_type(cur);
  ins->a = parse_operand(cur, ins->ty);
  expect(cur, ",");
  if (!ty_eq(parse_type(cur), ins->ty)) {
    unsupported(cur->line, "select arms have different types");
  }
  ins->b = parse_operand(cur, ins->ty);
  bool scalar_cond = ins->cond_ty.kind == TY_INT && ins->cond_ty.bits == 1;
  bool lane_cond = ins->cond_ty.kind == TY_VEC && ins->cond_ty.bits == 1 && ins->ty.kind == TY_VEC &&
                   ins->cond_ty.lanes == ins->ty.lanes;
  if (ins->ty.kind == TY_PTR || (!scalar_cond && !lane_cond)) {
    unsupported(cur->line, "unsupported select type combination");
  }
}

static void parse_load(cur_t *cur, ins_t *ins) {
  ins->ty = parse_type(cur);
  if (ins->ty.kind == TY_PTR || ins->ty.bits % 8 != 0) {
    unsupported(cur->line, "load of type %s is not supported", ty_name(ins->ty));
  }
  ty_t ptr_ty = {TY_PTR, 1, 0, false};
  expect(cur, ",");
  expect(cur, "ptr");
  if (peek(cur)[0] == '@') {
    const char *gname = next_tok(cur);
    if (gname[1] == '\0') {
      unsupported(cur->line, "empty global name");
    }
    ins->global_name = gname;
  } else {
    ins->a = parse_operand(cur, ptr_ty);
  }
  expect(cur, ",");
  expect(cur, "align");
  uint32_t align = parse_small(cur, "an alignment");
  /* The contract places the buffer at an address aligned to 16, so up to 16 the offset decides
     whether the load is aligned (PEquiv.Sem.load). */
  if (align == 0 || (align & (align - 1)) != 0 || align > 16) {
    unsupported(cur->line, "load with align %u; only powers of two up to 16 are supported", align);
  }
  while ((1U << ins->load_lg) < align) {
    ins->load_lg++;
  }
}

static void parse_gep(cur_t *cur, ins_t *ins) {
  for (;;) {
    if (accept(cur, "inbounds")) {
      ins->inbounds = true;
    } else if (accept(cur, "nuw")) {
      ins->nuw = true;
    } else if (accept(cur, "nusw")) {
      ins->nusw = true;
    } else {
      break;
    }
  }
  /* nuw promises that the unsigned address sum does not wrap; without inbounds
     that depends on the address of the buffer, which the model does not fix. */
  if (ins->nuw && !ins->inbounds) {
    unsupported(cur->line, "getelementptr nuw without inbounds is not supported");
  }
  /* nusw alone promises that the signed address sum does not wrap, which also depends on where the
     buffer lies; with inbounds it adds nothing to the bounds. */
  if (ins->nusw && !ins->inbounds) {
    unsupported(cur->line, "getelementptr nusw without inbounds is not supported");
  }
  ty_t ptr_ty = {TY_PTR, 1, 0, false};
  /* Constant global array GEP: getelementptr [inbounds] [nuw|nusw] [N x i8], ptr @name, i64 0, <idx_ty> <idx>. */
  if (accept(cur, "[")) {
    uint32_t arr_len = parse_small(cur, "an array length");
    expect(cur, "x");
    ty_t arr_elem = parse_int_type(cur);
    if (arr_elem.bits != 8) {
      unsupported(cur->line, "getelementptr array element type i%u is not supported (only i8)", arr_elem.bits);
    }
    expect(cur, "]");
    if (arr_len < 1 || arr_len > MAX_CONST_GLOBAL_BYTES) {
      unsupported(cur->line, "getelementptr array length %u is outside 1..%d", arr_len, MAX_CONST_GLOBAL_BYTES);
    }
    expect(cur, ",");
    expect(cur, "ptr");
    const char *gname = next_tok(cur);
    if (gname[0] != '@' || gname[1] == '\0') {
      unsupported(cur->line, "array getelementptr base must be a global symbol, found '%s'", gname);
    }
    expect(cur, ",");
    ty_t idx0_ty = parse_int_type(cur);
    if (peek(cur)[0] == '%' || parse_int_const(cur, idx0_ty.bits) != 0) {
      unsupported(cur->line, "array getelementptr first index must be constant 0");
    }
    expect(cur, ",");
    ty_t index_ty = parse_int_type(cur);
    ins->global_name = gname;
    ins->global_gep_len = arr_len;
    if (peek(cur)[0] == '%') {
      ins->gep_var = true;
      ins->src_ty = index_ty;
      ins->b = parse_operand(cur, index_ty);
    } else {
      if (peek(cur)[0] == '-') {
        unsupported(cur->line, "getelementptr index must be a non-negative constant");
      }
      u128 index = parse_int_const(cur, index_ty.bits);
      if ((index >> (index_ty.bits - 1)) & 1) {
        unsupported(cur->line, "getelementptr index must be a non-negative constant");
      }
      if (index > MAX_CONTRACT_BYTES) {
        unsupported(cur->line, "getelementptr index is too large");
      }
      ins->gep_offset = (uint64_t)index;
    }
    ins->ty = ptr_ty;
    return;
  }
  /* The step is the allocation size of the element type, which is its width in bytes for these
     types on both targets (i24 or i48 would be padded). */
  ty_t elem = parse_type(cur);
  if (elem.kind != TY_INT ||
      (elem.bits != 8 && elem.bits != 16 && elem.bits != 32 && elem.bits != 64 && elem.bits != 128)) {
    unsupported(cur->line, "getelementptr element type %s is not supported", ty_name(elem));
  }
  expect(cur, ",");
  expect(cur, "ptr");
  if (peek(cur)[0] == '@') {
    if (elem.bits != 8) {
      unsupported(cur->line, "global getelementptr with element type %s is not supported", ty_name(elem));
    }
    const char *gname = next_tok(cur);
    if (gname[1] == '\0') {
      unsupported(cur->line, "empty global name");
    }
    ins->global_name = gname;
  } else {
    ins->a = parse_operand(cur, ptr_ty);
  }
  expect(cur, ",");
  ty_t index_ty = parse_int_type(cur);
  if (peek(cur)[0] == '%') {
    if (elem.bits != 8 && index_ty.bits > 64) {
      unsupported(cur->line, "a scaled getelementptr index wider than 64 bits is not supported");
    }
    while ((8U << ins->gep_shift) < elem.bits) {
      ins->gep_shift++;
    }
    ins->gep_var = true;
    ins->src_ty = index_ty;
    ins->b = parse_operand(cur, index_ty);
    ins->ty = ptr_ty;
    return;
  }
  if (peek(cur)[0] == '-') {
    unsupported(cur->line, "getelementptr index must be a non-negative constant");
  }
  u128 index = parse_int_const(cur, index_ty.bits);
  /* LLVM sign-extends the index: i8 255 is -1. */
  if ((index >> (index_ty.bits - 1)) & 1) {
    unsupported(cur->line, "getelementptr index must be a non-negative constant");
  }
  if (index > MAX_CONTRACT_BYTES) {
    unsupported(cur->line, "getelementptr index is too large");
  }
  ins->gep_offset = (uint64_t)index * (elem.bits / 8);
  ins->ty = ptr_ty;
}

static void parse_phi(cur_t *cur, ins_t *ins) {
  ins->ty = parse_type(cur);
  ins->incoming = arena_alloc(sizeof(opnd_t) * MAX_PHI_INCOMING);
  ins->incoming_label = arena_alloc(sizeof(char *) * MAX_PHI_INCOMING);
  do {
    if (ins->incoming_count == MAX_PHI_INCOMING) {
      unsupported(cur->line, "phi has more than %d incoming values", MAX_PHI_INCOMING);
    }
    expect(cur, "[");
    ins->incoming[ins->incoming_count] = parse_operand(cur, ins->ty);
    expect(cur, ",");
    const char *label = next_tok(cur);
    if (label[0] != '%' || label[1] == '\0') {
      unsupported(cur->line, "expected a label but found '%s'", label);
    }
    ins->incoming_label[ins->incoming_count++] = label + 1;
    expect(cur, "]");
  } while (accept(cur, ","));
}

/* llvm.vector.reduce.<op>: the names in the intrinsic, then the F* constructors. */
static const char *const reduce_names[] = {"add", "and", "or", "xor", "umax", "umin", "smax", "smin"};
static const char *const reduce_fstar[] = {"RAdd", "RAnd", "ROr", "RXor", "RUMax", "RUMin", "RSMax", "RSMin"};
#define REDUCE_OPS ((int)(sizeof reduce_names / sizeof reduce_names[0]))

/* A range attribute on the result of an intrinsic other than cttz: the result is poison outside
   the range. It becomes its own step after the call (range_after_call), on scalars only. */
static void check_call_range(cur_t *cur, const ins_t *ins, const char *callee) {
  if (!ins->result_range.present) {
    return;
  }
  if (ins->ty.kind != TY_INT || ins->ty.lanes != 1) {
    unsupported(cur->line, "range attribute on '%s' is only supported on a scalar result", callee);
  }
  if (ins->result_range.bits != ins->ty.bits) {
    unsupported(cur->line, "range attribute width does not match the call type");
  }
}

/* True when the instruction is followed by its own range step (PEquiv.IR.IRange): a call with a
   result range, other than cttz, which carries its ranges itself. */
static bool range_after_call(const ins_t *ins) {
  return ins->result_range.present && ins->op != OP_CTTZ;
}

/* Collect call arguments marked `noundef` with their types, in evaluation order. */
static int call_noundef_args(const ins_t *ins, opnd_t out_op[7], ty_t out_ty[7]) {
  int n = 0;
  ty_t ty_a = (ins->op == OP_REDUCE || ins->op == OP_CMP3) ? ins->src_ty : ins->ty;
  ty_t ty_b = (ins->op == OP_CMP3 || ins->op == OP_CRC) ? ins->src_ty : ins->ty;
  if (ins->op == OP_TBL) {
    ty_t vec16 = {TY_VEC, 16, 8, false};
    for (int k = 0; k < ins->tbl_count; k++) {
      if (ins->tbl_noundef[k]) {
        out_op[n] = ins->tbl[k];
        out_ty[n] = vec16;
        n++;
      }
    }
  }
  if (ins->arg_noundef[0]) {
    out_op[n] = ins->a;
    out_ty[n] = ty_a;
    n++;
  }
  if (ins->arg_noundef[1]) {
    out_op[n] = ins->b;
    out_ty[n] = ty_b;
    n++;
  }
  if (ins->arg_noundef[2]) {
    out_op[n] = ins->c;
    out_ty[n] = ins->ty;
    n++;
  }
  return n;
}

/* `name` is the callee after "@llvm.vector.reduce.". The result is the lane type. */
static void parse_reduce(cur_t *cur, ins_t *ins, const char *name) {
  if (ins->result_range.present) {
    unsupported(cur->line, "range attribute on a vector reduction is not supported");
  }
  expect(cur, "(");
  ty_t src = parse_type(cur);
  if (src.kind != TY_VEC || ins->ty.kind != TY_INT || src.bits != ins->ty.bits) {
    unsupported(cur->line, "vector reduction must map <N x iW> to iW");
  }
  ins->reduce_op = -1;
  for (int i = 0; i < REDUCE_OPS; i++) {
    if (strcmp(name, fmt_text("%s.v%ui%u", reduce_names[i], src.lanes, src.bits)) == 0) {
      ins->reduce_op = i;
    }
  }
  if (ins->reduce_op < 0) {
    unsupported(cur->line, "call to '@llvm.vector.reduce.%s' is not supported", name);
  }
  while (accept(cur, "noundef")) {
    ins->arg_noundef[0] = true;
  }
  ins->src_ty = src;
  ins->a = parse_operand(cur, src);
  expect(cur, ")");
  ins->op = OP_REDUCE;
}

/* The binary intrinsics, by the name between "@llvm." and the type suffix. */
static const struct {
  const char *name;
  op_t op;
} intrinsic_binops[] = {{"umax", OP_UMAX},         {"umin", OP_UMIN},         {"smax", OP_SMAX},
                        {"smin", OP_SMIN},         {"uadd.sat", OP_UADDSAT}, {"usub.sat", OP_USUBSAT},
                        {"sadd.sat", OP_SADDSAT}, {"ssub.sat", OP_SSUBSAT}};

/* The type suffix of an overloaded intrinsic: iW for a scalar, vNiW for a vector. */
static const char *type_suffix(ty_t ty) {
  return ty.kind == TY_VEC ? fmt_text("v%ui%u", ty.lanes, ty.bits) : fmt_text("i%u", ty.bits);
}

/* `call T @llvm.<op>.<suffix>(T a, T b)`, with the callee already read. Returns false
   when the callee is not one of these intrinsics. */
static bool parse_intrinsic_binop(cur_t *cur, ins_t *ins, const char *callee) {
  if (ins->ty.kind == TY_PTR) {
    return false;
  }
  for (size_t i = 0; i < sizeof(intrinsic_binops) / sizeof(intrinsic_binops[0]); i++) {
    if (strcmp(callee, fmt_text("@llvm.%s.%s", intrinsic_binops[i].name, type_suffix(ins->ty))) != 0) {
      continue;
    }
    check_call_range(cur, ins, callee);
    expect(cur, "(");
    opnd_t args[2];
    for (int k = 0; k < 2; k++) {
      if (k > 0) {
        expect(cur, ",");
      }
      if (!ty_eq(parse_type(cur), ins->ty)) {
        unsupported(cur->line, "argument type of '%s' differs from its result type", callee);
      }
      while (accept(cur, "noundef")) {
        ins->arg_noundef[k] = true;
      }
      args[k] = parse_operand(cur, ins->ty);
    }
    expect(cur, ")");
    ins->op = intrinsic_binops[i].op;
    ins->a = args[0];
    ins->b = args[1];
    return true;
  }
  return false;
}

/* llvm.bswap, llvm.ctpop and llvm.abs, on scalars and integer vectors. */
static const char *const un_names[] = {"bswap", "ctpop", "abs"};
#define UN_OPS ((int)(sizeof un_names / sizeof un_names[0]))

/* `call T @llvm.<op>.<suffix>(T a)`, or `(T a, i1 flag)` for abs, with the callee already read. */
static bool parse_intrinsic_unop(cur_t *cur, ins_t *ins, const char *callee) {
  if (ins->ty.kind == TY_PTR) {
    return false;
  }
  int op = -1;
  for (int i = 0; i < UN_OPS; i++) {
    if (strcmp(callee, fmt_text("@llvm.%s.%s", un_names[i], type_suffix(ins->ty))) == 0) {
      op = i;
    }
  }
  if (op < 0) {
    return false;
  }
  check_call_range(cur, ins, callee);
  if (op == 0 && ins->ty.bits % 16 != 0) {
    unsupported(cur->line, "llvm.bswap needs a multiple of 16 bits");
  }
  expect(cur, "(");
  if (!ty_eq(parse_type(cur), ins->ty)) {
    unsupported(cur->line, "argument type of '%s' differs from its result type", callee);
  }
  while (accept(cur, "noundef")) {
    ins->arg_noundef[0] = true;
  }
  ins->a = parse_operand(cur, ins->ty);
  ins->zero_is_poison = false;
  if (op == 2) {
    expect(cur, ",");
    expect(cur, "i1");
    ins->zero_is_poison = parse_int_const(cur, 1) == 1;
  }
  expect(cur, ")");
  ins->op = OP_UN;
  ins->un_op = op;
  return true;
}

/* `call iN @llvm.fsh{l,r}.iN(iN a, iN b, iN c)` on scalars. */
static bool parse_intrinsic_fsh(cur_t *cur, ins_t *ins, const char *callee) {
  bool left = strncmp(callee, "@llvm.fshl.", 11) == 0;
  if (!left && strncmp(callee, "@llvm.fshr.", 11) != 0) {
    return false;
  }
  if (ins->ty.kind != TY_INT || strcmp(callee + 11, type_suffix(ins->ty)) != 0) {
    unsupported(cur->line, "call to '%s' is not supported (funnel shifts are modelled on scalars only)", callee);
  }
  check_call_range(cur, ins, callee);
  expect(cur, "(");
  opnd_t args[3];
  for (int k = 0; k < 3; k++) {
    if (k > 0) {
      expect(cur, ",");
    }
    if (!ty_eq(parse_type(cur), ins->ty)) {
      unsupported(cur->line, "argument type of '%s' differs from its result type", callee);
    }
    while (accept(cur, "noundef")) {
      ins->arg_noundef[k] = true;
    }
    args[k] = parse_operand(cur, ins->ty);
  }
  expect(cur, ")");
  ins->op = OP_FSH;
  ins->fsh_left = left;
  ins->a = args[0];
  ins->b = args[1];
  ins->c = args[2];
  return true;
}

/* `call iR @llvm.{u,s}cmp.iR.iW(iW a, iW b)` on scalars, R at least 2. */
static bool parse_intrinsic_cmp3(cur_t *cur, ins_t *ins, const char *callee) {
  bool is_signed = strncmp(callee, "@llvm.scmp.", 11) == 0;
  if (!is_signed && strncmp(callee, "@llvm.ucmp.", 11) != 0) {
    return false;
  }
  if (ins->ty.kind != TY_INT) {
    unsupported(cur->line, "call to '%s' is not supported (three-way compares are modelled on scalars only)", callee);
  }
  if (ins->ty.bits < 2) {
    unsupported(cur->line, "the result of '%s' needs at least 2 bits", callee);
  }
  check_call_range(cur, ins, callee);
  expect(cur, "(");
  ty_t src = parse_type(cur);
  if (src.kind != TY_INT || src.is_float || strcmp(callee + 11, fmt_text("i%u.i%u", ins->ty.bits, src.bits)) != 0) {
    unsupported(cur->line, "call to '%s' does not match its argument and result types", callee);
  }
  while (accept(cur, "noundef")) {
    ins->arg_noundef[0] = true;
  }
  ins->a = parse_operand(cur, src);
  expect(cur, ",");
  if (!ty_eq(parse_type(cur), src)) {
    unsupported(cur->line, "the arguments of '%s' differ in type", callee);
  }
  while (accept(cur, "noundef")) {
    ins->arg_noundef[1] = true;
  }
  ins->b = parse_operand(cur, src);
  expect(cur, ")");
  ins->op = OP_CMP3;
  ins->cmp3_signed = is_signed;
  ins->src_ty = src;
  return true;
}

/* The CRC instructions: `call iC @name(iC crc, iD data)`. Each feeds the low `fed` bits of the
   data into the low 32 bits of the accumulator, least significant bit first, with no inversion
   (ARMv8 CRC32{B,H,W,X} and CRC32C{B,H,W,X}; x86 SSE4.2 CRC32, whose 64-bit form also returns
   the 32-bit result zero-extended). */
static bool parse_intrinsic_crc(cur_t *cur, ins_t *ins, const char *callee) {
  static const struct {
    const char *name;
    uint32_t poly, crc_bits, data_bits, fed;
  } table[] = {
      {"@llvm.aarch64.crc32b", 0xEDB88320u, 32, 32, 8},   {"@llvm.aarch64.crc32h", 0xEDB88320u, 32, 32, 16},
      {"@llvm.aarch64.crc32w", 0xEDB88320u, 32, 32, 32},  {"@llvm.aarch64.crc32x", 0xEDB88320u, 32, 64, 64},
      {"@llvm.aarch64.crc32cb", 0x82F63B78u, 32, 32, 8},  {"@llvm.aarch64.crc32ch", 0x82F63B78u, 32, 32, 16},
      {"@llvm.aarch64.crc32cw", 0x82F63B78u, 32, 32, 32}, {"@llvm.aarch64.crc32cx", 0x82F63B78u, 32, 64, 64},
      {"@llvm.x86.sse42.crc32.32.8", 0x82F63B78u, 32, 8, 8},
      {"@llvm.x86.sse42.crc32.32.16", 0x82F63B78u, 32, 16, 16},
      {"@llvm.x86.sse42.crc32.32.32", 0x82F63B78u, 32, 32, 32},
      {"@llvm.x86.sse42.crc32.64.64", 0x82F63B78u, 64, 64, 64},
  };
  size_t k = 0;
  while (k < sizeof table / sizeof table[0] && strcmp(callee, table[k].name) != 0) {
    k++;
  }
  if (k == sizeof table / sizeof table[0]) {
    return false;
  }
  if (ins->ty.kind != TY_INT || ins->ty.bits != table[k].crc_bits) {
    unsupported(cur->line, "call to '%s' does not match its result type", callee);
  }
  check_call_range(cur, ins, callee);
  ty_t data = {TY_INT, 1, table[k].data_bits, false};
  expect(cur, "(");
  if (!ty_eq(parse_type(cur), ins->ty)) {
    unsupported(cur->line, "the accumulator of '%s' does not match its result type", callee);
  }
  while (accept(cur, "noundef")) {
    ins->arg_noundef[0] = true;
  }
  ins->a = parse_operand(cur, ins->ty);
  expect(cur, ",");
  if (!ty_eq(parse_type(cur), data)) {
    unsupported(cur->line, "the data argument of '%s' has the wrong type", callee);
  }
  while (accept(cur, "noundef")) {
    ins->arg_noundef[1] = true;
  }
  ins->b = parse_operand(cur, data);
  expect(cur, ")");
  ins->op = OP_CRC;
  ins->src_ty = data;
  ins->crc_poly = table[k].poly;
  ins->crc_fed = table[k].fed;
  return true;
}

/* NEON TBL: `call <L x i8> @llvm.aarch64.neon.tblN.vLi8(<16 x i8> t1, .., <16 x i8> tN, <L x i8> idx)`
   for N in 1..4 and L in 8, 16. The tables read as one table of 16 N bytes; a lane of idx selects
   a byte of it, or 0 past its end. */
static bool parse_intrinsic_tbl(cur_t *cur, ins_t *ins, const char *callee) {
  static const char prefix[] = "@llvm.aarch64.neon.tbl";
  if (strncmp(callee, prefix, sizeof prefix - 1) != 0) {
    return false;
  }
  const char *rest = callee + sizeof prefix - 1;
  int n = rest[0] >= '1' && rest[0] <= '4' ? rest[0] - '0' : 0;
  ty_t vec16 = {TY_VEC, 16, 8, false};
  ty_t vec8 = {TY_VEC, 8, 8, false};
  bool shape = n > 0 && ((strcmp(rest + 1, ".v16i8") == 0 && ty_eq(ins->ty, vec16)) ||
                         (strcmp(rest + 1, ".v8i8") == 0 && ty_eq(ins->ty, vec8)));
  if (!shape) {
    unsupported(cur->line, "call to '%s' is not supported", callee);
  }
  check_call_range(cur, ins, callee);
  expect(cur, "(");
  for (int k = 0; k < n; k++) {
    if (!ty_eq(parse_type(cur), vec16)) {
      unsupported(cur->line, "a table of '%s' is not <16 x i8>", callee);
    }
    while (accept(cur, "noundef")) {
      ins->tbl_noundef[k] = true;
    }
    ins->tbl[k] = parse_operand(cur, vec16);
    expect(cur, ",");
  }
  if (!ty_eq(parse_type(cur), ins->ty)) {
    unsupported(cur->line, "the index of '%s' does not match its result type", callee);
  }
  while (accept(cur, "noundef")) {
    ins->arg_noundef[0] = true;
  }
  ins->a = parse_operand(cur, ins->ty);
  expect(cur, ")");
  ins->op = OP_TBL;
  ins->tbl_count = n;
  return true;
}

/* Modelled calls: llvm.cttz.iN on scalars, llvm.vector.reduce.<op> on integer vectors,
   the binary intrinsics above and llvm.bswap/ctpop/abs on scalars and integer vectors,
   llvm.fshl/fshr and llvm.ucmp/scmp on scalars, and the CRC instructions (checked path only). */
static bool parse_ovf_call(cur_t *cur, ins_t *ins) {
  static const char *const ovf_names[6] = {
      "uadd.with.overflow.", "sadd.with.overflow.", "usub.with.overflow.",
      "ssub.with.overflow.", "umul.with.overflow.", "smul.with.overflow.",
  };
  if (ins->result_range.present || ins->result_noundef) {
    unsupported(cur->line, "range or noundef return attribute on with.overflow call is not supported");
  }
  ty_t elem = parse_int_type(cur);
  expect(cur, ",");
  expect(cur, "i1");
  expect(cur, "}");
  const char *callee = next_tok(cur);
  int kind = -1;
  for (int i = 0; i < 6; i++) {
    if (strcmp(callee, fmt_text("@llvm.%si%u", ovf_names[i], elem.bits)) == 0) {
      kind = i;
      break;
    }
  }
  if (kind < 0) {
    unsupported(cur->line, "call returning aggregate to '%s' is not supported", callee);
  }
  if ((kind == 4 || kind == 5) && elem.bits > MAX_SCALAR_BITS / 2) {
    unsupported(cur->line, "with.overflow mul above %d bits is not supported", MAX_SCALAR_BITS / 2);
  }
  expect(cur, "(");
  opnd_t args[2];
  for (int k = 0; k < 2; k++) {
    if (k > 0) {
      expect(cur, ",");
    }
    if (!ty_eq(parse_type(cur), elem)) {
      unsupported(cur->line, "argument type of '%s' differs from its result type", callee);
    }
    while (accept(cur, "noundef")) {
      ins->arg_noundef[k] = true;
    }
    args[k] = parse_operand(cur, elem);
  }
  expect(cur, ")");
  ins->op = OP_OVF;
  ins->ty = elem;
  ins->ovf_kind = kind;
  ins->a = args[0];
  ins->b = args[1];
  return true;
}

static bool parse_intrinsic_ptestz(cur_t *cur, ins_t *ins, const char *callee) {
  if (strcmp(callee, "@llvm.x86.avx.ptestz.256") != 0) {
    return false;
  }
  ty_t i32_ty = {TY_INT, 1, 32, false};
  ty_t v4i64 = {TY_VEC, 4, 64, false};
  if (!ty_eq(ins->ty, i32_ty)) {
    unsupported(cur->line, "call to '%s' must return i32", callee);
  }
  check_call_range(cur, ins, callee);
  expect(cur, "(");
  for (int k = 0; k < 2; k++) {
    if (k > 0) {
      expect(cur, ",");
    }
    if (!ty_eq(parse_type(cur), v4i64)) {
      unsupported(cur->line, "argument %d of '%s' must have type <4 x i64>", k, callee);
    }
    while (accept(cur, "noundef")) {
      ins->arg_noundef[k] = true;
    }
    if (k == 0) {
      ins->a = parse_operand(cur, v4i64);
    } else {
      ins->b = parse_operand(cur, v4i64);
    }
  }
  expect(cur, ")");
  ins->src_ty = v4i64;
  ins->op = OP_PTESTZ;
  return true;
}

static bool parse_intrinsic_pternlog(cur_t *cur, ins_t *ins, const char *callee) {
  static const struct {
    const char *name;
    uint32_t lanes;
    uint32_t bits;
  } table[] = {
      {"@llvm.x86.avx512.pternlog.d.128", 4, 32},
      {"@llvm.x86.avx512.pternlog.d.256", 8, 32},
      {"@llvm.x86.avx512.pternlog.d.512", 16, 32},
      {"@llvm.x86.avx512.pternlog.q.128", 2, 64},
      {"@llvm.x86.avx512.pternlog.q.256", 4, 64},
      {"@llvm.x86.avx512.pternlog.q.512", 8, 64},
  };
  ty_t vec_ty = {0};
  bool matched = false;
  for (size_t i = 0; i < sizeof(table) / sizeof(table[0]); i++) {
    if (strcmp(callee, table[i].name) == 0) {
      vec_ty = (ty_t){TY_VEC, table[i].lanes, table[i].bits, false};
      matched = true;
      break;
    }
  }
  if (!matched) {
    return false;
  }
  if (!ty_eq(ins->ty, vec_ty)) {
    unsupported(cur->line, "call to '%s' must return %s", callee, ty_name(vec_ty));
  }
  check_call_range(cur, ins, callee);
  expect(cur, "(");
  for (int k = 0; k < 3; k++) {
    if (k > 0) {
      expect(cur, ",");
    }
    if (!ty_eq(parse_type(cur), vec_ty)) {
      unsupported(cur->line, "argument %d of '%s' must have type %s", k, callee, ty_name(vec_ty));
    }
    while (accept(cur, "noundef")) {
      ins->arg_noundef[k] = true;
    }
    opnd_t arg = parse_operand(cur, vec_ty);
    if (k == 0) {
      ins->a = arg;
    } else if (k == 1) {
      ins->b = arg;
    } else {
      ins->c = arg;
    }
  }
  expect(cur, ",");
  ty_t i32_ty = {TY_INT, 1, 32, false};
  if (!ty_eq(parse_type(cur), i32_ty)) {
    unsupported(cur->line, "argument 3 of '%s' must have type i32", callee);
  }
  while (accept(cur, "noundef")) {
    /* immediate is a constant; noundef is trivially satisfied */
  }
  if (peek(cur)[0] == '%' || strcmp(peek(cur), "poison") == 0 || strcmp(peek(cur), "undef") == 0) {
    unsupported(cur->line, "argument 3 of '%s' must be a constant i32 in 0..255", callee);
  }
  u128 imm = parse_int_const(cur, 32);
  if (imm > 255) {
    unsupported(cur->line, "immediate %s of '%s' is outside 0..255", u128_text(imm), callee);
  }
  expect(cur, ")");
  ins->src_ty = vec_ty;
  ins->pternlog_imm = (uint8_t)imm;
  ins->op = OP_PTERNLOG;
  return true;
}

static bool parse_intrinsic_addp(cur_t *cur, ins_t *ins, const char *callee) {
  static const struct {
    const char *name;
    uint32_t lanes;
    uint32_t bits;
  } table[] = {
      {"@llvm.aarch64.neon.addp.v8i8", 8, 8},
      {"@llvm.aarch64.neon.addp.v16i8", 16, 8},
      {"@llvm.aarch64.neon.addp.v4i16", 4, 16},
      {"@llvm.aarch64.neon.addp.v8i16", 8, 16},
      {"@llvm.aarch64.neon.addp.v2i32", 2, 32},
      {"@llvm.aarch64.neon.addp.v4i32", 4, 32},
      {"@llvm.aarch64.neon.addp.v2i64", 2, 64},
  };
  ty_t vec_ty = {0};
  bool matched = false;
  for (size_t i = 0; i < sizeof(table) / sizeof(table[0]); i++) {
    if (strcmp(callee, table[i].name) == 0) {
      vec_ty = (ty_t){TY_VEC, table[i].lanes, table[i].bits, false};
      matched = true;
      break;
    }
  }
  if (!matched) {
    return false;
  }
  if (!ty_eq(ins->ty, vec_ty)) {
    unsupported(cur->line, "call to '%s' must return %s", callee, ty_name(vec_ty));
  }
  check_call_range(cur, ins, callee);
  expect(cur, "(");
  for (int k = 0; k < 2; k++) {
    if (k > 0) {
      expect(cur, ",");
    }
    if (!ty_eq(parse_type(cur), vec_ty)) {
      unsupported(cur->line, "argument %d of '%s' must have type %s", k, callee, ty_name(vec_ty));
    }
    while (accept(cur, "noundef")) {
      ins->arg_noundef[k] = true;
    }
    opnd_t arg = parse_operand(cur, vec_ty);
    if (k == 0) {
      ins->a = arg;
    } else {
      ins->b = arg;
    }
  }
  expect(cur, ")");
  ins->src_ty = vec_ty;
  ins->op = OP_ADDP;
  return true;
}

static bool parse_intrinsic_dot(cur_t *cur, ins_t *ins, const char *callee) {
  static const struct {
    const char *name;
    uint32_t out_lanes;
    bool is_signed;
  } table[] = {
      {"@llvm.aarch64.neon.sdot.v4i32.v16i8", 4, true},
      {"@llvm.aarch64.neon.udot.v4i32.v16i8", 4, false},
      {"@llvm.aarch64.neon.sdot.v2i32.v8i8", 2, true},
      {"@llvm.aarch64.neon.udot.v2i32.v8i8", 2, false},
  };
  ty_t acc_ty = {0};
  ty_t in_ty = {0};
  bool is_signed = false;
  bool matched = false;
  for (size_t i = 0; i < sizeof(table) / sizeof(table[0]); i++) {
    if (strcmp(callee, table[i].name) == 0) {
      acc_ty = (ty_t){TY_VEC, table[i].out_lanes, 32, false};
      in_ty = (ty_t){TY_VEC, table[i].out_lanes * 4u, 8, false};
      is_signed = table[i].is_signed;
      matched = true;
      break;
    }
  }
  if (!matched) {
    return false;
  }
  if (!ty_eq(ins->ty, acc_ty)) {
    unsupported(cur->line, "call to '%s' must return %s", callee, ty_name(acc_ty));
  }
  check_call_range(cur, ins, callee);
  expect(cur, "(");
  for (int k = 0; k < 3; k++) {
    if (k > 0) {
      expect(cur, ",");
    }
    ty_t want_ty = k == 0 ? acc_ty : in_ty;
    if (!ty_eq(parse_type(cur), want_ty)) {
      unsupported(cur->line, "argument %d of '%s' must have type %s", k, callee, ty_name(want_ty));
    }
    while (accept(cur, "noundef")) {
      ins->arg_noundef[k] = true;
    }
    opnd_t arg = parse_operand(cur, want_ty);
    if (k == 0) {
      ins->a = arg;
    } else if (k == 1) {
      ins->b = arg;
    } else {
      ins->c = arg;
    }
  }
  expect(cur, ")");
  ins->src_ty = in_ty;
  ins->dot_signed = is_signed;
  ins->op = OP_DOT;
  return true;
}

static opnd_t parse_vec_or_poison(cur_t *cur, ty_t ty, bool *is_poison) {
  if (accept(cur, "poison") || accept(cur, "undef")) {
    *is_poison = true;
    opnd_t zero = {0};
    return zero;
  }
  *is_poison = false;
  return parse_operand(cur, ty);
}

static void parse_insertelement(cur_t *cur, ins_t *ins) {
  ins->ty = parse_type(cur);
  if (ins->ty.kind != TY_VEC) {
    unsupported(cur->line, "insertelement base must be a vector");
  }
  ins->a = parse_vec_or_poison(cur, ins->ty, &ins->a_poison);
  expect(cur, ",");
  ty_t lane_ty = {TY_INT, 1, ins->ty.bits, false};
  ins->src_ty = parse_type(cur);
  if (!ty_eq(ins->src_ty, lane_ty)) {
    unsupported(cur->line, "insertelement element type does not match %s", ty_name(ins->ty));
  }
  ins->b = parse_operand(cur, lane_ty);
  expect(cur, ",");
  ty_t idx_ty = parse_int_type(cur);
  if (peek(cur)[0] == '%') {
    unsupported(cur->line, "insertelement with a non-constant index is not supported");
  }
  u128 idx = parse_int_const(cur, idx_ty.bits);
  if (idx >= ins->ty.lanes) {
    unsupported(cur->line, "insertelement index %s is out of range for %s", u128_text(idx), ty_name(ins->ty));
  }
  ins->vec_lane = (uint32_t)idx;
  ins->op = OP_INSERTELEMENT;
}

static void parse_extractelement(cur_t *cur, ins_t *ins) {
  ins->src_ty = parse_type(cur);
  if (ins->src_ty.kind != TY_VEC || ins->src_ty.is_float) {
    unsupported(cur->line, "extractelement operand must be an integer vector");
  }
  ins->a = parse_operand(cur, ins->src_ty);
  expect(cur, ",");
  ty_t idx_ty = parse_int_type(cur);
  if (peek(cur)[0] == '%' || strcmp(peek(cur), "poison") == 0 || strcmp(peek(cur), "undef") == 0) {
    unsupported(cur->line, "extractelement with a non-constant index is not supported");
  }
  u128 idx = parse_int_const(cur, idx_ty.bits);
  if (idx >= ins->src_ty.lanes) {
    unsupported(cur->line, "extractelement index %s is out of range for %s", u128_text(idx), ty_name(ins->src_ty));
  }
  ins->ty = (ty_t){TY_INT, 1, ins->src_ty.bits, false};
  ins->vec_lane = (uint32_t)idx;
  ins->op = OP_EXTRACTELEMENT;
}

static void parse_shufflevector(cur_t *cur, ins_t *ins) {
  ins->src_ty = parse_type(cur);
  if (ins->src_ty.kind != TY_VEC) {
    unsupported(cur->line, "shufflevector operand must be a vector");
  }
  ins->a = parse_vec_or_poison(cur, ins->src_ty, &ins->a_poison);
  expect(cur, ",");
  if (!ty_eq(parse_type(cur), ins->src_ty)) {
    unsupported(cur->line, "shufflevector operands have different types");
  }
  ins->b = parse_vec_or_poison(cur, ins->src_ty, &ins->b_poison);
  expect(cur, ",");
  ty_t mask_ty = parse_type(cur);
  if (mask_ty.kind != TY_VEC || mask_ty.bits != 32) {
    unsupported(cur->line, "shufflevector mask must be <M x i32>");
  }
  opnd_t mask = parse_operand(cur, mask_ty);
  if (mask.ref != NULL || mask.lane_count != mask_ty.lanes) {
    unsupported(cur->line, "shufflevector mask must be a constant vector");
  }
  u128 c0 = mask.lane_value[0];
  bool all_same = true;
  u128 limit = (u128)ins->src_ty.lanes * 2;
  for (uint32_t i = 0; i < mask.lane_count; i++) {
    if (mask.lane_value[i] >= limit) {
      unsupported(cur->line, "shufflevector mask index %s is out of range", u128_text(mask.lane_value[i]));
    }
    if (mask.lane_value[i] != c0) {
      all_same = false;
    }
  }
  ins->ty = (ty_t){TY_VEC, mask_ty.lanes, ins->src_ty.bits, false};
  if (all_same) {
    ins->vec_lane = (uint32_t)c0;
    ins->shuf_mask = NULL;
  } else {
    ins->vec_lane = 0;
    ins->shuf_mask = arena_alloc(sizeof(uint32_t) * mask.lane_count);
    for (uint32_t i = 0; i < mask.lane_count; i++) {
      ins->shuf_mask[i] = (uint32_t)mask.lane_value[i];
    }
  }
  ins->op = OP_SHUFFLEVECTOR;
}

static void parse_extractvalue(cur_t *cur, ins_t *ins) {
  expect(cur, "{");
  ty_t elem = parse_int_type(cur);
  expect(cur, ",");
  expect(cur, "i1");
  expect(cur, "}");
  const char *src = next_tok(cur);
  if (src[0] != '%' || src[1] == '\0') {
    unsupported(cur->line, "extractvalue operand must be a register, found '%s'", src);
  }
  expect(cur, ",");
  uint32_t idx = parse_small(cur, "an extractvalue index");
  if (idx > 1) {
    unsupported(cur->line, "extractvalue index %u out of range for { i%u, i1 }", idx, elem.bits);
  }
  ins->op = OP_EXTRACT;
  ins->src_ty = elem;
  ins->a.ref = src;
  ins->ovf_kind = (int)idx;
  ins->ty = idx == 0 ? elem : (ty_t){TY_INT, 1, 1, false};
}

static void parse_user_call(cur_t *cur, ins_t *ins, const char *callee) {
  static const char *const harmless_call_arg[] = {"nonnull", "nocapture", "zeroext", "signext", "nofree"};
  if (ins->result_range.present && ins->result_range.bits != ins->ty.bits) {
    unsupported(cur->line, "range attribute width does not match the call type");
  }
  expect(cur, "(");
  ins->callee_name = callee + 1; /* strip leading '@' */
  ins->call_arg_count = 0;
  ins->call_arg_ty = arena_alloc(sizeof(ty_t) * MAX_ARGS);
  ins->call_args = arena_alloc(sizeof(opnd_t) * MAX_ARGS);
  ins->call_arg_noundef = arena_alloc(sizeof(bool) * MAX_ARGS);
  ins->call_arg_readonly = arena_alloc(sizeof(bool) * MAX_ARGS);
  ins->call_arg_readnone = arena_alloc(sizeof(bool) * MAX_ARGS);
  ins->call_arg_noalias = arena_alloc(sizeof(bool) * MAX_ARGS);
  while (!accept(cur, ")")) {
    if (ins->call_arg_count > 0) {
      expect(cur, ",");
    }
    if (ins->call_arg_count == MAX_ARGS) {
      unsupported(cur->line, "call to '%s' has more than %d arguments", callee, MAX_ARGS);
    }
    int idx = ins->call_arg_count++;
    ty_t aty = parse_type(cur);
    if ((aty.kind != TY_INT && aty.kind != TY_PTR) || aty.is_float) {
      unsupported(cur->line, "unsupported argument type in call to '%s'", callee);
    }
    ins->call_arg_ty[idx] = aty;
    ins->call_arg_noundef[idx] = false;
    ins->call_arg_readonly[idx] = false;
    ins->call_arg_readnone[idx] = false;
    ins->call_arg_noalias[idx] = false;
    for (;;) {
      bool known = false;
      for (size_t i = 0; i < sizeof(harmless_call_arg) / sizeof(harmless_call_arg[0]); i++) {
        known = known || strcmp(peek(cur), harmless_call_arg[i]) == 0;
      }
      if (known) {
        cur->pos++;
      } else if (accept(cur, "noundef")) {
        ins->call_arg_noundef[idx] = true;
      } else if (accept(cur, "readonly")) {
        if (aty.kind != TY_PTR) {
          unsupported(cur->line, "readonly argument attribute is only supported on pointer arguments");
        }
        ins->call_arg_readonly[idx] = true;
      } else if (accept(cur, "readnone")) {
        if (aty.kind != TY_PTR) {
          unsupported(cur->line, "readnone argument attribute is only supported on pointer arguments");
        }
        ins->call_arg_readnone[idx] = true;
      } else if (accept(cur, "noalias")) {
        if (aty.kind != TY_PTR) {
          unsupported(cur->line, "noalias argument attribute is only supported on pointer arguments");
        }
        ins->call_arg_noalias[idx] = true;
      } else if (accept(cur, "captures")) {
        expect(cur, "(");
        if (!accept(cur, "none") && !accept(cur, "address") && !accept(cur, "address_is_null")) {
          unsupported(cur->line, "unsupported captures component '%s'", peek(cur));
        }
        expect(cur, ")");
      } else {
        break;
      }
    }
    if (aty.kind == TY_PTR) {
      const char *ref = next_tok(cur);
      if (ref[0] != '%') {
        unsupported(cur->line, "pointer argument in call to '%s' must be a local register, found '%s'", callee, ref);
      }
      ins->call_args[idx] = (opnd_t){ref, NULL, NULL, 0};
    } else {
      ins->call_args[idx] = parse_operand(cur, aty);
    }
  }
  ins->op = OP_USER_CALL;
}

static void parse_call(cur_t *cur, ins_t *ins) {
  /* Optional calling convention before return attributes / return type (default is ccc). */
  ins->call_cconv = CC_CCC;
  if (accept(cur, "ccc")) {
    ins->call_cconv = CC_CCC;
  } else if (accept(cur, "fastcc")) {
    ins->call_cconv = CC_FASTCC;
  } else if (accept(cur, "coldcc")) {
    ins->call_cconv = CC_COLDCC;
  }
  for (;;) {
    if (accept(cur, "range")) {
      ins->result_range = parse_range(cur);
    } else if (accept(cur, "noundef")) {
      ins->result_noundef = true;
    } else if (accept(cur, "zeroext") || accept(cur, "signext")) {
      /* ABI extension attribute does not change IR-level value semantics. */
    } else {
      break;
    }
  }
  if (accept(cur, "{")) {
    if (ins->call_cconv != CC_CCC) {
      unsupported(cur->line, "non-default calling convention on overflow intrinsic is not supported");
    }
    (void)parse_ovf_call(cur, ins);
    return;
  }
  ins->ty = parse_type(cur);
  const char *callee = next_tok(cur);
  if (ins->ty.is_float) {
    unsupported(cur->line, "call to '%s' returning floating-point type is not supported", callee);
  }
  if (strncmp(callee, "@llvm.", 6) == 0 && ins->call_cconv != CC_CCC) {
    unsupported(cur->line, "non-default calling convention on intrinsic '%s' is not supported", callee);
  }
  if (strncmp(callee, "@llvm.vector.reduce.", 20) == 0) {
    parse_reduce(cur, ins, callee + 20);
    return;
  }
  if (parse_intrinsic_binop(cur, ins, callee) || parse_intrinsic_unop(cur, ins, callee) ||
      parse_intrinsic_fsh(cur, ins, callee) || parse_intrinsic_cmp3(cur, ins, callee) ||
      parse_intrinsic_crc(cur, ins, callee) || parse_intrinsic_tbl(cur, ins, callee) ||
      parse_intrinsic_ptestz(cur, ins, callee) || parse_intrinsic_pternlog(cur, ins, callee) ||
      parse_intrinsic_addp(cur, ins, callee) || parse_intrinsic_dot(cur, ins, callee)) {
    return;
  }
  const char *expected = fmt_text("@llvm.cttz.i%u", ins->ty.bits);
  if (ins->ty.kind == TY_INT && strcmp(callee, expected) == 0) {
    expect(cur, "(");
    if (!ty_eq(parse_type(cur), ins->ty)) {
      unsupported(cur->line, "cttz argument type mismatch");
    }
    for (;;) {
      if (accept(cur, "range")) {
        ins->arg_range = parse_range(cur);
      } else if (accept(cur, "noundef")) {
        ins->arg_noundef[0] = true;
      } else {
        break;
      }
    }
    ins->a = parse_operand(cur, ins->ty);
    expect(cur, ",");
    expect(cur, "i1");
    ins->zero_is_poison = parse_int_const(cur, 1) == 1;
    expect(cur, ")");
    if ((ins->result_range.present && ins->result_range.bits != ins->ty.bits) ||
        (ins->arg_range.present && ins->arg_range.bits != ins->ty.bits)) {
      unsupported(cur->line, "range attribute width does not match the call type");
    }
    if (ins->arg_noundef[0] && ins->arg_range.present) {
      unsupported(cur->line, "combining noundef and range on a cttz argument is not supported");
    }
    ins->op = OP_CTTZ;
    return;
  }
  if (ins->ty.kind == TY_INT && callee[0] == '@' && strncmp(callee, "@llvm.", 6) != 0) {
    parse_user_call(cur, ins, callee);
    return;
  }
  unsupported(cur->line, "call to '%s' is not supported", callee);
}

static void parse_terminator(cur_t *cur, ins_t *ins, const char *opcode, ty_t ret_ty, bool ret_void) {
  if (strcmp(opcode, "ret") == 0) {
    ins->op = OP_RET;
    if (ret_void) {
      expect(cur, "void");
      return;
    }
    ins->ty = parse_type(cur);
    if (!ty_eq(ins->ty, ret_ty)) {
      unsupported(cur->line, "ret type differs from the function return type");
    }
    ins->a = parse_operand(cur, ins->ty);
    return;
  }
  if (strcmp(opcode, "switch") == 0) {
    ins->op = OP_SWITCH;
    ins->cond_ty = parse_int_type(cur);
    ins->c = parse_operand(cur, ins->cond_ty);
    expect(cur, ",");
    ins->target_true = parse_label_ref(cur);
    expect(cur, "[");
    ins->case_value = arena_alloc(sizeof(char *) * MAX_SWITCH_CASES);
    ins->case_label = arena_alloc(sizeof(char *) * MAX_SWITCH_CASES);
    ins->case_number = arena_alloc(sizeof(u128) * MAX_SWITCH_CASES);
    return;
  }
  if (strcmp(peek(cur), "label") == 0) {
    ins->op = OP_BR;
    ins->target_true = parse_label_ref(cur);
    return;
  }
  ty_t bool_ty = {TY_INT, 1, 1, false};
  ins->op = OP_CONDBR;
  expect(cur, "i1");
  ins->c = parse_operand(cur, bool_ty);
  expect(cur, ",");
  ins->target_true = parse_label_ref(cur);
  expect(cur, ",");
  ins->target_false = parse_label_ref(cur);
}

static uint32_t parse_align_lg(cur_t *cur, const char *what) {
  expect(cur, ",");
  expect(cur, "align");
  uint32_t align = parse_small(cur, "an alignment");
  if (align == 0 || (align & (align - 1)) != 0 || align > 16) {
    unsupported(cur->line, "%s with align %u; only powers of two up to 16 are supported", what, align);
  }
  uint32_t lg = 0;
  while ((1U << lg) < align) {
    lg++;
  }
  return lg;
}

/* alloca iN or [n x iN], with N in 8 .. 128 (no padding, so the size is n * N / 8), up to
   MAX_SLOT_BYTES. The checked path keeps the object's state in a register (PEquiv.IR.IAlloca). */
static void parse_alloca(cur_t *cur, ins_t *ins) {
  uint32_t count = 1;
  bool array = accept(cur, "[");
  if (array) {
    count = parse_small(cur, "an array length");
    expect(cur, "x");
  }
  ty_t elem = parse_type(cur);
  if (elem.kind != TY_INT ||
      (elem.bits != 8 && elem.bits != 16 && elem.bits != 32 && elem.bits != 64 && elem.bits != 128)) {
    unsupported(cur->line, "alloca of element type %s is not supported", ty_name(elem));
  }
  if (array) {
    expect(cur, "]");
  }
  if (count == 0 || count > MAX_SLOT_BYTES / (elem.bits / 8)) {
    unsupported(cur->line, "alloca of %u elements is not supported (at most %d bytes)", count, MAX_SLOT_BYTES);
  }
  ins->alloca_size = count * (elem.bits / 8);
  ins->load_lg = parse_align_lg(cur, "alloca");
  ins->ty = (ty_t){TY_PTR, 1, 0, false};
}

/* store <ty> <value>, ptr <p>, align N. Only into a local object (resolve_slots). */
static void parse_store(cur_t *cur, ins_t *ins) {
  if (strcmp(peek(cur), "volatile") == 0 || strcmp(peek(cur), "atomic") == 0) {
    unsupported(cur->line, "%s store is not supported", peek(cur));
  }
  ins->ty = parse_type(cur);
  if (ins->ty.kind == TY_PTR || ins->ty.bits % 8 != 0) {
    unsupported(cur->line, "store of type %s is not supported", ty_name(ins->ty));
  }
  ins->a = parse_operand(cur, ins->ty);
  ty_t ptr_ty = {TY_PTR, 1, 0, false};
  expect(cur, ",");
  expect(cur, "ptr");
  ins->b = parse_operand(cur, ptr_ty);
  ins->load_lg = parse_align_lg(cur, "store");
}

/* call void @llvm.lifetime.{start,end}.p0(...) or @llvm.memset.p0.{i64,i32}(...) */
static void parse_void_call(cur_t *cur, ins_t *ins) {
  expect(cur, "void");
  const char *callee = next_tok(cur);
  if (strcmp(callee, "@llvm.memset.p0.i64") == 0 || strcmp(callee, "@llvm.memset.p0.i32") == 0) {
    uint32_t len_bits = callee[strlen(callee) - 1] == '4' ? 64 : 32;
    expect(cur, "(");
    expect(cur, "ptr");
    uint32_t deref_bytes = 0;
    uint32_t align = 1;
    for (;;) {
      if (accept(cur, "noundef")) {
        ins->arg_noundef[0] = true;
      } else if (accept(cur, "nonnull") || accept(cur, "writeonly") || accept(cur, "nocapture")) {
        /* Safe pointer parameter attributes for a slot/output-buffer destination. */
      } else if (accept(cur, "captures")) {
        expect(cur, "(");
        expect(cur, "none");
        expect(cur, ")");
      } else if (accept(cur, "align")) {
        align = parse_small(cur, "a memset alignment");
        if (align == 0 || (align & (align - 1)) != 0 || align > 16) {
          unsupported(cur->line, "memset with align %u; only powers of two up to 16 are supported", align);
        }
      } else if (accept(cur, "dereferenceable")) {
        expect(cur, "(");
        deref_bytes = parse_small(cur, "a dereferenceable byte count");
        expect(cur, ")");
      } else {
        break;
      }
    }
    ty_t ptr_ty = {TY_PTR, 1, 0, false};
    ins->a = parse_operand(cur, ptr_ty);
    expect(cur, ",");
    expect(cur, "i8");
    for (;;) {
      if (accept(cur, "noundef")) {
        ins->arg_noundef[1] = true;
      } else if (accept(cur, "zeroext") || accept(cur, "signext")) {
        /* ABI extension hints on i8 value. */
      } else {
        break;
      }
    }
    ty_t i8_ty = {TY_INT, 1, 8, false};
    ins->b = parse_operand(cur, i8_ty);
    expect(cur, ",");
    ty_t len_ty = parse_int_type(cur);
    if (len_ty.bits != len_bits) {
      unsupported(cur->line, "memset length type i%u does not match %s", len_ty.bits, callee);
    }
    while (accept(cur, "noundef")) {
    }
    if (peek(cur)[0] == '%' || peek(cur)[0] == '-') {
      unsupported(cur->line, "memset requires a non-negative constant length");
    }
    u128 len_val = parse_int_const(cur, len_bits);
    if (len_val > MAX_SLOT_BYTES) {
      unsupported(cur->line, "memset length %s exceeds %d bytes", u128_text(len_val), MAX_SLOT_BYTES);
    }
    expect(cur, ",");
    expect(cur, "i1");
    while (accept(cur, "noundef")) {
    }
    if (peek(cur)[0] == '%' || parse_int_const(cur, 1) != 0) {
      unsupported(cur->line, "volatile memset is not supported");
    }
    expect(cur, ")");
    if (deref_bytes > (uint32_t)len_val) {
      unsupported(cur->line, "memset dereferenceable(%u) exceeds memset length %u", deref_bytes, (uint32_t)len_val);
    }
    ins->load_lg = 0;
    while ((1U << ins->load_lg) < align) {
      ins->load_lg++;
    }
    ins->memset_len = (uint32_t)len_val;
    ins->op = OP_MEMSET;
    return;
  }
  if (strcmp(callee, "@llvm.lifetime.start.p0") == 0) {
    ins->life_start = true;
  } else if (strcmp(callee, "@llvm.lifetime.end.p0") != 0) {
    unsupported(cur->line, "call to '%s' is not supported", callee);
  }
  expect(cur, "(");
  expect(cur, "i64");
  if (peek(cur)[0] == '-') {
    unsupported(cur->line, "a lifetime marker of unknown size is not supported");
  }
  ins->life_size = (uint64_t)parse_int_const(cur, 64);
  expect(cur, ",");
  expect(cur, "ptr");
  (void)accept(cur, "nonnull");
  ty_t ptr_ty = {TY_PTR, 1, 0, false};
  ins->a = parse_operand(cur, ptr_ty);
  expect(cur, ")");
  ins->op = OP_LIFE;
}

static void parse_instruction(cur_t *cur, ins_t *ins, fn_t *fn) {
  ty_t ret_ty = fn->ret_ty;
  ins->line = cur->line;
  const char *first = next_tok(cur);
  if (strcmp(first, "ret") == 0 || strcmp(first, "br") == 0 || strcmp(first, "switch") == 0) {
    parse_terminator(cur, ins, first, ret_ty, fn->ret_void);
    parse_trailer(cur, fn);
    return;
  }
  if (strcmp(first, "store") == 0) {
    ins->op = OP_STORE;
    parse_store(cur, ins);
    parse_trailer(cur, fn);
    return;
  }
  if (strcmp(first, "call") == 0 || ((strcmp(first, "tail") == 0 || strcmp(first, "notail") == 0) &&
                                     accept(cur, "call"))) {
    ins->is_tail_call = (strcmp(first, "tail") == 0);
    parse_void_call(cur, ins);
    parse_trailer_ex(cur, fn, ins->op == OP_MEMSET && ins->memset_len > 0, NULL);
    return;
  }
  if (first[0] != '%' || first[1] == '\0' || strcmp(peek(cur), "=") != 0) {
    unsupported(cur->line, "unsupported instruction '%s'", first);
  }
  ins->dst = first;
  expect(cur, "=");
  const char *opcode = next_tok(cur);
  if (strcmp(opcode, "tail") == 0 || strcmp(opcode, "notail") == 0) {
    ins->is_tail_call = (strcmp(opcode, "tail") == 0);
    opcode = next_tok(cur);
    if (strcmp(opcode, "call") != 0) {
      unsupported(cur->line, "expected 'call' after tail marker");
    }
  }
  if (binop_from_name(opcode, &ins->op)) {
    parse_binop(cur, ins);
  } else if (div_from_name(opcode, ins)) {
    parse_div(cur, ins);
  } else if (strcmp(opcode, "icmp") == 0) {
    ins->op = OP_ICMP;
    parse_icmp(cur, ins);
  } else if (strcmp(opcode, "fcmp") == 0) {
    ins->op = OP_FCMP;
    parse_fcmp(cur, ins);
  } else if (strcmp(opcode, "zext") == 0 || strcmp(opcode, "sext") == 0 || strcmp(opcode, "trunc") == 0 ||
             strcmp(opcode, "bitcast") == 0) {
    ins->op = opcode[0] == 'z' ? OP_ZEXT : opcode[0] == 's' ? OP_SEXT : opcode[0] == 't' ? OP_TRUNC : OP_BITCAST;
    parse_cast(cur, ins);
  } else if (strcmp(opcode, "select") == 0) {
    ins->op = OP_SELECT;
    parse_select(cur, ins);
  } else if (strcmp(opcode, "load") == 0) {
    ins->op = OP_LOAD;
    parse_load(cur, ins);
  } else if (strcmp(opcode, "getelementptr") == 0) {
    ins->op = OP_GEP;
    parse_gep(cur, ins);
  } else if (strcmp(opcode, "phi") == 0) {
    ins->op = OP_PHI;
    parse_phi(cur, ins);
  } else if (strcmp(opcode, "freeze") == 0) {
    ins->op = OP_FREEZE;
    ins->ty = parse_type(cur);
    if (ins->ty.kind == TY_PTR) {
      unsupported(cur->line, "freeze of a pointer is not supported");
    }
    ins->a = parse_operand(cur, ins->ty);
  } else if (strcmp(opcode, "alloca") == 0) {
    ins->op = OP_ALLOCA;
    parse_alloca(cur, ins);
  } else if (strcmp(opcode, "call") == 0) {
    parse_call(cur, ins);
  } else if (strcmp(opcode, "extractvalue") == 0) {
    parse_extractvalue(cur, ins);
  } else if (strcmp(opcode, "insertelement") == 0) {
    parse_insertelement(cur, ins);
  } else if (strcmp(opcode, "extractelement") == 0) {
    parse_extractelement(cur, ins);
  } else if (strcmp(opcode, "shufflevector") == 0) {
    parse_shufflevector(cur, ins);
  } else {
    unsupported(cur->line, "unsupported instruction '%s'", opcode);
  }
  if (ins->op == OP_USER_CALL) {
    parse_trailer_ex(cur, fn, false, ins);
  } else {
    parse_trailer(cur, fn);
  }
}

/* define [linkage and return attributes] <type> @name(<params>) ... { */
static void parse_define(cur_t *cur, fn_t *fn) {
  static const char *const harmless[] = {"zeroext", "signext", "dso_local", "hidden",
                                         "local_unnamed_addr", "unnamed_addr"};
  static const char *const harmless_param[] = {"nonnull", "nocapture", "zeroext", "signext"};
  expect(cur, "define");
  fn->cconv = CC_CCC;
  bool have_type = false;
  while (peek(cur)[0] != '@') {
    bool known = false;
    for (size_t i = 0; i < sizeof(harmless) / sizeof(harmless[0]); i++) {
      known = known || strcmp(peek(cur), harmless[i]) == 0;
    }
    if (known) {
      cur->pos++;
    } else if (accept(cur, "ccc")) {
      fn->cconv = CC_CCC;
    } else if (accept(cur, "fastcc")) {
      fn->cconv = CC_FASTCC;
    } else if (accept(cur, "coldcc")) {
      fn->cconv = CC_COLDCC;
    } else if (accept(cur, "internal") || accept(cur, "private")) {
      fn->is_local_linkage = true;
    } else if (accept(cur, "noundef")) {
      fn->ret_noundef = true;
    } else if (accept(cur, "range")) {
      fn->ret_range = parse_range(cur);
    } else if (!have_type) {
      if (fn->out_bytes > 0 && accept(cur, "void")) {
        fn->ret_void = true;
      } else {
        fn->ret_ty = parse_type(cur);
      }
      have_type = true;
    } else {
      unsupported(cur->line, "unsupported token '%s' in function header", peek(cur));
    }
  }
  if (!have_type || (!fn->ret_void && fn->ret_ty.kind != TY_INT)) {
    unsupported(cur->line, "function must return an integer of at most %d bits", MAX_SCALAR_BITS);
  }
  if (fn->ret_range.present && (fn->ret_void || fn->ret_range.bits != fn->ret_ty.bits)) {
    unsupported(cur->line, "return range width does not match the return type");
  }
  cur->pos++; /* @name, already matched by the caller */
  expect(cur, "(");
  while (!accept(cur, ")")) {
    if (fn->arg_count > 0) {
      expect(cur, ",");
    }
    if (fn->arg_count == MAX_ARGS) {
      unsupported(cur->line, "more than %d parameters", MAX_ARGS);
    }
    arg_t *arg = &fn->args[fn->arg_count++];
    arg->ty = parse_type(cur);
    if (arg->ty.kind == TY_VEC) {
      unsupported(cur->line, "vector parameters are not supported");
    }
    bool p_readonly = false;
    bool p_readnone = false;
    bool p_writeonly = false;
    bool p_writable = false;
    bool p_initializes = false;
    while (peek(cur)[0] != '%') {
      bool known = false;
      for (size_t i = 0; i < sizeof(harmless_param) / sizeof(harmless_param[0]); i++) {
        known = known || strcmp(peek(cur), harmless_param[i]) == 0;
      }
      if (known) {
        cur->pos++;
      } else if (accept(cur, "noundef")) {
        arg->is_noundef = true;
      } else if (accept(cur, "noalias")) {
        arg->is_noalias = true;
      } else if (accept(cur, "nofree")) {
        /* The accepted IR subset has no deallocation or external calls, so a pointer parameter
           can never be freed by any accepted function body. */
        if (arg->ty.kind != TY_PTR) {
          unsupported(cur->line, "nofree parameter attribute is only supported on pointer parameters");
        }
      } else if (accept(cur, "readonly")) {
        p_readonly = true;
        arg->is_readonly = true;
        if (fn->out_bytes > 0 && fn->arg_count - 1 == fn->out_param) {
          fn->out_readonly = true;
        }
      } else if (accept(cur, "readnone")) {
        if (arg->ty.kind != TY_PTR) {
          unsupported(cur->line, "readnone parameter attribute is only supported on pointer parameters");
        }
        p_readnone = true;
        arg->is_readnone = true;
        if (fn->out_bytes > 0 && fn->arg_count - 1 == fn->out_param) {
          fn->out_readnone = true;
        } else {
          fn->in_readnone = true;
        }
      } else if (accept(cur, "returned")) {
        if (fn->ret_void) {
          unsupported(cur->line, "returned parameter attribute is not supported on void functions");
        }
        if (fn->returned_param >= 0) {
          unsupported(cur->line, "at most one parameter may have the 'returned' attribute");
        }
        if (!ty_eq(arg->ty, fn->ret_ty)) {
          unsupported(cur->line, "returned parameter type does not match the function return type");
        }
        fn->returned_param = fn->arg_count - 1;
      } else if (accept(cur, "captures")) {
        /* captures(address) lets the body observe the address only, and
           captures(address_is_null) only whether it is null; the accepted subset cannot store,
           return or pass a pointer, so no body breaks any of these forms. */
        expect(cur, "(");
        if (!accept(cur, "none") && !accept(cur, "address") && !accept(cur, "address_is_null")) {
          unsupported(cur->line, "unsupported captures component '%s'", peek(cur));
        }
        expect(cur, ")");
      } else if (fn->out_bytes > 0 && fn->arg_count - 1 == fn->out_param && accept(cur, "writable")) {
        /* Output parameter is modelled as a writable local buffer. */
        p_writable = true;
      } else if (fn->out_bytes > 0 && fn->arg_count - 1 == fn->out_param && accept(cur, "writeonly")) {
        p_writeonly = true;
        fn->out_writeonly = true;
      } else if (fn->out_bytes > 0 && fn->arg_count - 1 == fn->out_param && accept(cur, "initializes")) {
        /* initializes((lo, hi), ...) promises bytes [lo, hi) are written before return;
           sound under --out-init poison when hi <= out_bytes because all [0, out_bytes) are checked. */
        if (fn->out_init != OUT_INIT_POISON) {
          unsupported(cur->line, "initializes() attribute is only supported with --out-init poison");
        }
        p_initializes = true;
        expect(cur, "(");
        bool first_iv = true;
        while (!accept(cur, ")")) {
          if (!first_iv) {
            expect(cur, ",");
          }
          first_iv = false;
          expect(cur, "(");
          uint64_t lo = (uint64_t)parse_int_const(cur, 64);
          expect(cur, ",");
          uint64_t hi = (uint64_t)parse_int_const(cur, 64);
          expect(cur, ")");
          if (lo > hi || hi > fn->out_bytes) {
            unsupported(cur->line, "initializes(%llu, %llu) exceeds --out-bytes %u",
                        (unsigned long long)lo, (unsigned long long)hi, fn->out_bytes);
          }
        }
      } else {
        unsupported(cur->line, "unsupported parameter attribute '%s'", peek(cur));
      }
    }
    if (p_readnone && (p_readonly || p_writeonly || p_writable || p_initializes)) {
      unsupported(cur->line, "conflicting parameter attributes with 'readnone'");
    }
    arg->name = next_tok(cur);
  }
  parse_fn_trailing_attrs(cur, fn);
}

/* The entry block of clang output has no label line; its implicit name is the next free number. */
static const char *entry_label(const fn_t *fn) {
  int unnamed = 0;
  for (int i = 0; i < fn->arg_count; i++) {
    if (all_digits(fn->args[i].name + 1)) {
      unnamed++;
    }
  }
  return fmt_text("%d", unnamed);
}

static void lower_ovf(fn_t *fn);
static void lower_ptestz(fn_t *fn);
static void lower_pternlog(fn_t *fn);
static void lower_addp(fn_t *fn);
static void lower_dot(fn_t *fn);
static void lower_narrow_mul(fn_t *fn);
static void lower_vec_ops(fn_t *fn);
static void lower_const_globals(fn_t *fn);
static void lower_memset(fn_t *fn);
static void resolve_slots(fn_t *fn);

static int cg_hex_nibble(char c) {
  if (c >= '0' && c <= '9') {
    return c - '0';
  }
  if (c >= 'a' && c <= 'f') {
    return 10 + (c - 'a');
  }
  if (c >= 'A' && c <= 'F') {
    return 10 + (c - 'A');
  }
  return -1;
}

static void cg_skip_ws(const char *s, size_t len, size_t *p) {
  while (*p < len && (s[*p] == ' ' || s[*p] == '\t' || s[*p] == '\r')) {
    (*p)++;
  }
}

static bool cg_parse_i8_val(const char *s, size_t len, size_t *p, uint8_t *out) {
  cg_skip_ws(s, len, p);
  bool neg = false;
  if (*p < len && s[*p] == '-') {
    neg = true;
    (*p)++;
  }
  size_t vstart = *p;
  uint32_t val = 0;
  while (*p < len && s[*p] >= '0' && s[*p] <= '9') {
    val = val * 10 + (uint32_t)(s[*p] - '0');
    if (val > 256) {
      return false;
    }
    (*p)++;
  }
  if (*p == vstart || (neg ? val > 128 : val > 255)) {
    return false;
  }
  *out = neg ? (uint8_t)(0U - val) : (uint8_t)val;
  return true;
}

static bool cg_parse_byte_array_type(const char *s, size_t len, size_t *p, uint32_t max_len, uint32_t *out_len) {
  cg_skip_ws(s, len, p);
  if (*p >= len || s[*p] != '[') {
    return false;
  }
  (*p)++;
  cg_skip_ws(s, len, p);
  uint32_t arr_len = 0;
  size_t dstart = *p;
  while (*p < len && s[*p] >= '0' && s[*p] <= '9') {
    uint32_t d = (uint32_t)(s[*p] - '0');
    if (arr_len > max_len) {
      return false;
    }
    arr_len = arr_len * 10 + d;
    (*p)++;
  }
  if (*p == dstart || arr_len < 1 || arr_len > max_len) {
    return false;
  }
  cg_skip_ws(s, len, p);
  if (*p >= len || s[*p] != 'x') {
    return false;
  }
  (*p)++;
  cg_skip_ws(s, len, p);
  if (*p + 2 > len || s[*p] != 'i' || s[*p + 1] != '8') {
    return false;
  }
  *p += 2;
  cg_skip_ws(s, len, p);
  if (*p >= len || s[*p] != ']') {
    return false;
  }
  (*p)++;
  *out_len = arr_len;
  return true;
}

static bool cg_parse_byte_array_init(const char *s, size_t len, size_t *p, uint32_t arr_len, uint8_t *dst) {
  cg_skip_ws(s, len, p);
  if (*p + 15 <= len && memcmp(s + *p, "zeroinitializer", 15) == 0 &&
      (*p + 15 == len || !is_word_char(s[*p + 15]))) {
    memset(dst, 0, arr_len);
    *p += 15;
    return true;
  }
  if (*p + 2 <= len && s[*p] == 'c' && s[*p + 1] == '"') {
    *p += 2;
    uint32_t count = 0;
    while (*p < len && s[*p] != '"') {
      uint8_t b = 0;
      if (s[*p] == '\\') {
        if (*p + 2 >= len) {
          return false;
        }
        int hi = cg_hex_nibble(s[*p + 1]);
        int lo = cg_hex_nibble(s[*p + 2]);
        if (hi < 0 || lo < 0) {
          return false;
        }
        b = (uint8_t)((hi << 4) | lo);
        *p += 3;
      } else {
        b = (uint8_t)(unsigned char)s[(*p)++];
      }
      if (count >= arr_len) {
        return false;
      }
      dst[count++] = b;
    }
    if (*p >= len || s[*p] != '"' || count != arr_len) {
      return false;
    }
    (*p)++;
    return true;
  }
  if (*p < len && s[*p] == '[') {
    (*p)++;
    for (uint32_t i = 0; i < arr_len; i++) {
      if (i > 0) {
        cg_skip_ws(s, len, p);
        if (*p >= len || s[*p] != ',') {
          return false;
        }
        (*p)++;
      }
      cg_skip_ws(s, len, p);
      if (*p + 2 > len || s[*p] != 'i' || s[*p + 1] != '8' ||
          (*p + 2 < len && is_word_char(s[*p + 2]))) {
        return false;
      }
      *p += 2;
      if (!cg_parse_i8_val(s, len, p, &dst[i])) {
        return false;
      }
    }
    cg_skip_ws(s, len, p);
    if (*p >= len || s[*p] != ']') {
      return false;
    }
    (*p)++;
    return true;
  }
  return false;
}

/* Best-effort parser for top-level non-interposable constant byte arrays:
   @name = (private|internal) [unnamed_addr|local_unnamed_addr|dso_local|hidden]... constant [N x i8] <init>[, align ...]
   Also supports packed structs of byte arrays / i8 fields emitted by clang for zero-tailed LUTs:
   @name = (private|internal) [mods...] constant <{ F1, F2, ... }> (<{ F1 init1, ... }> | zeroinitializer)[, align ...]
   Only `private` and `internal` linkage are accepted so link-time interposition (weak/linkonce/external)
   can never silently alter runtime values. Unrecognized or oversized globals are silently ignored so
   unrelated module tables do not break parsing; if the target function references one, lowering refuses it. */
static void try_parse_const_global(const char *s, size_t len, fn_t *fn) {
  static const char *const mods[] = {"unnamed_addr", "local_unnamed_addr", "dso_local", "hidden"};
  if (fn->const_global_count >= MAX_CONST_GLOBALS) {
    return;
  }
  size_t p = 0;
  cg_skip_ws(s, len, &p);
  if (p >= len || s[p] != '@') {
    return;
  }
  size_t name_start = p++;
  if (p >= len || s[p] == '"') {
    return;
  }
  while (p < len && is_word_char(s[p])) {
    p++;
  }
  if (p == name_start + 1) {
    return;
  }
  size_t name_len = p - name_start;
  cg_skip_ws(s, len, &p);
  if (p >= len || s[p] != '=') {
    return;
  }
  p++;
  /* Any second definition of an already-recorded global (even a non-constant one) makes it ambiguous. */
  for (int i = 0; i < fn->const_global_count; i++) {
    if (strlen(fn->const_globals[i].name) == name_len &&
        memcmp(fn->const_globals[i].name, s + name_start, name_len) == 0) {
      fn->const_globals[i].ambiguous = true;
      return;
    }
  }
  bool has_local_linkage = false;
  bool found_constant = false;
  for (;;) {
    cg_skip_ws(s, len, &p);
    size_t wstart = p;
    while (p < len && is_word_char(s[p])) {
      p++;
    }
    size_t wlen = p - wstart;
    if (wlen == 0) {
      return;
    }
    if (wlen == 8 && memcmp(s + wstart, "constant", 8) == 0) {
      found_constant = true;
      break;
    }
    if ((wlen == 7 && memcmp(s + wstart, "private", 7) == 0) ||
        (wlen == 8 && memcmp(s + wstart, "internal", 8) == 0)) {
      has_local_linkage = true;
      continue;
    }
    bool ok = false;
    for (size_t i = 0; i < sizeof(mods) / sizeof(mods[0]); i++) {
      if (strlen(mods[i]) == wlen && memcmp(s + wstart, mods[i], wlen) == 0) {
        ok = true;
        break;
      }
    }
    if (!ok) {
      return;
    }
  }
  if (!found_constant || !has_local_linkage) {
    return;
  }
  cg_skip_ws(s, len, &p);
  uint32_t arr_len = 0;
  uint8_t tmp[MAX_CONST_GLOBAL_BYTES];
  if (p < len && s[p] == '[') {
    if (!cg_parse_byte_array_type(s, len, &p, MAX_CONST_GLOBAL_BYTES, &arr_len)) {
      return;
    }
    if (!cg_parse_byte_array_init(s, len, &p, arr_len, tmp)) {
      return;
    }
  } else if (p + 2 <= len && s[p] == '<' && s[p + 1] == '{') {
    /* Packed struct of [Ni x i8] and/or i8 fields (no padding). */
    p += 2;
    bool field_is_array[MAX_CONST_GLOBAL_BYTES];
    uint32_t field_len[MAX_CONST_GLOBAL_BYTES];
    uint32_t field_count = 0;
    uint32_t total_len = 0;
    for (;;) {
      cg_skip_ws(s, len, &p);
      if (field_count > 0) {
        if (p + 2 <= len && s[p] == '}' && s[p + 1] == '>') {
          p += 2;
          break;
        }
        if (p >= len || s[p] != ',') {
          return;
        }
        p++;
        cg_skip_ws(s, len, &p);
      }
      if (field_count >= MAX_CONST_GLOBAL_BYTES || total_len >= MAX_CONST_GLOBAL_BYTES) {
        return;
      }
      uint32_t rem = MAX_CONST_GLOBAL_BYTES - total_len;
      if (p < len && s[p] == '[') {
        uint32_t flen = 0;
        if (!cg_parse_byte_array_type(s, len, &p, rem, &flen)) {
          return;
        }
        field_is_array[field_count] = true;
        field_len[field_count] = flen;
        total_len += flen;
        field_count++;
      } else if (p + 2 <= len && s[p] == 'i' && s[p + 1] == '8' &&
                 (p + 2 == len || !is_word_char(s[p + 2]))) {
        p += 2;
        field_is_array[field_count] = false;
        field_len[field_count] = 1;
        total_len += 1;
        field_count++;
      } else {
        return;
      }
    }
    if (field_count == 0 || total_len < 1 || total_len > MAX_CONST_GLOBAL_BYTES) {
      return;
    }
    arr_len = total_len;
    cg_skip_ws(s, len, &p);
    if (p + 15 <= len && memcmp(s + p, "zeroinitializer", 15) == 0 &&
        (p + 15 == len || !is_word_char(s[p + 15]))) {
      memset(tmp, 0, arr_len);
      p += 15;
    } else if (p + 2 <= len && s[p] == '<' && s[p + 1] == '{') {
      p += 2;
      uint32_t off = 0;
      for (uint32_t fi = 0; fi < field_count; fi++) {
        if (fi > 0) {
          cg_skip_ws(s, len, &p);
          if (p >= len || s[p] != ',') {
            return;
          }
          p++;
        }
        cg_skip_ws(s, len, &p);
        if (field_is_array[fi]) {
          uint32_t vlen = 0;
          if (!cg_parse_byte_array_type(s, len, &p, MAX_CONST_GLOBAL_BYTES, &vlen) ||
              vlen != field_len[fi]) {
            return;
          }
          if (!cg_parse_byte_array_init(s, len, &p, vlen, tmp + off)) {
            return;
          }
        } else {
          if (p + 2 > len || s[p] != 'i' || s[p + 1] != '8' ||
              (p + 2 < len && is_word_char(s[p + 2]))) {
            return;
          }
          p += 2;
          if (!cg_parse_i8_val(s, len, &p, &tmp[off])) {
            return;
          }
        }
        off += field_len[fi];
      }
      cg_skip_ws(s, len, &p);
      if (p + 2 > len || s[p] != '}' || s[p + 1] != '>') {
        return;
      }
      p += 2;
    } else {
      return;
    }
  } else {
    return;
  }
  cg_skip_ws(s, len, &p);
  if (p < len && s[p] != ',' && s[p] != ';') {
    return;
  }
  char *gname = arena_strndup(s + name_start, name_len);
  for (int i = 0; i < fn->const_global_count; i++) {
    if (strcmp(fn->const_globals[i].name, gname) == 0) {
      fn->const_globals[i].ambiguous = true;
      return;
    }
  }
  uint8_t *copy = arena_alloc(arr_len);
  memcpy(copy, tmp, arr_len);
  fn->const_globals[fn->const_global_count].name = gname;
  fn->const_globals[fn->const_global_count].len = arr_len;
  fn->const_globals[fn->const_global_count].bytes = copy;
  fn->const_globals[fn->const_global_count].ambiguous = false;
  fn->const_global_count++;
}

/* The model takes the allocation size of iN (N = 8 .. 128) to be N / 8 bytes, which is the getelementptr
   step and the size of an alloca, and pointers and their indices in address space 0 to be 64 bits.
   A data layout that gives iN an ABI alignment above its size (padding it) or other pointer or index
   widths is refused. */
static void check_layout(const char *quoted, int line) {
  size_t len = strlen(quoted);
  if (len < 2 || quoted[0] != '"' || quoted[len - 1] != '"') {
    unsupported(line, "malformed target datalayout");
  }
  char *spec = arena_strndup(quoted + 1, len - 2);
  if (strchr(spec, '\\') != NULL) {
    unsupported(line, "escaped characters in target datalayout are not supported");
  }
  for (char *item = strtok(spec, "-"); item != NULL; item = strtok(NULL, "-")) {
    unsigned a = 0, b = 0, c = 0, d = 0, e = 0;
    if (item[0] == 'i' && sscanf(item, "i%u:%u", &a, &b) == 2) {
      /* A width without its own entry takes the alignment of the next wider entry, or of the
         widest when none is wider; i8 .. i64 always have one. Any entry aligned above 128 bits
         could therefore pad i128. */
      if (((a == 8 || a == 16 || a == 32 || a == 64 || a == 128) && b > a) || b > 128) {
        unsupported(line, "a datalayout that aligns i%u to %u bits is not supported", a, b);
      }
    } else if (item[0] == 'f' && sscanf(item, "f%u:%u", &a, &b) == 2) {
      if (a == 64 && b > 64) {
        unsupported(line, "a datalayout that aligns f64 to %u bits is not supported", b);
      }
    } else if (item[0] == 'p' && (item[1] == ':' || (item[1] == '0' && item[2] == ':'))) {
      int n = sscanf(item + (item[1] == ':' ? 2 : 3), "%u:%u:%u:%u", &a, &b, &c, &d);
      (void)e;
      if (n < 1 || a != 64 || (n == 4 && d != 64)) {
        unsupported(line, "a datalayout with %s pointers in address space 0 is not supported", item);
      }
    }
  }
}

static bool same_local_name(const char *a, const char *b) {
  if (all_digits(a) && all_digits(b)) {
    while (a[0] == '0' && a[1] != '\0') {
      a++;
    }
    while (b[0] == '0' && b[1] != '\0') {
      b++;
    }
  }
  return strcmp(a, b) == 0;
}

static void validate_returned_param(const fn_t *fn, bool explicit_entry_label) {
  if (fn->returned_param < 0) {
    return;
  }
  const char *ret_name = fn->args[fn->returned_param].name;
  for (int i = 0; i < fn->arg_count; i++) {
    if (i != fn->returned_param && same_local_name(fn->args[i].name + 1, ret_name + 1)) {
      unsupported(fn->line, "value '%s' is defined twice", ret_name);
    }
  }
  /* Skip block 0 only when it is the synthetic implicit entry block, not an explicit label. */
  for (int b = explicit_entry_label ? 0 : 1; b < fn->block_count; b++) {
    if (same_local_name(fn->blocks[b].label, ret_name + 1)) {
      unsupported(fn->blocks[b].label_line, "value '%s' is defined twice", ret_name);
    }
  }
  for (int i = 0; i < fn->ins_count; i++) {
    const ins_t *ins = &fn->ins[i];
    if (ins->dst != NULL && same_local_name(ins->dst + 1, ret_name + 1)) {
      unsupported(ins->line, "value '%s' is defined twice", ret_name);
    }
    if (ins->op == OP_RET) {
      if (ins->a.ref == NULL || strcmp(ins->a.ref, ret_name) != 0) {
        unsupported(ins->line, "returned parameter attribute requires every ret to return '%s'", ret_name);
      }
    }
  }
}

static opnd_t make_const_opnd(uint32_t bits, u128 val);

static fn_t *parse_module_fn(const char *path, const char *text, size_t len, const char *fn_name,
                             out_cfg_t out_cfg, bool require_local_linkage, int call_line,
                             const char **call_stack, int depth, int *inline_seq, int *inline_count);

static opnd_t inline_opnd(opnd_t o, const fn_t *callee, const ins_t *call, int seq) {
  if (o.ref == NULL) {
    return o;
  }
  for (int j = 0; j < callee->arg_count; j++) {
    if (same_local_name(o.ref + 1, callee->args[j].name + 1)) {
      return call->call_args[j];
    }
  }
  opnd_t res = o;
  res.ref = fmt_text("%%__inl_r_%d_%s", seq, o.ref + 1);
  return res;
}

static const char *inline_label(const char *lbl, int seq) {
  return fmt_text("__inl_b_%d_%s", seq, lbl);
}

static bool inline_seq_in_use(const fn_t *fn, int seq) {
  const char *pb = fmt_text("__inl_b_%d_", seq);
  const char *pc = fmt_text("__inl_c_%d", seq);
  const char *pr = fmt_text("%%__inl_r_%d_", seq);
  const char *pt = fmt_text("%%__inl_t_%d_", seq);
  size_t lb = strlen(pb), lr = strlen(pr), lt = strlen(pt);
  for (int b = 0; b < fn->block_count; b++) {
    const char *lbl = fn->blocks[b].label;
    if (strcmp(lbl, pc) == 0 || strncmp(lbl, pb, lb) == 0) {
      return true;
    }
  }
  for (int i = 0; i < fn->arg_count; i++) {
    const char *nm = fn->args[i].name;
    if (strncmp(nm, pr, lr) == 0 || strncmp(nm, pt, lt) == 0) {
      return true;
    }
  }
  for (int i = 0; i < fn->ins_count; i++) {
    const char *dst = fn->ins[i].dst;
    if (dst != NULL && (strncmp(dst, pr, lr) == 0 || strncmp(dst, pt, lt) == 0)) {
      return true;
    }
  }
  return false;
}

static bool ptr_is_guaranteed_defined(fn_t *fn, const char *ref, int depth) {
  if (ref == NULL || ref[0] != '%') {
    return false;
  }
  for (int i = 0; i < fn->arg_count; i++) {
    if (fn->args[i].ty.kind == TY_PTR && same_local_name(fn->args[i].name + 1, ref + 1)) {
      /* Inside a nested callee, propagate the inner noundef requirement onto this callee's
         parameter so the outer caller boundary checks it before substituting any derived pointer. */
      if (depth > 0) {
        fn->args[i].is_noundef = true;
      }
      return true;
    }
  }
  for (int i = 0; i < fn->ins_count; i++) {
    if (fn->ins[i].op == OP_ALLOCA && fn->ins[i].dst != NULL &&
        same_local_name(fn->ins[i].dst + 1, ref + 1)) {
      return true;
    }
  }
  return false;
}

static bool ptr_may_derive_from_alloca(const fn_t *fn, const char *ref) {
  const char *cur = ref;
  for (int step = 0; step <= fn->ins_count && cur != NULL && cur[0] == '%'; step++) {
    for (int i = 0; i < fn->arg_count; i++) {
      if (fn->args[i].ty.kind == TY_PTR && same_local_name(fn->args[i].name + 1, cur + 1)) {
        return false;
      }
    }
    const ins_t *def = NULL;
    for (int i = 0; i < fn->ins_count; i++) {
      if (fn->ins[i].dst != NULL && same_local_name(fn->ins[i].dst + 1, cur + 1)) {
        def = &fn->ins[i];
        break;
      }
    }
    if (def == NULL) {
      return true;
    }
    if (def->op == OP_ALLOCA) {
      return true;
    }
    if (def->op == OP_GEP) {
      if (def->global_name != NULL) {
        return false;
      }
      cur = def->a.ref;
      continue;
    }
    return true;
  }
  return true;
}

static void inl_push_ins(ins_t *out, int *out_count, int cap, const ins_t *ins) {
  if (*out_count >= cap) {
    unsupported(ins->line, "more than %d instructions after inlining", MAX_INSTRUCTIONS);
  }
  out[(*out_count)++] = *ins;
}

static void rewrite_phi_incoming(ins_t *ins, const char *old_lbl, const char *new_lbl) {
  if (ins->op != OP_PHI) {
    return;
  }
  bool changed = false;
  for (int j = 0; j < ins->incoming_count; j++) {
    if (same_local_name(ins->incoming_label[j], old_lbl)) {
      changed = true;
      break;
    }
  }
  if (!changed) {
    return;
  }
  const char **labels = arena_alloc(sizeof(char *) * (size_t)ins->incoming_count);
  for (int j = 0; j < ins->incoming_count; j++) {
    labels[j] = same_local_name(ins->incoming_label[j], old_lbl) ? new_lbl : ins->incoming_label[j];
  }
  ins->incoming_label = labels;
}

/* Inline calls to same-module `internal`/`private` helper functions (non-recursive, bounded depth). */
static void lower_inline_calls(fn_t *fn, const char *path, const char *text, size_t len,
                               const attr_table_t *attr_table, const char **call_stack, int depth,
                               int *inline_seq, int *inline_count) {
  for (;;) {
    int call_block = -1;
    int call_pos = -1;
    for (int b = 0; b < fn->block_count && call_block < 0; b++) {
      for (int k = 0; k < fn->blocks[b].count; k++) {
        if (fn->ins[fn->blocks[b].first + k].op == OP_USER_CALL) {
          call_block = b;
          call_pos = k;
          break;
        }
      }
    }
    if (call_block < 0) {
      return;
    }
    const ins_t *call = &fn->ins[fn->blocks[call_block].first + call_pos];
    if (*inline_count >= MAX_INLINE_CALLS) {
      unsupported(call->line, "more than %d inlined calls", MAX_INLINE_CALLS);
    }
    (*inline_count)++;
    for (int d = 0; d <= depth; d++) {
      if (strcmp(call_stack[d], call->callee_name) == 0) {
        unsupported(call->line, "recursive call to '@%s' is not supported", call->callee_name);
      }
    }
    if (depth + 1 > MAX_INLINE_DEPTH) {
      unsupported(call->line, "inlining depth exceeds %d at call to '@%s'", MAX_INLINE_DEPTH, call->callee_name);
    }
    call_stack[depth + 1] = call->callee_name;
    out_cfg_t no_out = {-1, 0, OUT_INIT_POISON};
    fn_t *callee = parse_module_fn(path, text, len, call->callee_name, no_out, true, call->line,
                                   call_stack, depth + 1, inline_seq, inline_count);
    if (callee->cconv != call->call_cconv) {
      unsupported(call->line, "calling convention mismatch in call to '@%s'", call->callee_name);
    }
    if (callee->ret_void || !ty_eq(callee->ret_ty, call->ty)) {
      unsupported(call->line, "return type mismatch in call to '@%s'", call->callee_name);
    }
    if (callee->arg_count != call->call_arg_count) {
      unsupported(call->line, "argument count mismatch in call to '@%s' (expected %d, got %d)",
                  call->callee_name, callee->arg_count, call->call_arg_count);
    }
    int ptr_arg_count = 0;
    bool any_ptr_readonly = false;
    bool any_ptr_readnone = false;
    bool any_ptr_noalias = false;
    for (int j = 0; j < callee->arg_count; j++) {
      if (!ty_eq(callee->args[j].ty, call->call_arg_ty[j])) {
        unsupported(call->line, "argument type mismatch for parameter %d in call to '@%s'", j, call->callee_name);
      }
      if (call->call_arg_ty[j].kind == TY_PTR) {
        ptr_arg_count++;
        if ((call->call_arg_noundef[j] || callee->args[j].is_noundef) &&
            !ptr_is_guaranteed_defined(fn, call->call_args[j].ref, depth)) {
          unsupported(call->line, "potentially poison pointer passed to noundef parameter %d of '@%s'", j,
                      call->callee_name);
        }
        if (call->is_tail_call && ptr_may_derive_from_alloca(fn, call->call_args[j].ref)) {
          unsupported(call->line, "tail call passing caller alloca to '@%s' is undefined behaviour (not supported)",
                      call->callee_name);
        }
        if (call->call_arg_readonly[j] || callee->args[j].is_readonly) {
          any_ptr_readonly = true;
        }
        if (call->call_arg_readnone[j] || callee->args[j].is_readnone) {
          any_ptr_readnone = true;
        }
        if (call->call_arg_noalias[j] || callee->args[j].is_noalias) {
          any_ptr_noalias = true;
        }
      }
    }

    bool call_forbids_read = false;
    bool call_forbids_write = false;
    for (int g = 0; g < call->call_attr_group_count; g++) {
      inspect_attr_group(attr_table, call->call_attr_groups[g], call->line, true, &call_forbids_read,
                         &call_forbids_write);
    }
    bool callee_reads = false;
    bool callee_writes = false;
    for (int i = 0; i < callee->ins_count; i++) {
      const ins_t *ci = &callee->ins[i];
      if (ci->op == OP_ALLOCA) {
        unsupported(call->line, "inlining a callee with alloca ('@%s') is not supported", call->callee_name);
      }
      if (ci->op == OP_LOAD && ci->global_name == NULL) {
        callee_reads = true;
      }
      if (ci->op == OP_STORE || (ci->op == OP_MEMSET && ci->memset_len > 0)) {
        callee_writes = true;
      }
    }
    if (callee_reads && (callee->forbids_argmem_read || call_forbids_read)) {
      unsupported(call->line, "call-site or callee attribute forbids memory reads in '@%s'", call->callee_name);
    }
    if (callee_writes && (callee->forbids_argmem_write || call_forbids_write)) {
      unsupported(call->line, "call-site or callee attribute forbids memory writes in '@%s'", call->callee_name);
    }
    if (callee_reads && any_ptr_readnone) {
      unsupported(call->line, "memory read in '@%s' with readnone pointer parameter is not supported",
                  call->callee_name);
    }
    if (callee_writes && (any_ptr_readonly || any_ptr_readnone)) {
      unsupported(call->line, "memory write in '@%s' with readonly/readnone pointer parameter is not supported",
                  call->callee_name);
    }
    if (callee_writes && ptr_arg_count >= 2 && any_ptr_noalias) {
      unsupported(call->line, "noalias pointer argument with memory write in '@%s' is not supported",
                  call->callee_name);
    }

    while (inline_seq_in_use(fn, *inline_seq)) {
      (*inline_seq)++;
    }
    int seq = (*inline_seq)++;
    const char *orig_lbl = fn->blocks[call_block].label;
    const char *cont_lbl = fmt_text("__inl_c_%d", seq);
    const char *callee_entry_lbl = inline_label(callee->blocks[0].label, seq);

    int need_ins = fn->ins_count + callee->ins_count + callee->arg_count + 8;
    int need_blocks = fn->block_count + callee->block_count + 1;
    if (need_ins > MAX_INSTRUCTIONS) {
      unsupported(call->line, "more than %d instructions after inlining", MAX_INSTRUCTIONS);
    }
    if (need_blocks > MAX_BLOCKS) {
      unsupported(call->line, "more than %d basic blocks after inlining", MAX_BLOCKS);
    }
    ins_t *new_ins = arena_alloc(sizeof(ins_t) * (size_t)need_ins);
    block_t *new_blocks = arena_alloc(sizeof(block_t) * (size_t)need_blocks);
    int new_ins_count = 0;
    int new_block_count = 0;

    opnd_t *ret_vals = arena_alloc(sizeof(opnd_t) * MAX_PHI_INCOMING);
    const char **ret_labels = arena_alloc(sizeof(char *) * MAX_PHI_INCOMING);
    int ret_count = 0;

    for (int b = 0; b < fn->block_count; b++) {
      if (b != call_block) {
        int first = new_ins_count;
        for (int k = 0; k < fn->blocks[b].count; k++) {
          ins_t copy = fn->ins[fn->blocks[b].first + k];
          rewrite_phi_incoming(&copy, orig_lbl, cont_lbl);
          inl_push_ins(new_ins, &new_ins_count, need_ins, &copy);
        }
        new_blocks[new_block_count].label = fn->blocks[b].label;
        new_blocks[new_block_count].first = first;
        new_blocks[new_block_count].count = new_ins_count - first;
        new_blocks[new_block_count].label_line = fn->blocks[b].label_line;
        new_block_count++;
        continue;
      }

      /* 1. Pre-call prefix block (keeps orig_lbl). */
      int pre_first = new_ins_count;
      for (int k = 0; k < call_pos; k++) {
        ins_t copy = fn->ins[fn->blocks[b].first + k];
        rewrite_phi_incoming(&copy, orig_lbl, cont_lbl);
        inl_push_ins(new_ins, &new_ins_count, need_ins, &copy);
      }
      for (int j = 0; j < callee->arg_count; j++) {
        if ((call->call_arg_noundef[j] || callee->args[j].is_noundef) && call->call_arg_ty[j].kind == TY_INT) {
          ins_t nd = {0};
          nd.op = OP_OR;
          nd.line = call->line;
          nd.dst = fmt_text("%%__inl_t_%d_argnd_%d", seq, j);
          nd.ty = call->call_arg_ty[j];
          nd.a = call->call_args[j];
          nd.b = make_const_opnd(nd.ty.bits, 0);
          nd.result_noundef = true;
          inl_push_ins(new_ins, &new_ins_count, need_ins, &nd);
        }
      }
      ins_t br_entry = {0};
      br_entry.op = OP_BR;
      br_entry.line = call->line;
      br_entry.target_true = callee_entry_lbl;
      inl_push_ins(new_ins, &new_ins_count, need_ins, &br_entry);
      new_blocks[new_block_count].label = orig_lbl;
      new_blocks[new_block_count].first = pre_first;
      new_blocks[new_block_count].count = new_ins_count - pre_first;
      new_blocks[new_block_count].label_line = fn->blocks[b].label_line;
      new_block_count++;

      /* 2. Callee blocks (alpha-renamed, OP_RET rewritten to OP_BR cont_lbl). */
      for (int cb = 0; cb < callee->block_count; cb++) {
        const char *cb_lbl = inline_label(callee->blocks[cb].label, seq);
        int cb_first = new_ins_count;
        for (int ck = 0; ck < callee->blocks[cb].count; ck++) {
          ins_t ci = callee->ins[callee->blocks[cb].first + ck];
          if (ci.op == OP_RET) {
            if (ret_count >= MAX_PHI_INCOMING) {
              unsupported(call->line, "callee '@%s' has more than %d returns", call->callee_name, MAX_PHI_INCOMING);
            }
            ret_vals[ret_count] = inline_opnd(ci.a, callee, call, seq);
            ret_labels[ret_count] = cb_lbl;
            ret_count++;
            ins_t br_cont = {0};
            br_cont.op = OP_BR;
            br_cont.line = ci.line;
            br_cont.target_true = cont_lbl;
            inl_push_ins(new_ins, &new_ins_count, need_ins, &br_cont);
            continue;
          }
          if (ci.dst != NULL) {
            ci.dst = fmt_text("%%__inl_r_%d_%s", seq, ci.dst + 1);
          }
          ci.a = inline_opnd(ci.a, callee, call, seq);
          ci.b = inline_opnd(ci.b, callee, call, seq);
          ci.c = inline_opnd(ci.c, callee, call, seq);
          for (int t = 0; t < ci.tbl_count; t++) {
            ci.tbl[t] = inline_opnd(ci.tbl[t], callee, call, seq);
          }
          if (ci.op == OP_PHI) {
            opnd_t *inc = arena_alloc(sizeof(opnd_t) * (size_t)ci.incoming_count);
            const char **lbls = arena_alloc(sizeof(char *) * (size_t)ci.incoming_count);
            for (int j = 0; j < ci.incoming_count; j++) {
              inc[j] = inline_opnd(ci.incoming[j], callee, call, seq);
              lbls[j] = inline_label(ci.incoming_label[j], seq);
            }
            ci.incoming = inc;
            ci.incoming_label = lbls;
          }
          if (ci.target_true != NULL) {
            ci.target_true = inline_label(ci.target_true, seq);
          }
          if (ci.target_false != NULL) {
            ci.target_false = inline_label(ci.target_false, seq);
          }
          if (ci.op == OP_SWITCH && ci.case_count > 0) {
            const char **cl = arena_alloc(sizeof(char *) * (size_t)ci.case_count);
            for (int j = 0; j < ci.case_count; j++) {
              cl[j] = inline_label(ci.case_label[j], seq);
            }
            ci.case_label = cl;
          }
          inl_push_ins(new_ins, &new_ins_count, need_ins, &ci);
        }
        new_blocks[new_block_count].label = cb_lbl;
        new_blocks[new_block_count].first = cb_first;
        new_blocks[new_block_count].count = new_ins_count - cb_first;
        new_blocks[new_block_count].label_line = callee->blocks[cb].label_line;
        new_block_count++;
      }

      if (ret_count == 0) {
        unsupported(call->line, "callee '@%s' has no ret instruction", call->callee_name);
      }

      /* 3. Post-call continuation block (cont_lbl). */
      int post_first = new_ins_count;
      bool need_callee_chk = callee->ret_range.present || callee->ret_noundef;
      bool need_call_chk = call->result_range.present || call->result_noundef;
      const char *merge_dst = (need_callee_chk || need_call_chk) ? fmt_text("%%__inl_t_%d_ret", seq) : call->dst;

      if (ret_count == 1) {
        ins_t mv = {0};
        mv.op = OP_OR;
        mv.line = call->line;
        mv.dst = merge_dst;
        mv.ty = call->ty;
        mv.a = ret_vals[0];
        mv.b = make_const_opnd(call->ty.bits, 0);
        inl_push_ins(new_ins, &new_ins_count, need_ins, &mv);
      } else {
        ins_t phi = {0};
        phi.op = OP_PHI;
        phi.line = call->line;
        phi.dst = merge_dst;
        phi.ty = call->ty;
        phi.incoming_count = ret_count;
        phi.incoming = ret_vals;
        phi.incoming_label = ret_labels;
        inl_push_ins(new_ins, &new_ins_count, need_ins, &phi);
      }

      const char *cur_ref = merge_dst;
      if (need_callee_chk) {
        const char *next_dst = need_call_chk ? fmt_text("%%__inl_t_%d_ret2", seq) : call->dst;
        ins_t chk = {0};
        chk.op = OP_OR;
        chk.line = call->line;
        chk.dst = next_dst;
        chk.ty = call->ty;
        chk.a = (opnd_t){cur_ref, NULL, NULL, 0};
        chk.b = make_const_opnd(call->ty.bits, 0);
        chk.result_range = callee->ret_range;
        chk.result_noundef = callee->ret_noundef;
        inl_push_ins(new_ins, &new_ins_count, need_ins, &chk);
        cur_ref = next_dst;
      }
      if (need_call_chk) {
        ins_t chk = {0};
        chk.op = OP_OR;
        chk.line = call->line;
        chk.dst = call->dst;
        chk.ty = call->ty;
        chk.a = (opnd_t){cur_ref, NULL, NULL, 0};
        chk.b = make_const_opnd(call->ty.bits, 0);
        chk.result_range = call->result_range;
        chk.result_noundef = call->result_noundef;
        inl_push_ins(new_ins, &new_ins_count, need_ins, &chk);
      }

      for (int k = call_pos + 1; k < fn->blocks[b].count; k++) {
        ins_t copy = fn->ins[fn->blocks[b].first + k];
        inl_push_ins(new_ins, &new_ins_count, need_ins, &copy);
      }
      new_blocks[new_block_count].label = cont_lbl;
      new_blocks[new_block_count].first = post_first;
      new_blocks[new_block_count].count = new_ins_count - post_first;
      new_blocks[new_block_count].label_line = call->line;
      new_block_count++;
    }

    fn->ins = new_ins;
    fn->ins_count = new_ins_count;
    fn->blocks = new_blocks;
    fn->block_count = new_block_count;
  }
}

static fn_t *parse_module_fn(const char *path, const char *text, size_t len, const char *fn_name,
                             out_cfg_t out_cfg, bool require_local_linkage, int call_line,
                             const char **call_stack, int depth, int *inline_seq, int *inline_count) {
  g_file = path;
  if (depth == 0) {
    check_input_bytes(text, len);
  }
  fn_t *fn = arena_alloc(sizeof(fn_t));
  fn->out_param = out_cfg.param;
  fn->out_bytes = out_cfg.bytes;
  fn->out_init = out_cfg.init;
  fn->returned_param = -1;
  int ins_cap = 64;
  int block_cap = 16;
  fn->ins = arena_alloc(sizeof(ins_t) * (size_t)ins_cap);
  fn->blocks = arena_alloc(sizeof(block_t) * (size_t)block_cap);
  const char *wanted = fmt_text("@%s", fn_name);
  bool little_endian = false;
  bool have_layout = false;
  bool in_body = false;
  bool done = false;
  bool in_quote = false;
  bool explicit_entry_label = false;
  int open_switch_idx = -1;
  attr_table_t attr_table = {0};
  int line = 0;
  size_t start = 0;
  while (start < len) {
    size_t end = start;
    while (end < len && text[end] != '\n') {
      end++;
    }
    line++;
    /* Outside the function body only `target datalayout`, `define` and `attributes #N`
       lines matter; other top-level lines (global constants, metadata) are skipped unread,
       so a large table elsewhere in the module does not stop the parse. */
    size_t width = end - start;
    if (!in_body) {
      bool started_in_quote = in_quote;
      for (size_t qi = 0; qi < width; qi++) {
        char qc = text[start + qi];
        if (!in_quote && qc == ';') {
          break;
        }
        if (qc == '"') {
          in_quote = !in_quote;
        }
      }
      if (started_in_quote) {
        start = end + 1;
        continue;
      }
      size_t lead = 0;
      while (lead < width && (text[start + lead] == ' ' || text[start + lead] == '\t')) {
        lead++;
      }
      if (width - lead >= 10 && strncmp(text + start + lead, "attributes", 10) == 0) {
        attr_table_add(&attr_table, text + start, width, line);
        start = end + 1;
        continue;
      }
      if (lead == 0 && width >= 2 && text[start] == '@') {
        if (depth == 0) {
          try_parse_const_global(text + start, width, fn);
        }
        start = end + 1;
        continue;
      }
      if (done || (!(width >= 6 && strncmp(text + start, "target", 6) == 0) &&
                   !(width >= 6 && strncmp(text + start, "define", 6) == 0))) {
        start = end + 1;
        continue;
      }
    }
    cur_t cur = tokenize(text + start, end - start, line);
    start = end + 1;
    if (cur.count == 0) {
      continue;
    }
    if (!in_body) {
      if (cur.count >= 4 && strcmp(cur.tok[0], "target") == 0 && strcmp(cur.tok[1], "datalayout") == 0) {
        have_layout = true;
        little_endian = cur.tok[3][0] == '"' && cur.tok[3][1] == 'e';
        check_layout(cur.tok[3], line);
      }
      if (strcmp(cur.tok[0], "define") != 0) {
        continue;
      }
      bool match = false;
      for (int i = 1; i < cur.count; i++) {
        match = match || (strcmp(cur.tok[i], wanted) == 0 && i + 1 < cur.count && strcmp(cur.tok[i + 1], "(") == 0);
      }
      if (!match) {
        continue;
      }
      if (cur.has_quoted_name) {
        unsupported(line, "quoted names are not supported");
      }
      fn->name = fn_name;
      fn->line = line;
      parse_define(&cur, fn);
      if (require_local_linkage && !fn->is_local_linkage) {
        unsupported(call_line, "call to '@%s' is not supported", fn_name);
      }
      fn->blocks[0].label = entry_label(fn);
      fn->blocks[0].label_line = line;
      fn->block_count = 1;
      in_body = true;
      continue;
    }
    if (cur.has_quoted_name) {
      unsupported(line, "quoted names are not supported");
    }
    if (open_switch_idx >= 0) {
      ins_t *open_switch = &fn->ins[open_switch_idx];
      /* Case lines of a switch: `iN <const>, label %target`, closed by `]`. */
      if (accept(&cur, "]")) {
        parse_trailer(&cur, fn);
        open_switch_idx = -1;
        continue;
      }
      if (open_switch->case_count == MAX_SWITCH_CASES) {
        unsupported(line, "switch has more than %d cases", MAX_SWITCH_CASES);
      }
      if (!ty_eq(parse_int_type(&cur), open_switch->cond_ty)) {
        unsupported(line, "switch case type differs from the condition type");
      }
      u128 case_number = parse_int_const(&cur, open_switch->cond_ty.bits);
      open_switch->case_number[open_switch->case_count] = case_number;
      open_switch->case_value[open_switch->case_count] = bv_lit(open_switch->cond_ty.bits, case_number);
      expect(&cur, ",");
      open_switch->case_label[open_switch->case_count++] = parse_label_ref(&cur);
      if (cur.pos != cur.count) {
        unsupported(line, "unexpected token '%s' after switch case", peek(&cur));
      }
      continue;
    }
    if (strcmp(cur.tok[0], "}") == 0) {
      done = true;
      in_body = false;
      continue;
    }
    if (cur.count == 2 && strcmp(cur.tok[1], ":") == 0) {
      if (fn->block_count == 1 && fn->blocks[0].count == 0 && !explicit_entry_label) {
        fn->blocks[0].label = cur.tok[0];
        fn->blocks[0].label_line = line;
        explicit_entry_label = true;
        continue;
      }
      if (fn->block_count == MAX_BLOCKS) {
        unsupported(line, "more than %d basic blocks", MAX_BLOCKS);
      }
      if (fn->block_count == block_cap) {
        int next_cap = block_cap * 2;
        if (next_cap > MAX_BLOCKS) {
          next_cap = MAX_BLOCKS;
        }
        block_t *grown = arena_alloc(sizeof(block_t) * (size_t)next_cap);
        memcpy(grown, fn->blocks, sizeof(block_t) * (size_t)fn->block_count);
        fn->blocks = grown;
        block_cap = next_cap;
      }
      block_t *block = &fn->blocks[fn->block_count++];
      block->label = cur.tok[0];
      block->first = fn->ins_count;
      block->label_line = line;
      continue;
    }
    if (fn->ins_count == MAX_INSTRUCTIONS) {
      unsupported(line, "more than %d instructions", MAX_INSTRUCTIONS);
    }
    if (fn->ins_count == ins_cap) {
      int next_cap = ins_cap * 2;
      if (next_cap > MAX_INSTRUCTIONS) {
        next_cap = MAX_INSTRUCTIONS;
      }
      ins_t *grown = arena_alloc(sizeof(ins_t) * (size_t)next_cap);
      memcpy(grown, fn->ins, sizeof(ins_t) * (size_t)fn->ins_count);
      fn->ins = grown;
      ins_cap = next_cap;
    }
    parse_instruction(&cur, &fn->ins[fn->ins_count++], fn);
    if (fn->ins[fn->ins_count - 1].op == OP_SWITCH) {
      open_switch_idx = fn->ins_count - 1;
    }
    fn->blocks[fn->block_count - 1].count++;
  }
  if (fn->name == NULL) {
    if (require_local_linkage) {
      unsupported(call_line, "call to '@%s' is not supported", fn_name);
    }
    unsupported(0, "function '%s' not found", fn_name);
  }
  if (!done) {
    unsupported(fn->line, "function body is not closed");
  }
  if (!have_layout) {
    unsupported(0, "no target datalayout line; byte order is unknown");
  }
  if (!little_endian) {
    unsupported(0, "big-endian datalayout is not supported");
  }
  validate_returned_param(fn, explicit_entry_label);
  lower_inline_calls(fn, path, text, len, &attr_table, call_stack, depth, inline_seq, inline_count);
  if (depth > 0) {
    validate_fn_attr_groups(&attr_table, fn);
    return fn;
  }
  lower_ovf(fn);
  lower_ptestz(fn);
  lower_pternlog(fn);
  lower_addp(fn);
  lower_dot(fn);
  lower_vec_ops(fn);
  lower_narrow_mul(fn);
  lower_const_globals(fn);
  lower_memset(fn);
  resolve_slots(fn);
  validate_fn_attr_groups(&attr_table, fn);
  return fn;
}

static fn_t *parse_module_text(const char *path, const char *text, size_t len, const char *fn_name) {
  const char *call_stack[MAX_INLINE_DEPTH + 2];
  call_stack[0] = fn_name;
  int inline_seq = 0;
  int inline_count = 0;
  return parse_module_fn(path, text, len, fn_name, g_out_cfg, false, 0, call_stack, 0, &inline_seq, &inline_count);
}

static fn_t *parse_module(const char *path, const char *fn_name) {
  g_file = path;
  size_t len = 0;
  char *text = read_file(path, &len);
  return parse_module_text(path, text, len, fn_name);
}

/* ---------- local objects ----------
 *
 * Which object each pointer addresses is decided here, statically: an alloca addresses its own
 * object, a getelementptr the object of its base, anything else (parameters, loads of pointers are
 * refused elsewhere) the input buffer. Pointers to a local object become 64-bit offsets in the F*
 * IR (PEquiv.IR.IAlloca), so they may reach only a getelementptr base, the pointer of a load or a
 * store, and llvm.lifetime; every other use is refused. The SMT path refuses local objects.
 */

static opnd_t make_const_opnd(uint32_t bits, u128 val) {
  u128 *lv = arena_alloc(sizeof(u128));
  *lv = val;
  opnd_t o = {NULL, bv_lit(bits, val), lv, 1};
  return o;
}

static opnd_t make_reg_opnd(const char *name) {
  opnd_t o = {name, NULL, NULL, 0};
  return o;
}

static void push_lowered(ins_t *dst_arr, int *count, const ins_t *ins) {
  if (*count >= MAX_INSTRUCTIONS) {
    unsupported(ins->line, "more than %d instructions after lowering", MAX_INSTRUCTIONS);
  }
  dst_arr[(*count)++] = *ins;
}

static opnd_t make_vec_const_opnd(uint32_t lanes, uint32_t bits, const u128 *vals) {
  u128 *lv = arena_alloc(sizeof(u128) * lanes);
  const char **lits = arena_alloc(sizeof(char *) * lanes);
  for (uint32_t i = 0; i < lanes; i++) {
    lv[i] = vals[i] & mask_bits(bits);
    lits[i] = bv_lit(bits, lv[i]);
  }
  opnd_t o = {NULL, NULL, lv, lanes};
  if (lanes == 1) {
    o.lit = lits[0];
    return o;
  }
  sb_t sb = {0};
  sb_add(&sb, "(concat");
  for (uint32_t i = lanes; i > 0; i--) {
    sb_add(&sb, " %s", lits[i - 1]);
  }
  sb_add(&sb, ")");
  o.lit = sb_text(&sb);
  return o;
}

static opnd_t make_vec_splat_const_opnd(uint32_t lanes, uint32_t bits, u128 val) {
  u128 *vals = arena_alloc(sizeof(u128) * lanes);
  for (uint32_t i = 0; i < lanes; i++) {
    vals[i] = val;
  }
  return make_vec_const_opnd(lanes, bits, vals);
}

/* Emit lowering of scalar `elem` (type iW) splatted to `<M x iW>` into `dst` (M * W <= MAX_SCALAR_BITS). */
static void emit_splat_lowered(ins_t *out, int *out_count, int line, const char *dst, ty_t res_ty,
                               opnd_t elem, const char *prefix, int id) {
  uint32_t M = res_ty.lanes;
  uint32_t W = res_ty.bits;
  uint32_t T = M * W;
  if (T > MAX_SCALAR_BITS) {
    unsupported(line, "vector splat result %s exceeds %d bits", ty_name(res_ty), MAX_SCALAR_BITS);
  }
  ty_t lane_ty = {TY_INT, 1, W, false};
  if (M == 1) {
    ins_t bc = {0};
    bc.line = line;
    bc.op = OP_BITCAST;
    bc.dst = dst;
    bc.src_ty = lane_ty;
    bc.ty = res_ty;
    bc.a = elem;
    push_lowered(out, out_count, &bc);
    return;
  }
  ty_t wide_ty = {TY_INT, 1, T, false};
  const char *cur_reg = fmt_text("%%!%s_z_%d", prefix, id);
  ins_t z = {0};
  z.line = line;
  z.op = OP_ZEXT;
  z.dst = cur_reg;
  z.src_ty = lane_ty;
  z.ty = wide_ty;
  z.a = elem;
  push_lowered(out, out_count, &z);
  uint32_t len = 1;
  int step_idx = 0;
  while (len < M) {
    uint32_t step = len < (M - len) ? len : (M - len);
    const char *sh_reg = fmt_text("%%!%s_sh_%d_%d", prefix, id, step_idx);
    const char *or_reg = fmt_text("%%!%s_or_%d_%d", prefix, id, step_idx);
    ins_t sh = {0};
    sh.line = line;
    sh.op = OP_SHL;
    sh.dst = sh_reg;
    sh.ty = wide_ty;
    sh.a = make_reg_opnd(cur_reg);
    sh.b = make_const_opnd(T, (u128)step * W);
    ins_t oi = {0};
    oi.line = line;
    oi.op = OP_OR;
    oi.dst = or_reg;
    oi.ty = wide_ty;
    oi.a = make_reg_opnd(cur_reg);
    oi.b = make_reg_opnd(sh_reg);
    push_lowered(out, out_count, &sh);
    push_lowered(out, out_count, &oi);
    cur_reg = or_reg;
    len += step;
    step_idx++;
  }
  ins_t bc = {0};
  bc.line = line;
  bc.op = OP_BITCAST;
  bc.dst = dst;
  bc.src_ty = wide_ty;
  bc.ty = res_ty;
  bc.a = make_reg_opnd(cur_reg);
  push_lowered(out, out_count, &bc);
}

static void lower_ovf(fn_t *fn) {
  bool any = false;
  for (int i = 0; i < fn->ins_count; i++) {
    if (fn->ins[i].op == OP_OVF || fn->ins[i].op == OP_EXTRACT) {
      any = true;
      break;
    }
  }
  if (!any) {
    return;
  }
  typedef struct {
    const char *orig;
    const char *val_reg;
    const char *flag_reg;
    ty_t elem_ty;
  } ovf_map_t;
  ovf_map_t *maps = arena_alloc(sizeof(ovf_map_t) * (size_t)fn->ins_count);
  int map_count = 0;
  for (int i = 0; i < fn->ins_count; i++) {
    if (fn->ins[i].op == OP_OVF) {
      /* '!' is not a valid LLVM unquoted identifier char, so %!... can never collide with input IR. */
      maps[map_count].orig = fn->ins[i].dst;
      maps[map_count].val_reg = fmt_text("%%!ovf_v_%d", map_count);
      maps[map_count].flag_reg = fmt_text("%%!ovf_f_%d", map_count);
      maps[map_count].elem_ty = fn->ins[i].ty;
      map_count++;
    }
  }

  ins_t *out = arena_alloc(sizeof(ins_t) * MAX_INSTRUCTIONS);
  int out_count = 0;
  int ovf_seq = 0;
  ty_t i1_ty = {TY_INT, 1, 1, false};

  for (int b = 0; b < fn->block_count; b++) {
    int old_first = fn->blocks[b].first;
    int old_count = fn->blocks[b].count;
    int new_first = out_count;
    for (int k = 0; k < old_count; k++) {
      const ins_t *src = &fn->ins[old_first + k];
      if (src->op == OP_OVF) {
        int id = ovf_seq++;
        const char *vr = maps[id].val_reg;
        const char *fr = maps[id].flag_reg;
        ty_t t = src->ty;
        int line = src->line;
        ins_t v = {0};
        v.line = line;
        v.dst = vr;
        v.ty = t;
        v.a = src->a;
        v.b = src->b;
        v.arg_noundef[0] = src->arg_noundef[0];
        v.arg_noundef[1] = src->arg_noundef[1];
        if (src->ovf_kind == 0) {
          v.op = OP_ADD;
          push_lowered(out, &out_count, &v);
          ins_t f = {0};
          f.line = line; f.op = OP_ICMP; f.dst = fr; f.pred = "ult"; f.src_ty = t; f.ty = i1_ty;
          f.a = make_reg_opnd(vr); f.b = src->a;
          push_lowered(out, &out_count, &f);
        } else if (src->ovf_kind == 1) {
          v.op = OP_ADD;
          push_lowered(out, &out_count, &v);
          const char *t1 = fmt_text("%%!ovf_t1_%d", id);
          const char *t2 = fmt_text("%%!ovf_t2_%d", id);
          const char *t3 = fmt_text("%%!ovf_t3_%d", id);
          ins_t x1 = {0}; x1.line = line; x1.op = OP_XOR; x1.dst = t1; x1.ty = t; x1.a = src->a; x1.b = make_reg_opnd(vr);
          ins_t x2 = {0}; x2.line = line; x2.op = OP_XOR; x2.dst = t2; x2.ty = t; x2.a = src->b; x2.b = make_reg_opnd(vr);
          ins_t a3 = {0}; a3.line = line; a3.op = OP_AND; a3.dst = t3; a3.ty = t; a3.a = make_reg_opnd(t1); a3.b = make_reg_opnd(t2);
          ins_t f = {0}; f.line = line; f.op = OP_ICMP; f.dst = fr; f.pred = "slt"; f.src_ty = t; f.ty = i1_ty;
          f.a = make_reg_opnd(t3); f.b = make_const_opnd(t.bits, 0);
          push_lowered(out, &out_count, &x1);
          push_lowered(out, &out_count, &x2);
          push_lowered(out, &out_count, &a3);
          push_lowered(out, &out_count, &f);
        } else if (src->ovf_kind == 2) {
          v.op = OP_SUB;
          push_lowered(out, &out_count, &v);
          ins_t f = {0};
          f.line = line; f.op = OP_ICMP; f.dst = fr; f.pred = "ult"; f.src_ty = t; f.ty = i1_ty;
          f.a = src->a; f.b = src->b;
          push_lowered(out, &out_count, &f);
        } else if (src->ovf_kind == 3) {
          v.op = OP_SUB;
          push_lowered(out, &out_count, &v);
          const char *t1 = fmt_text("%%!ovf_t1_%d", id);
          const char *t2 = fmt_text("%%!ovf_t2_%d", id);
          const char *t3 = fmt_text("%%!ovf_t3_%d", id);
          ins_t x1 = {0}; x1.line = line; x1.op = OP_XOR; x1.dst = t1; x1.ty = t; x1.a = src->a; x1.b = src->b;
          ins_t x2 = {0}; x2.line = line; x2.op = OP_XOR; x2.dst = t2; x2.ty = t; x2.a = src->a; x2.b = make_reg_opnd(vr);
          ins_t a3 = {0}; a3.line = line; a3.op = OP_AND; a3.dst = t3; a3.ty = t; a3.a = make_reg_opnd(t1); a3.b = make_reg_opnd(t2);
          ins_t f = {0}; f.line = line; f.op = OP_ICMP; f.dst = fr; f.pred = "slt"; f.src_ty = t; f.ty = i1_ty;
          f.a = make_reg_opnd(t3); f.b = make_const_opnd(t.bits, 0);
          push_lowered(out, &out_count, &x1);
          push_lowered(out, &out_count, &x2);
          push_lowered(out, &out_count, &a3);
          push_lowered(out, &out_count, &f);
        } else if (src->ovf_kind == 4) {
          v.op = OP_MUL;
          push_lowered(out, &out_count, &v);
          ty_t wt = {TY_INT, 1, t.bits * 2, false};
          const char *za = fmt_text("%%!ovf_za_%d", id);
          const char *zb = fmt_text("%%!ovf_zb_%d", id);
          const char *pr = fmt_text("%%!ovf_p_%d", id);
          const char *hi = fmt_text("%%!ovf_hi_%d", id);
          ins_t c1 = {0}; c1.line = line; c1.op = OP_ZEXT; c1.dst = za; c1.src_ty = t; c1.ty = wt; c1.a = src->a;
          ins_t c2 = {0}; c2.line = line; c2.op = OP_ZEXT; c2.dst = zb; c2.src_ty = t; c2.ty = wt; c2.a = src->b;
          ins_t pm = {0}; pm.line = line; pm.op = OP_MUL; pm.dst = pr; pm.ty = wt; pm.a = make_reg_opnd(za); pm.b = make_reg_opnd(zb);
          ins_t sh = {0}; sh.line = line; sh.op = OP_LSHR; sh.dst = hi; sh.ty = wt; sh.a = make_reg_opnd(pr); sh.b = make_const_opnd(wt.bits, t.bits);
          ins_t f = {0}; f.line = line; f.op = OP_ICMP; f.dst = fr; f.pred = "ne"; f.src_ty = wt; f.ty = i1_ty;
          f.a = make_reg_opnd(hi); f.b = make_const_opnd(wt.bits, 0);
          push_lowered(out, &out_count, &c1);
          push_lowered(out, &out_count, &c2);
          push_lowered(out, &out_count, &pm);
          push_lowered(out, &out_count, &sh);
          push_lowered(out, &out_count, &f);
        } else {
          v.op = OP_MUL;
          push_lowered(out, &out_count, &v);
          ty_t wt = {TY_INT, 1, t.bits * 2, false};
          const char *sa = fmt_text("%%!ovf_sa_%d", id);
          const char *sb = fmt_text("%%!ovf_sb_%d", id);
          const char *pr = fmt_text("%%!ovf_p_%d", id);
          const char *tr = fmt_text("%%!ovf_tr_%d", id);
          const char *se = fmt_text("%%!ovf_se_%d", id);
          ins_t c1 = {0}; c1.line = line; c1.op = OP_SEXT; c1.dst = sa; c1.src_ty = t; c1.ty = wt; c1.a = src->a;
          ins_t c2 = {0}; c2.line = line; c2.op = OP_SEXT; c2.dst = sb; c2.src_ty = t; c2.ty = wt; c2.a = src->b;
          ins_t pm = {0}; pm.line = line; pm.op = OP_MUL; pm.dst = pr; pm.ty = wt; pm.a = make_reg_opnd(sa); pm.b = make_reg_opnd(sb);
          ins_t ct = {0}; ct.line = line; ct.op = OP_TRUNC; ct.dst = tr; ct.src_ty = wt; ct.ty = t; ct.a = make_reg_opnd(pr);
          ins_t cs = {0}; cs.line = line; cs.op = OP_SEXT; cs.dst = se; cs.src_ty = t; cs.ty = wt; cs.a = make_reg_opnd(tr);
          ins_t f = {0}; f.line = line; f.op = OP_ICMP; f.dst = fr; f.pred = "ne"; f.src_ty = wt; f.ty = i1_ty;
          f.a = make_reg_opnd(pr); f.b = make_reg_opnd(se);
          push_lowered(out, &out_count, &c1);
          push_lowered(out, &out_count, &c2);
          push_lowered(out, &out_count, &pm);
          push_lowered(out, &out_count, &ct);
          push_lowered(out, &out_count, &cs);
          push_lowered(out, &out_count, &f);
        }
      } else if (src->op == OP_EXTRACT) {
        int found = -1;
        for (int m = 0; m < map_count; m++) {
          if (strcmp(maps[m].orig, src->a.ref) == 0) {
            found = m;
            break;
          }
        }
        if (found < 0 || !ty_eq(maps[found].elem_ty, src->src_ty)) {
          unsupported(src->line, "extractvalue operand '%s' is not a matching with.overflow result", src->a.ref);
        }
        ins_t bc = {0};
        bc.line = src->line;
        bc.op = OP_BITCAST;
        bc.dst = src->dst;
        bc.ty = src->ty;
        bc.src_ty = src->ty;
        bc.a = make_reg_opnd(src->ovf_kind == 0 ? maps[found].val_reg : maps[found].flag_reg);
        push_lowered(out, &out_count, &bc);
      } else {
        push_lowered(out, &out_count, src);
      }
    }
    fn->blocks[b].first = new_first;
    fn->blocks[b].count = out_count - new_first;
  }
  fn->ins = out;
  fn->ins_count = out_count;
}

static void lower_ptestz(fn_t *fn) {
  bool any = false;
  for (int i = 0; i < fn->ins_count; i++) {
    if (fn->ins[i].op == OP_PTESTZ) {
      any = true;
      break;
    }
  }
  if (!any) {
    return;
  }
  ins_t *out = arena_alloc(sizeof(ins_t) * MAX_INSTRUCTIONS);
  int out_count = 0;
  int seq = 0;
  ty_t v4i64 = {TY_VEC, 4, 64, false};
  ty_t i64_ty = {TY_INT, 1, 64, false};
  ty_t i1_ty = {TY_INT, 1, 1, false};
  for (int b = 0; b < fn->block_count; b++) {
    int old_first = fn->blocks[b].first;
    int old_count = fn->blocks[b].count;
    int new_first = out_count;
    for (int k = 0; k < old_count; k++) {
      const ins_t *src = &fn->ins[old_first + k];
      if (src->op != OP_PTESTZ) {
        push_lowered(out, &out_count, src);
        continue;
      }
      int id = seq++;
      const char *and_reg = fmt_text("%%!pt_and_%d", id);
      const char *red_reg = fmt_text("%%!pt_red_%d", id);
      const char *eq_reg = fmt_text("%%!pt_eq_%d", id);
      ins_t ai = {0};
      ai.line = src->line;
      ai.op = OP_AND;
      ai.dst = and_reg;
      ai.ty = v4i64;
      ai.a = src->a;
      ai.b = src->b;
      ai.arg_noundef[0] = src->arg_noundef[0];
      ai.arg_noundef[1] = src->arg_noundef[1];
      ins_t ri = {0};
      ri.line = src->line;
      ri.op = OP_REDUCE;
      ri.dst = red_reg;
      ri.reduce_op = 2; /* or */
      ri.src_ty = v4i64;
      ri.ty = i64_ty;
      ri.a = make_reg_opnd(and_reg);
      ins_t ci = {0};
      ci.line = src->line;
      ci.op = OP_ICMP;
      ci.dst = eq_reg;
      ci.pred = "eq";
      ci.src_ty = i64_ty;
      ci.ty = i1_ty;
      ci.a = make_reg_opnd(red_reg);
      ci.b = make_const_opnd(64, 0);
      ins_t zi = {0};
      zi.line = src->line;
      zi.op = OP_ZEXT;
      zi.dst = src->dst;
      zi.src_ty = i1_ty;
      zi.ty = src->ty;
      zi.a = make_reg_opnd(eq_reg);
      zi.result_range = src->result_range;
      zi.result_noundef = src->result_noundef;
      push_lowered(out, &out_count, &ai);
      push_lowered(out, &out_count, &ri);
      push_lowered(out, &out_count, &ci);
      push_lowered(out, &out_count, &zi);
    }
    fn->blocks[b].first = new_first;
    fn->blocks[b].count = out_count - new_first;
  }
  fn->ins = out;
  fn->ins_count = out_count;
}

static opnd_t make_vec_splat_opnd(ty_t ty, u128 val) {
  u128 vals[MAX_LANES];
  for (uint32_t i = 0; i < ty.lanes; i++) {
    vals[i] = val;
  }
  return make_vec_const_opnd(ty.lanes, ty.bits, vals);
}

typedef struct {
  ins_t *out;
  int *out_count;
  const ins_t *src;
  int id;
  int tmp_seq;
  bool used[3];
  bool noundef_left[3];
} pt_ctx_t;

static opnd_t pt_emit_bin(pt_ctx_t *ctx, op_t op, opnd_t x, int x_arg, opnd_t y, int y_arg) {
  const char *reg = fmt_text("%%!ptl_%d_%d", ctx->id, ctx->tmp_seq++);
  ins_t ni = {0};
  ni.line = ctx->src->line;
  ni.op = op;
  ni.dst = reg;
  ni.ty = ctx->src->ty;
  ni.a = x;
  ni.b = y;
  if (x_arg >= 0) {
    ctx->used[x_arg] = true;
    if (ctx->noundef_left[x_arg]) {
      ni.arg_noundef[0] = true;
      ctx->noundef_left[x_arg] = false;
    }
  }
  if (y_arg >= 0) {
    ctx->used[y_arg] = true;
    if (ctx->noundef_left[y_arg]) {
      ni.arg_noundef[1] = true;
      ctx->noundef_left[y_arg] = false;
    }
  }
  push_lowered(ctx->out, ctx->out_count, &ni);
  return make_reg_opnd(reg);
}

static opnd_t pt_emit_not(pt_ctx_t *ctx, opnd_t x, int x_arg) {
  opnd_t all1 = make_vec_splat_opnd(ctx->src->ty, mask_bits(ctx->src->ty.bits));
  return pt_emit_bin(ctx, OP_XOR, x, x_arg, all1, -1);
}

/* Lower 2-variable truth table t4 (bit (2*b + c)) over (b=arg1, c=arg2). */
static opnd_t pt_emit_bc(pt_ctx_t *ctx, uint8_t t4, int *out_arg) {
  opnd_t b = ctx->src->b;
  opnd_t c = ctx->src->c;
  *out_arg = -1;
  switch (t4 & 0xFu) {
  case 0x0u: return make_vec_splat_opnd(ctx->src->ty, 0);
  case 0x1u: { opnd_t o = pt_emit_bin(ctx, OP_OR, b, 1, c, 2); return pt_emit_not(ctx, o, -1); }
  case 0x2u: { opnd_t nb = pt_emit_not(ctx, b, 1); return pt_emit_bin(ctx, OP_AND, nb, -1, c, 2); }
  case 0x3u: return pt_emit_not(ctx, b, 1);
  case 0x4u: { opnd_t nc = pt_emit_not(ctx, c, 2); return pt_emit_bin(ctx, OP_AND, b, 1, nc, -1); }
  case 0x5u: return pt_emit_not(ctx, c, 2);
  case 0x6u: return pt_emit_bin(ctx, OP_XOR, b, 1, c, 2);
  case 0x7u: { opnd_t a = pt_emit_bin(ctx, OP_AND, b, 1, c, 2); return pt_emit_not(ctx, a, -1); }
  case 0x8u: return pt_emit_bin(ctx, OP_AND, b, 1, c, 2);
  case 0x9u: { opnd_t x = pt_emit_bin(ctx, OP_XOR, b, 1, c, 2); return pt_emit_not(ctx, x, -1); }
  case 0xAu: *out_arg = 2; return c;
  case 0xBu: { opnd_t nb = pt_emit_not(ctx, b, 1); return pt_emit_bin(ctx, OP_OR, nb, -1, c, 2); }
  case 0xCu: *out_arg = 1; return b;
  case 0xDu: { opnd_t nc = pt_emit_not(ctx, c, 2); return pt_emit_bin(ctx, OP_OR, b, 1, nc, -1); }
  case 0xEu: return pt_emit_bin(ctx, OP_OR, b, 1, c, 2);
  case 0xFu: return make_vec_splat_opnd(ctx->src->ty, mask_bits(ctx->src->ty.bits));
  }
  return make_vec_splat_opnd(ctx->src->ty, 0);
}

static void lower_pternlog(fn_t *fn) {
  bool any = false;
  for (int i = 0; i < fn->ins_count; i++) {
    if (fn->ins[i].op == OP_PTERNLOG) {
      any = true;
      break;
    }
  }
  if (!any) {
    return;
  }
  ins_t *out = arena_alloc(sizeof(ins_t) * MAX_INSTRUCTIONS);
  int out_count = 0;
  int seq = 0;
  for (int b = 0; b < fn->block_count; b++) {
    int old_first = fn->blocks[b].first;
    int old_count = fn->blocks[b].count;
    int new_first = out_count;
    for (int k = 0; k < old_count; k++) {
      const ins_t *src = &fn->ins[old_first + k];
      if (src->op != OP_PTERNLOG) {
        push_lowered(out, &out_count, src);
        continue;
      }
      pt_ctx_t ctx = {0};
      ctx.out = out;
      ctx.out_count = &out_count;
      ctx.src = src;
      ctx.id = seq++;
      for (int i = 0; i < 3; i++) {
        ctx.noundef_left[i] = src->arg_noundef[i];
      }
      uint8_t hi = (uint8_t)((src->pternlog_imm >> 4) & 0xFu);
      uint8_t lo = (uint8_t)(src->pternlog_imm & 0xFu);
      int res_arg = -1;
      opnd_t res;
      if (hi == lo) {
        res = pt_emit_bc(&ctx, lo, &res_arg);
      } else if (hi == (uint8_t)((~lo) & 0xFu)) {
        if (lo == 0x0u) {
          res = src->a;
          res_arg = 0;
        } else if (lo == 0xFu) {
          res = pt_emit_not(&ctx, src->a, 0);
        } else {
          int lo_arg = -1;
          opnd_t g_lo = pt_emit_bc(&ctx, lo, &lo_arg);
          res = pt_emit_bin(&ctx, OP_XOR, src->a, 0, g_lo, lo_arg);
        }
      } else if (lo == 0x0u) {
        int hi_arg = -1;
        opnd_t g_hi = pt_emit_bc(&ctx, hi, &hi_arg);
        res = pt_emit_bin(&ctx, OP_AND, src->a, 0, g_hi, hi_arg);
      } else if (hi == 0x0u) {
        int lo_arg = -1;
        opnd_t g_lo = pt_emit_bc(&ctx, lo, &lo_arg);
        opnd_t na = pt_emit_not(&ctx, src->a, 0);
        res = pt_emit_bin(&ctx, OP_AND, na, -1, g_lo, lo_arg);
      } else if (lo == 0xFu) {
        int hi_arg = -1;
        opnd_t g_hi = pt_emit_bc(&ctx, hi, &hi_arg);
        opnd_t na = pt_emit_not(&ctx, src->a, 0);
        res = pt_emit_bin(&ctx, OP_OR, na, -1, g_hi, hi_arg);
      } else if (hi == 0xFu) {
        int lo_arg = -1;
        opnd_t g_lo = pt_emit_bc(&ctx, lo, &lo_arg);
        res = pt_emit_bin(&ctx, OP_OR, src->a, 0, g_lo, lo_arg);
      } else {
        int hi_arg = -1, lo_arg = -1;
        opnd_t g_hi = pt_emit_bc(&ctx, hi, &hi_arg);
        opnd_t g_lo = pt_emit_bc(&ctx, lo, &lo_arg);
        opnd_t t1 = pt_emit_bin(&ctx, OP_AND, src->a, 0, g_hi, hi_arg);
        opnd_t na = pt_emit_not(&ctx, src->a, 0);
        opnd_t t2 = pt_emit_bin(&ctx, OP_AND, na, -1, g_lo, lo_arg);
        res = pt_emit_bin(&ctx, OP_OR, t1, -1, t2, -1);
      }
      /* Propagate poison and arg_noundef from any operand not referenced by the simplified formula. */
      opnd_t orig[3] = {src->a, src->b, src->c};
      for (int i = 0; i < 3; i++) {
        if (!ctx.used[i] || ctx.noundef_left[i]) {
          opnd_t z = pt_emit_bin(&ctx, OP_XOR, orig[i], i, orig[i], i);
          res = pt_emit_bin(&ctx, OP_OR, res, res_arg, z, -1);
          res_arg = -1;
        }
      }
      if (ctx.tmp_seq == 0) {
        opnd_t zero = make_vec_splat_opnd(src->ty, 0);
        res = pt_emit_bin(&ctx, OP_OR, res, res_arg, zero, -1);
        res_arg = -1;
      }
      /* Rename the last emitted instruction to src->dst and attach result attributes. */
      ins_t *last = &out[out_count - 1];
      last->dst = src->dst;
      last->result_range = src->result_range;
      last->result_noundef = src->result_noundef;
    }
    fn->blocks[b].first = new_first;
    fn->blocks[b].count = out_count - new_first;
  }
  fn->ins = out;
  fn->ins_count = out_count;
}

typedef struct {
  const ins_t *ins;
  int block;
  int pos;
  int total_uses;
  int splat_uses;
  int unused_shuf_uses;
} vec_ins_info_t;

static int find_vec_ins(const vec_ins_info_t *defs, int count, const char *ref) {
  if (ref == NULL) {
    return -1;
  }
  for (int i = 0; i < count; i++) {
    if (strcmp(defs[i].ins->dst, ref) == 0) {
      return i;
    }
  }
  return -1;
}

static bool vec_def_dominates(const vec_ins_info_t *def, int use_block, int use_pos) {
  return (def->block == use_block && def->pos < use_pos) || (def->block == 0 && use_block != 0);
}

static void count_reg_use_in_vec(vec_ins_info_t *defs, int def_count, const char *ref) {
  int idx = find_vec_ins(defs, def_count, ref);
  if (idx >= 0) {
    defs[idx].total_uses++;
  }
}

static void lower_addp(fn_t *fn) {
  bool any = false;
  for (int i = 0; i < fn->ins_count; i++) {
    if (fn->ins[i].op == OP_ADDP) {
      any = true;
      break;
    }
  }
  if (!any) {
    return;
  }
  ins_t *out = arena_alloc(sizeof(ins_t) * MAX_INSTRUCTIONS);
  int out_count = 0;
  int seq = 0;
  for (int b = 0; b < fn->block_count; b++) {
    int old_first = fn->blocks[b].first;
    int old_count = fn->blocks[b].count;
    int new_first = out_count;
    for (int k = 0; k < old_count; k++) {
      const ins_t *src = &fn->ins[old_first + k];
      if (src->op != OP_ADDP) {
        push_lowered(out, &out_count, src);
        continue;
      }
      int id = seq++;
      uint32_t lanes = src->ty.lanes;
      opnd_t a = src->a;
      opnd_t b_op = src->b;
      if (src->arg_noundef[0]) {
        const char *nd_reg = fmt_text("%%!addp_nda_%d", id);
        ins_t ni = {0};
        ni.line = src->line;
        ni.op = OP_XOR;
        ni.dst = nd_reg;
        ni.ty = src->ty;
        ni.a = a;
        ni.b = make_vec_splat_opnd(src->ty, 0);
        ni.arg_noundef[0] = true;
        push_lowered(out, &out_count, &ni);
        a = make_reg_opnd(nd_reg);
      }
      if (src->arg_noundef[1]) {
        const char *nd_reg = fmt_text("%%!addp_ndb_%d", id);
        ins_t ni = {0};
        ni.line = src->line;
        ni.op = OP_XOR;
        ni.dst = nd_reg;
        ni.ty = src->ty;
        ni.a = b_op;
        ni.b = make_vec_splat_opnd(src->ty, 0);
        ni.arg_noundef[0] = true;
        push_lowered(out, &out_count, &ni);
        b_op = make_reg_opnd(nd_reg);
      }
      const char *even_reg = fmt_text("%%!addp_ev_%d", id);
      const char *odd_reg = fmt_text("%%!addp_od_%d", id);
      uint32_t *even_mask = arena_alloc(sizeof(uint32_t) * lanes);
      uint32_t *odd_mask = arena_alloc(sizeof(uint32_t) * lanes);
      for (uint32_t j = 0; j < lanes; j++) {
        even_mask[j] = 2u * j;
        odd_mask[j] = 2u * j + 1u;
      }
      ins_t ev = {0};
      ev.line = src->line;
      ev.op = OP_SHUFFLEVECTOR;
      ev.dst = even_reg;
      ev.src_ty = src->ty;
      ev.ty = src->ty;
      ev.a = a;
      ev.b = b_op;
      ev.shuf_mask = even_mask;
      ins_t od = {0};
      od.line = src->line;
      od.op = OP_SHUFFLEVECTOR;
      od.dst = odd_reg;
      od.src_ty = src->ty;
      od.ty = src->ty;
      od.a = a;
      od.b = b_op;
      od.shuf_mask = odd_mask;
      ins_t ad = {0};
      ad.line = src->line;
      ad.op = OP_ADD;
      ad.dst = src->dst;
      ad.ty = src->ty;
      ad.a = make_reg_opnd(even_reg);
      ad.b = make_reg_opnd(odd_reg);
      ad.result_noundef = src->result_noundef;
      push_lowered(out, &out_count, &ev);
      push_lowered(out, &out_count, &od);
      push_lowered(out, &out_count, &ad);
    }
    fn->blocks[b].first = new_first;
    fn->blocks[b].count = out_count - new_first;
  }
  fn->ins = out;
  fn->ins_count = out_count;
}

static void lower_dot(fn_t *fn) {
  bool any = false;
  for (int i = 0; i < fn->ins_count; i++) {
    if (fn->ins[i].op == OP_DOT) {
      any = true;
      break;
    }
  }
  if (!any) {
    return;
  }
  ins_t *out = arena_alloc(sizeof(ins_t) * MAX_INSTRUCTIONS);
  int out_count = 0;
  int seq = 0;
  for (int b = 0; b < fn->block_count; b++) {
    int old_first = fn->blocks[b].first;
    int old_count = fn->blocks[b].count;
    int new_first = out_count;
    for (int k = 0; k < old_count; k++) {
      const ins_t *src = &fn->ins[old_first + k];
      if (src->op != OP_DOT) {
        push_lowered(out, &out_count, src);
        continue;
      }
      int id = seq++;
      ty_t acc_ty = src->ty;      /* <L x i32> */
      ty_t in_ty = src->src_ty;   /* <4L x i8> */
      uint32_t lanes = acc_ty.lanes;
      ty_t v8_ty = {TY_VEC, lanes, 8, false};
      ty_t v16_ty = {TY_VEC, lanes, 16, false};
      op_t ext_op = src->dot_signed ? OP_SEXT : OP_ZEXT;

      opnd_t acc = src->a;
      opnd_t a_in = src->b;
      opnd_t b_in = src->c;
      if (src->arg_noundef[0]) {
        const char *nd_reg = fmt_text("%%!dot_nd0_%d", id);
        ins_t ni = {0};
        ni.line = src->line;
        ni.op = OP_XOR;
        ni.dst = nd_reg;
        ni.ty = acc_ty;
        ni.a = acc;
        ni.b = make_vec_splat_opnd(acc_ty, 0);
        ni.arg_noundef[0] = true;
        push_lowered(out, &out_count, &ni);
        acc = make_reg_opnd(nd_reg);
      }
      if (src->arg_noundef[1]) {
        const char *nd_reg = fmt_text("%%!dot_nd1_%d", id);
        ins_t ni = {0};
        ni.line = src->line;
        ni.op = OP_XOR;
        ni.dst = nd_reg;
        ni.ty = in_ty;
        ni.a = a_in;
        ni.b = make_vec_splat_opnd(in_ty, 0);
        ni.arg_noundef[0] = true;
        push_lowered(out, &out_count, &ni);
        a_in = make_reg_opnd(nd_reg);
      }
      if (src->arg_noundef[2]) {
        const char *nd_reg = fmt_text("%%!dot_nd2_%d", id);
        ins_t ni = {0};
        ni.line = src->line;
        ni.op = OP_XOR;
        ni.dst = nd_reg;
        ni.ty = in_ty;
        ni.a = b_in;
        ni.b = make_vec_splat_opnd(in_ty, 0);
        ni.arg_noundef[0] = true;
        push_lowered(out, &out_count, &ni);
        b_in = make_reg_opnd(nd_reg);
      }

      /* Little-endian bitcast <4L x i8> -> <L x i32> groups bytes 4k..4k+3 into lane k
         and keeps poison lane-independent across output lanes. */
      const char *aw_reg = fmt_text("%%!dot_aw_%d", id);
      const char *bw_reg = fmt_text("%%!dot_bw_%d", id);
      ins_t bca = {0};
      bca.line = src->line;
      bca.op = OP_BITCAST;
      bca.dst = aw_reg;
      bca.src_ty = in_ty;
      bca.ty = acc_ty;
      bca.a = a_in;
      push_lowered(out, &out_count, &bca);
      ins_t bcb = {0};
      bcb.line = src->line;
      bcb.op = OP_BITCAST;
      bcb.dst = bw_reg;
      bcb.src_ty = in_ty;
      bcb.ty = acc_ty;
      bcb.a = b_in;
      push_lowered(out, &out_count, &bcb);

      opnd_t cur_acc = acc;
      for (uint32_t j = 0; j < 4; j++) {
        const char *as_src = aw_reg;
        const char *bs_src = bw_reg;
        if (j > 0) {
          const char *ash_reg = fmt_text("%%!dot_ash_%d_%u", id, j);
          const char *bsh_reg = fmt_text("%%!dot_bsh_%d_%u", id, j);
          opnd_t sh_amt = make_vec_splat_opnd(acc_ty, (u128)(8u * j));
          ins_t ash = {0};
          ash.line = src->line;
          ash.op = OP_LSHR;
          ash.dst = ash_reg;
          ash.ty = acc_ty;
          ash.a = make_reg_opnd(aw_reg);
          ash.b = sh_amt;
          push_lowered(out, &out_count, &ash);
          ins_t bsh = {0};
          bsh.line = src->line;
          bsh.op = OP_LSHR;
          bsh.dst = bsh_reg;
          bsh.ty = acc_ty;
          bsh.a = make_reg_opnd(bw_reg);
          bsh.b = sh_amt;
          push_lowered(out, &out_count, &bsh);
          as_src = ash_reg;
          bs_src = bsh_reg;
        }
        const char *a8_reg = fmt_text("%%!dot_a8_%d_%u", id, j);
        const char *b8_reg = fmt_text("%%!dot_b8_%d_%u", id, j);
        ins_t ta = {0};
        ta.line = src->line;
        ta.op = OP_TRUNC;
        ta.dst = a8_reg;
        ta.src_ty = acc_ty;
        ta.ty = v8_ty;
        ta.a = make_reg_opnd(as_src);
        push_lowered(out, &out_count, &ta);
        ins_t tb = {0};
        tb.line = src->line;
        tb.op = OP_TRUNC;
        tb.dst = b8_reg;
        tb.src_ty = acc_ty;
        tb.ty = v8_ty;
        tb.a = make_reg_opnd(bs_src);
        push_lowered(out, &out_count, &tb);

        /* Multiply in i16: signed [-16256, 16384] and unsigned [0, 65025] never overflow i16,
           matching lower_narrow_mul() so scalar widening multiplies and NEON dot products share
           identical 16-bit multiplier circuits in SAT/SMT. */
        const char *a16_reg = fmt_text("%%!dot_a16_%d_%u", id, j);
        const char *b16_reg = fmt_text("%%!dot_b16_%d_%u", id, j);
        ins_t ea = {0};
        ea.line = src->line;
        ea.op = ext_op;
        ea.dst = a16_reg;
        ea.src_ty = v8_ty;
        ea.ty = v16_ty;
        ea.a = make_reg_opnd(a8_reg);
        push_lowered(out, &out_count, &ea);
        ins_t eb = {0};
        eb.line = src->line;
        eb.op = ext_op;
        eb.dst = b16_reg;
        eb.src_ty = v8_ty;
        eb.ty = v16_ty;
        eb.a = make_reg_opnd(b8_reg);
        push_lowered(out, &out_count, &eb);

        const char *p16_reg = fmt_text("%%!dot_p16_%d_%u", id, j);
        ins_t pm = {0};
        pm.line = src->line;
        pm.op = OP_MUL;
        pm.dst = p16_reg;
        pm.ty = v16_ty;
        pm.a = make_reg_opnd(a16_reg);
        pm.b = make_reg_opnd(b16_reg);
        push_lowered(out, &out_count, &pm);

        const char *p32_reg = fmt_text("%%!dot_p32_%d_%u", id, j);
        ins_t ep = {0};
        ep.line = src->line;
        ep.op = ext_op;
        ep.dst = p32_reg;
        ep.src_ty = v16_ty;
        ep.ty = acc_ty;
        ep.a = make_reg_opnd(p16_reg);
        push_lowered(out, &out_count, &ep);

        const char *sum_reg = (j == 3) ? src->dst : fmt_text("%%!dot_sum_%d_%u", id, j);
        ins_t ad = {0};
        ad.line = src->line;
        ad.op = OP_ADD;
        ad.dst = sum_reg;
        ad.ty = acc_ty;
        ad.a = cur_acc;
        ad.b = make_reg_opnd(p32_reg);
        if (j == 3) {
          ad.result_noundef = src->result_noundef;
        }
        push_lowered(out, &out_count, &ad);
        cur_acc = make_reg_opnd(sum_reg);
      }
    }
    fn->blocks[b].first = new_first;
    fn->blocks[b].count = out_count - new_first;
  }
  fn->ins = out;
  fn->ins_count = out_count;
}

static const ins_t *find_def_ins(const fn_t *fn, const char *ref, int *out_block, int *out_pos) {
  if (ref == NULL) {
    return NULL;
  }
  for (int b = 0; b < fn->block_count; b++) {
    int first = fn->blocks[b].first;
    int count = fn->blocks[b].count;
    for (int k = 0; k < count; k++) {
      const ins_t *ins = &fn->ins[first + k];
      if (ins->dst != NULL && strcmp(ins->dst, ref) == 0) {
        *out_block = b;
        *out_pos = k;
        return ins;
      }
    }
  }
  return NULL;
}

static bool def_dominates_use(int def_block, int def_pos, int use_block, int use_pos) {
  return (def_block == use_block && def_pos < use_pos) || (def_block == 0 && use_block != 0);
}

/* Compute a heuristic canonical key (pointer-param index << 32 | byte offset, or -1 if unknown)
   for each SSA instruction, used only to canonically order the commutative operands of OP_MUL
   so equivalent scalar and SIMD dot-product multipliers emit identical bit-blasted circuits. */
static int64_t *compute_input_offsets(const fn_t *fn) {
  int64_t *off = arena_alloc(sizeof(int64_t) * (size_t)(fn->ins_count + 1));
  for (int i = 0; i < fn->ins_count; i++) {
    off[i] = -1;
  }
  for (int i = 0; i < fn->ins_count; i++) {
    const ins_t *ins = &fn->ins[i];
    if (ins->dst == NULL) {
      continue;
    }
    int64_t base = -1;
    if (ins->a.ref != NULL) {
      for (int p = 0; p < fn->arg_count; p++) {
        if (fn->args[p].ty.kind == TY_PTR && strcmp(ins->a.ref, fn->args[p].name) == 0) {
          base = ((int64_t)p) << 32;
          break;
        }
      }
      if (base < 0) {
        for (int j = i - 1; j >= 0; j--) {
          if (fn->ins[j].dst != NULL && strcmp(fn->ins[j].dst, ins->a.ref) == 0) {
            base = off[j];
            break;
          }
        }
      }
    }
    if (ins->op == OP_GEP && !ins->gep_var && ins->slot1 == 0 && base >= 0) {
      off[i] = base + (int64_t)ins->gep_offset;
    } else if (ins->op == OP_LOAD && ins->slot1 == 0 && base >= 0) {
      off[i] = base;
    } else if ((ins->op == OP_BITCAST || ins->op == OP_SEXT || ins->op == OP_ZEXT ||
                ins->op == OP_TRUNC || ins->op == OP_LSHR || ins->op == OP_XOR) &&
               base >= 0) {
      off[i] = base;
    }
  }
  return off;
}

static int64_t lookup_input_offset(const fn_t *fn, const int64_t *off, const char *ref) {
  if (ref == NULL) {
    return -1;
  }
  for (int i = 0; i < fn->ins_count; i++) {
    if (fn->ins[i].dst != NULL && strcmp(fn->ins[i].dst, ref) == 0) {
      return off[i];
    }
  }
  return -1;
}

/* Narrow widening 8-bit multiplies (`mul [nsw] iN (sext i8..iN), (sext i8..iN)` when !nuw, and
   `mul [nsw][nuw] iN (zext i8..iN), (zext i8..iN)` for N > 16) to i16 multiply + sext/zext to iN,
   and canonically order commutative OP_MUL operands by input-buffer offset.
   Because [-128,127]^2 = [-16256,16384] fits in signed i16 and [0,255]^2 = [0,65025] fits in
   unsigned i16 (and both fit without overflow in signed/unsigned iN for N > 16, except sext+nuw),
   and integer multiplication (including nsw/nuw and poison) is strictly commutative, this is
   bit-exact while cutting SAT multiplier size by ~4x and aligning scalar and NEON multipliers. */
static void lower_narrow_mul(fn_t *fn) {
  bool any = false;
  for (int i = 0; i < fn->ins_count; i++) {
    const ins_t *ins = &fn->ins[i];
    if (ins->op == OP_MUL && ins->a.ref != NULL && ins->b.ref != NULL) {
      any = true;
      break;
    }
  }
  if (!any) {
    return;
  }
  int64_t *in_off = compute_input_offsets(fn);
  ins_t *out = arena_alloc(sizeof(ins_t) * MAX_INSTRUCTIONS);
  int out_count = 0;
  int seq = 0;
  for (int b = 0; b < fn->block_count; b++) {
    int old_first = fn->blocks[b].first;
    int old_count = fn->blocks[b].count;
    int new_first = out_count;
    for (int k = 0; k < old_count; k++) {
      const ins_t *src = &fn->ins[old_first + k];
      if (src->op == OP_MUL && src->a.ref != NULL && src->b.ref != NULL &&
          !src->arg_noundef[0] && !src->arg_noundef[1]) {
        int64_t oa = lookup_input_offset(fn, in_off, src->a.ref);
        int64_t ob = lookup_input_offset(fn, in_off, src->b.ref);
        bool swap = oa >= 0 && ob >= 0 && oa > ob;
        int remaining = fn->ins_count - (old_first + k);
        if (src->ty.bits > 16 && out_count + 3 + remaining <= MAX_INSTRUCTIONS) {
          int da_b = -1, da_k = -1, db_b = -1, db_k = -1;
          const ins_t *da = find_def_ins(fn, src->a.ref, &da_b, &da_k);
          const ins_t *db = find_def_ins(fn, src->b.ref, &db_b, &db_k);
          bool dom_ok = da != NULL && db != NULL &&
                        def_dominates_use(da_b, da_k, b, k) &&
                        def_dominates_use(db_b, db_k, b, k);
          bool ty_ok = dom_ok && ty_eq(da->ty, src->ty) && ty_eq(db->ty, src->ty);
          bool is_sext = ty_ok && da->op == OP_SEXT && db->op == OP_SEXT && !src->nuw;
          bool is_zext = ty_ok && da->op == OP_ZEXT && db->op == OP_ZEXT;
          if ((is_sext || is_zext) &&
              da->src_ty.kind == src->ty.kind && db->src_ty.kind == src->ty.kind &&
              da->src_ty.lanes == src->ty.lanes && db->src_ty.lanes == src->ty.lanes &&
              da->src_ty.bits <= 8 && db->src_ty.bits <= 8 &&
              !da->result_range.present && !db->result_range.present &&
              !da->result_noundef && !db->result_noundef) {
            if (swap) {
              const ins_t *tmp = da;
              da = db;
              db = tmp;
            }
            int id = seq++;
            op_t ext_op = is_sext ? OP_SEXT : OP_ZEXT;
            ty_t ty16 = {src->ty.kind, src->ty.lanes, 16, false};
            const char *a16 = fmt_text("%%!nm_a_%d", id);
            const char *b16 = fmt_text("%%!nm_b_%d", id);
            const char *p16 = fmt_text("%%!nm_p_%d", id);
            ins_t ea = {0};
            ea.line = src->line;
            ea.op = ext_op;
            ea.nneg = is_zext && da->nneg;
            ea.dst = a16;
            ea.src_ty = da->src_ty;
            ea.ty = ty16;
            ea.a = da->a;
            push_lowered(out, &out_count, &ea);
            ins_t eb = {0};
            eb.line = src->line;
            eb.op = ext_op;
            eb.nneg = is_zext && db->nneg;
            eb.dst = b16;
            eb.src_ty = db->src_ty;
            eb.ty = ty16;
            eb.a = db->a;
            push_lowered(out, &out_count, &eb);
            ins_t pm = {0};
            pm.line = src->line;
            pm.op = OP_MUL;
            pm.dst = p16;
            pm.ty = ty16;
            pm.a = make_reg_opnd(a16);
            pm.b = make_reg_opnd(b16);
            push_lowered(out, &out_count, &pm);
            ins_t ex = {0};
            ex.line = src->line;
            ex.op = ext_op;
            ex.dst = src->dst;
            ex.src_ty = ty16;
            ex.ty = src->ty;
            ex.a = make_reg_opnd(p16);
            ex.result_range = src->result_range;
            ex.result_noundef = src->result_noundef;
            push_lowered(out, &out_count, &ex);
            continue;
          }
        }
        if (swap) {
          ins_t sw = *src;
          sw.a = src->b;
          sw.b = src->a;
          push_lowered(out, &out_count, &sw);
          continue;
        }
      }
      push_lowered(out, &out_count, src);
    }
    fn->blocks[b].first = new_first;
    fn->blocks[b].count = out_count - new_first;
  }
  fn->ins = out;
  fn->ins_count = out_count;
}

static void lower_vec_ops(fn_t *fn) {
  bool any = false;
  for (int i = 0; i < fn->ins_count; i++) {
    if (fn->ins[i].op == OP_INSERTELEMENT || fn->ins[i].op == OP_EXTRACTELEMENT ||
        fn->ins[i].op == OP_SHUFFLEVECTOR) {
      any = true;
      break;
    }
  }
  if (!any) {
    return;
  }
  vec_ins_info_t *defs = arena_alloc(sizeof(vec_ins_info_t) * (size_t)fn->ins_count);
  int def_count = 0;
  for (int b = 0; b < fn->block_count; b++) {
    for (int k = 0; k < fn->blocks[b].count; k++) {
      const ins_t *ins = &fn->ins[fn->blocks[b].first + k];
      if (ins->op == OP_INSERTELEMENT) {
        defs[def_count].ins = ins;
        defs[def_count].block = b;
        defs[def_count].pos = k;
        def_count++;
      }
    }
  }
  /* Count all uses of each insertelement result across the function. */
  for (int b = 0; b < fn->block_count; b++) {
    for (int k = 0; k < fn->blocks[b].count; k++) {
      const ins_t *ins = &fn->ins[fn->blocks[b].first + k];
      if (ins->op == OP_SHUFFLEVECTOR) {
        uint32_t N = ins->src_ty.lanes;
        if (ins->shuf_mask == NULL) {
          bool pick_b = ins->vec_lane >= N;
          uint32_t lane = pick_b ? ins->vec_lane - N : ins->vec_lane;
          const char *chosen_ref = pick_b ? (ins->b_poison ? NULL : ins->b.ref) : (ins->a_poison ? NULL : ins->a.ref);
          const char *other_ref = pick_b ? (ins->a_poison ? NULL : ins->a.ref) : (ins->b_poison ? NULL : ins->b.ref);
          int ci = find_vec_ins(defs, def_count, chosen_ref);
          if (ci >= 0) {
            defs[ci].total_uses++;
            if (vec_def_dominates(&defs[ci], b, k) && ty_eq(defs[ci].ins->ty, ins->src_ty) &&
                defs[ci].ins->vec_lane == lane) {
              defs[ci].splat_uses++;
            }
          }
          int oi = find_vec_ins(defs, def_count, other_ref);
          if (oi >= 0) {
            defs[oi].total_uses++;
            defs[oi].unused_shuf_uses++;
          }
        } else {
          bool uses_a = false, uses_b = false;
          for (uint32_t j = 0; j < ins->ty.lanes; j++) {
            if (ins->shuf_mask[j] < N) {
              uses_a = true;
            } else {
              uses_b = true;
            }
          }
          const char *a_ref = ins->a_poison ? NULL : ins->a.ref;
          const char *b_ref = ins->b_poison ? NULL : ins->b.ref;
          int ai = find_vec_ins(defs, def_count, a_ref);
          if (ai >= 0) {
            defs[ai].total_uses++;
            if (!uses_a) {
              defs[ai].unused_shuf_uses++;
            }
          }
          int bi = find_vec_ins(defs, def_count, b_ref);
          if (bi >= 0) {
            defs[bi].total_uses++;
            if (!uses_b) {
              defs[bi].unused_shuf_uses++;
            }
          }
        }
      } else if (ins->op == OP_PHI) {
        for (int j = 0; j < ins->incoming_count; j++) {
          count_reg_use_in_vec(defs, def_count, ins->incoming[j].ref);
        }
      } else if (ins->op == OP_TBL) {
        for (int j = 0; j < ins->tbl_count; j++) {
          count_reg_use_in_vec(defs, def_count, ins->tbl[j].ref);
        }
        count_reg_use_in_vec(defs, def_count, ins->a.ref);
      } else if (ins->op == OP_INSERTELEMENT) {
        if (!ins->a_poison) {
          count_reg_use_in_vec(defs, def_count, ins->a.ref);
        }
        count_reg_use_in_vec(defs, def_count, ins->b.ref);
      } else {
        count_reg_use_in_vec(defs, def_count, ins->a.ref);
        count_reg_use_in_vec(defs, def_count, ins->b.ref);
        count_reg_use_in_vec(defs, def_count, ins->c.ref);
      }
    }
  }

  ins_t *out = arena_alloc(sizeof(ins_t) * MAX_INSTRUCTIONS);
  int out_count = 0;
  int seq = 0;
  for (int b = 0; b < fn->block_count; b++) {
    int old_first = fn->blocks[b].first;
    int old_count = fn->blocks[b].count;
    int new_first = out_count;
    for (int k = 0; k < old_count; k++) {
      const ins_t *src = &fn->ins[old_first + k];
      if (src->op == OP_EXTRACTELEMENT) {
        uint32_t N = src->src_ty.lanes;
        uint32_t W = src->src_ty.bits;
        if (N * W > MAX_SCALAR_BITS) {
          unsupported(src->line, "extractelement on %s exceeds %d bits", ty_name(src->src_ty), MAX_SCALAR_BITS);
        }
        int id = seq++;
        ty_t wide_ty = {TY_INT, 1, N * W, false};
        if (N == 1) {
          ins_t bc = {0};
          bc.line = src->line;
          bc.op = OP_BITCAST;
          bc.dst = src->dst;
          bc.src_ty = src->src_ty;
          bc.ty = src->ty;
          bc.a = src->a;
          push_lowered(out, &out_count, &bc);
        } else {
          const char *w_reg = fmt_text("%%!ve_w_%d", id);
          ins_t bc = {0};
          bc.line = src->line;
          bc.op = OP_BITCAST;
          bc.dst = w_reg;
          bc.src_ty = src->src_ty;
          bc.ty = wide_ty;
          bc.a = src->a;
          push_lowered(out, &out_count, &bc);
          const char *tr_in = w_reg;
          if (src->vec_lane > 0) {
            const char *sh_reg = fmt_text("%%!ve_sh_%d", id);
            ins_t sh = {0};
            sh.line = src->line;
            sh.op = OP_LSHR;
            sh.dst = sh_reg;
            sh.ty = wide_ty;
            sh.a = make_reg_opnd(w_reg);
            sh.b = make_const_opnd(wide_ty.bits, (u128)(src->vec_lane * W));
            push_lowered(out, &out_count, &sh);
            tr_in = sh_reg;
          }
          ins_t tr = {0};
          tr.line = src->line;
          tr.op = OP_TRUNC;
          tr.dst = src->dst;
          tr.src_ty = wide_ty;
          tr.ty = src->ty;
          tr.a = make_reg_opnd(tr_in);
          push_lowered(out, &out_count, &tr);
        }
      } else if (src->op == OP_INSERTELEMENT) {
        int di = find_vec_ins(defs, def_count, src->dst);
        bool only_splat = (defs[di].total_uses == defs[di].splat_uses + defs[di].unused_shuf_uses);
        uint32_t N = src->ty.lanes;
        uint32_t W = src->ty.bits;
        if (only_splat && (defs[di].splat_uses > 0 || (src->a_poison && N >= 2 && defs[di].total_uses == 0))) {
          /* Consumed exclusively by matching splat shufflevector (or dead poison insert). */
          continue;
        }
        if (N == 1) {
          ins_t bc = {0};
          bc.line = src->line;
          bc.op = OP_BITCAST;
          bc.dst = src->dst;
          bc.src_ty = src->src_ty;
          bc.ty = src->ty;
          bc.a = src->b;
          push_lowered(out, &out_count, &bc);
          continue;
        }
        if (src->a_poison) {
          unsupported(src->line, "insertelement into poison/undef is only supported for splat shufflevector or 1-lane vectors");
        }
        uint32_t T = N * W;
        if (T > MAX_SCALAR_BITS) {
          unsupported(src->line, "insertelement on %s exceeds %d bits", ty_name(src->ty), MAX_SCALAR_BITS);
        }
        int id = seq++;
        ty_t wide_ty = {TY_INT, 1, T, false};
        const char *vi_reg = fmt_text("%%!vec_vi_%d", id);
        const char *cl_reg = fmt_text("%%!vec_cl_%d", id);
        const char *ez_reg = fmt_text("%%!vec_ez_%d", id);
        const char *mg_reg = fmt_text("%%!vec_mg_%d", id);
        ins_t b1 = {0};
        b1.line = src->line; b1.op = OP_BITCAST; b1.dst = vi_reg; b1.src_ty = src->ty; b1.ty = wide_ty; b1.a = src->a;
        u128 clear_mask = mask_bits(T) & ~(mask_bits(W) << (src->vec_lane * W));
        ins_t an = {0};
        an.line = src->line; an.op = OP_AND; an.dst = cl_reg; an.ty = wide_ty;
        an.a = make_reg_opnd(vi_reg); an.b = make_const_opnd(T, clear_mask);
        ins_t ez = {0};
        ez.line = src->line; ez.op = OP_ZEXT; ez.dst = ez_reg; ez.src_ty = src->src_ty; ez.ty = wide_ty; ez.a = src->b;
        push_lowered(out, &out_count, &b1);
        push_lowered(out, &out_count, &an);
        push_lowered(out, &out_count, &ez);
        const char *ins_reg = ez_reg;
        if (src->vec_lane > 0) {
          const char *es_reg = fmt_text("%%!vec_es_%d", id);
          ins_t sh = {0};
          sh.line = src->line; sh.op = OP_SHL; sh.dst = es_reg; sh.ty = wide_ty;
          sh.a = make_reg_opnd(ez_reg); sh.b = make_const_opnd(T, (u128)src->vec_lane * W);
          push_lowered(out, &out_count, &sh);
          ins_reg = es_reg;
        }
        ins_t oi = {0};
        oi.line = src->line; oi.op = OP_OR; oi.dst = mg_reg; oi.ty = wide_ty;
        oi.a = make_reg_opnd(cl_reg); oi.b = make_reg_opnd(ins_reg);
        ins_t b2 = {0};
        b2.line = src->line; b2.op = OP_BITCAST; b2.dst = src->dst; b2.src_ty = wide_ty; b2.ty = src->ty;
        b2.a = make_reg_opnd(mg_reg);
        push_lowered(out, &out_count, &oi);
        push_lowered(out, &out_count, &b2);
      } else if (src->op == OP_SHUFFLEVECTOR && src->shuf_mask != NULL) {
        uint32_t N = src->src_ty.lanes;
        uint32_t W = src->src_ty.bits;
        uint32_t M = src->ty.lanes;
        bool uses_a = false, uses_b = false;
        for (uint32_t j = 0; j < M; j++) {
          if (src->shuf_mask[j] < N) {
            uses_a = true;
          } else {
            uses_b = true;
          }
        }
        if ((uses_a && src->a_poison) || (uses_b && src->b_poison)) {
          unsupported(src->line, "shufflevector selects from a poison/undef operand");
        }
        if (W == 8 && N == 16 && (M == 8 || M == 16)) {
          /* Fast path: lower <16 x i8> shuffles (vzip1q/vzip2q/vuzp/vrev/...) to one NEON TBL. */
          ins_t ti = {0};
          ti.line = src->line;
          ti.op = OP_TBL;
          ti.dst = src->dst;
          ti.ty = src->ty;
          u128 idx_vals[MAX_LANES];
          if (uses_a && uses_b) {
            ti.tbl[0] = src->a;
            ti.tbl[1] = src->b;
            ti.tbl_count = 2;
            for (uint32_t j = 0; j < M; j++) {
              idx_vals[j] = src->shuf_mask[j];
            }
          } else if (uses_a) {
            ti.tbl[0] = src->a;
            ti.tbl_count = 1;
            for (uint32_t j = 0; j < M; j++) {
              idx_vals[j] = src->shuf_mask[j];
            }
          } else {
            ti.tbl[0] = src->b;
            ti.tbl_count = 1;
            for (uint32_t j = 0; j < M; j++) {
              idx_vals[j] = src->shuf_mask[j] - 16u;
            }
          }
          ti.a = make_vec_const_opnd(M, 8, idx_vals);
          push_lowered(out, &out_count, &ti);
          continue;
        }
        uint32_t ST = N * W;
        uint32_t DT = M * W;
        if (ST > MAX_SCALAR_BITS || DT > MAX_SCALAR_BITS) {
          unsupported(src->line, "shufflevector %s -> %s exceeds %d bits",
                      ty_name(src->src_ty), ty_name(src->ty), MAX_SCALAR_BITS);
        }
        int id = seq++;
        uint32_t CW = ST > DT ? ST : DT;
        ty_t st_ty = {TY_INT, 1, ST, false};
        ty_t dt_ty = {TY_INT, 1, DT, false};
        ty_t cw_ty = {TY_INT, 1, CW, false};
        const char *a_wide = NULL;
        const char *b_wide = NULL;
        if (uses_a) {
          const char *raw = fmt_text("%%!sh_a_%d", id);
          ins_t bc = {0};
          bc.line = src->line; bc.op = OP_BITCAST; bc.dst = raw;
          bc.src_ty = src->src_ty; bc.ty = st_ty; bc.a = src->a;
          push_lowered(out, &out_count, &bc);
          if (ST < CW) {
            const char *zx = fmt_text("%%!sh_az_%d", id);
            ins_t z = {0};
            z.line = src->line; z.op = OP_ZEXT; z.dst = zx;
            z.src_ty = st_ty; z.ty = cw_ty; z.a = make_reg_opnd(raw);
            push_lowered(out, &out_count, &z);
            a_wide = zx;
          } else {
            a_wide = raw;
          }
        }
        if (uses_b) {
          const char *raw = fmt_text("%%!sh_b_%d", id);
          ins_t bc = {0};
          bc.line = src->line; bc.op = OP_BITCAST; bc.dst = raw;
          bc.src_ty = src->src_ty; bc.ty = st_ty; bc.a = src->b;
          push_lowered(out, &out_count, &bc);
          if (ST < CW) {
            const char *zx = fmt_text("%%!sh_bz_%d", id);
            ins_t z = {0};
            z.line = src->line; z.op = OP_ZEXT; z.dst = zx;
            z.src_ty = st_ty; z.ty = cw_ty; z.a = make_reg_opnd(raw);
            push_lowered(out, &out_count, &z);
            b_wide = zx;
          } else {
            b_wide = raw;
          }
        }
        bool done[MAX_LANES] = {0};
        const char *acc = NULL;
        int grp = 0;
        u128 full_src_mask = mask_bits(ST);
        for (uint32_t j = 0; j < M; j++) {
          if (done[j]) {
            continue;
          }
          bool from_b = src->shuf_mask[j] >= N;
          uint32_t sl0 = from_b ? src->shuf_mask[j] - N : src->shuf_mask[j];
          int delta = (int)j - (int)sl0;
          u128 smask = 0;
          for (uint32_t j2 = j; j2 < M; j2++) {
            if (done[j2]) {
              continue;
            }
            bool fb2 = src->shuf_mask[j2] >= N;
            uint32_t sl2 = fb2 ? src->shuf_mask[j2] - N : src->shuf_mask[j2];
            if (fb2 == from_b && (int)j2 - (int)sl2 == delta) {
              done[j2] = true;
              smask |= mask_bits(W) << (sl2 * W);
            }
          }
          const char *cur = from_b ? b_wide : a_wide;
          int g = grp++;
          if (smask != full_src_mask) {
            const char *mr = fmt_text("%%!sh_m_%d_%d", id, g);
            ins_t an = {0};
            an.line = src->line; an.op = OP_AND; an.dst = mr; an.ty = cw_ty;
            an.a = make_reg_opnd(cur); an.b = make_const_opnd(CW, smask);
            push_lowered(out, &out_count, &an);
            cur = mr;
          }
          if (delta > 0) {
            const char *sr = fmt_text("%%!sh_s_%d_%d", id, g);
            ins_t sh = {0};
            sh.line = src->line; sh.op = OP_SHL; sh.dst = sr; sh.ty = cw_ty;
            sh.a = make_reg_opnd(cur); sh.b = make_const_opnd(CW, (u128)(uint32_t)delta * W);
            push_lowered(out, &out_count, &sh);
            cur = sr;
          } else if (delta < 0) {
            const char *sr = fmt_text("%%!sh_s_%d_%d", id, g);
            ins_t sh = {0};
            sh.line = src->line; sh.op = OP_LSHR; sh.dst = sr; sh.ty = cw_ty;
            sh.a = make_reg_opnd(cur); sh.b = make_const_opnd(CW, (u128)(uint32_t)(-delta) * W);
            push_lowered(out, &out_count, &sh);
            cur = sr;
          }
          if (acc == NULL) {
            acc = cur;
          } else {
            const char *or_reg = fmt_text("%%!sh_o_%d_%d", id, g);
            ins_t oi = {0};
            oi.line = src->line; oi.op = OP_OR; oi.dst = or_reg; oi.ty = cw_ty;
            oi.a = make_reg_opnd(acc); oi.b = make_reg_opnd(cur);
            push_lowered(out, &out_count, &oi);
            acc = or_reg;
          }
        }
        const char *final_scalar = acc;
        if (DT < CW) {
          const char *tr_reg = fmt_text("%%!sh_t_%d", id);
          ins_t tr = {0};
          tr.line = src->line; tr.op = OP_TRUNC; tr.dst = tr_reg;
          tr.src_ty = cw_ty; tr.ty = dt_ty; tr.a = make_reg_opnd(acc);
          push_lowered(out, &out_count, &tr);
          final_scalar = tr_reg;
        }
        ins_t b2 = {0};
        b2.line = src->line; b2.op = OP_BITCAST; b2.dst = src->dst;
        b2.src_ty = dt_ty; b2.ty = src->ty; b2.a = make_reg_opnd(final_scalar);
        push_lowered(out, &out_count, &b2);
      } else if (src->op == OP_SHUFFLEVECTOR) {
        uint32_t N = src->src_ty.lanes;
        uint32_t W = src->src_ty.bits;
        bool pick_b = src->vec_lane >= N;
        uint32_t lane = pick_b ? src->vec_lane - N : src->vec_lane;
        bool chosen_poison = pick_b ? src->b_poison : src->a_poison;
        opnd_t chosen = pick_b ? src->b : src->a;
        if (chosen_poison) {
          unsupported(src->line, "shufflevector selects from a poison/undef operand");
        }
        int id = seq++;
        int ci = find_vec_ins(defs, def_count, chosen.ref);
        if (ci >= 0 && vec_def_dominates(&defs[ci], b, k) && ty_eq(defs[ci].ins->ty, src->src_ty) &&
            defs[ci].ins->vec_lane == lane) {
          emit_splat_lowered(out, &out_count, src->line, src->dst, src->ty, defs[ci].ins->b, "vec", id);
          continue;
        }
        uint32_t ST = N * W;
        if (ST > MAX_SCALAR_BITS) {
          unsupported(src->line, "shufflevector source %s exceeds %d bits", ty_name(src->src_ty), MAX_SCALAR_BITS);
        }
        ty_t lane_ty = {TY_INT, 1, W, false};
        const char *elt_reg = fmt_text("%%!vec_ex_%d", id);
        if (N == 1) {
          ins_t bc = {0};
          bc.line = src->line; bc.op = OP_BITCAST; bc.dst = elt_reg; bc.src_ty = src->src_ty; bc.ty = lane_ty;
          bc.a = chosen;
          push_lowered(out, &out_count, &bc);
        } else {
          ty_t src_wide = {TY_INT, 1, ST, false};
          const char *sv_reg = fmt_text("%%!vec_sv_%d", id);
          ins_t b1 = {0};
          b1.line = src->line; b1.op = OP_BITCAST; b1.dst = sv_reg; b1.src_ty = src->src_ty; b1.ty = src_wide;
          b1.a = chosen;
          push_lowered(out, &out_count, &b1);
          const char *cur_sv = sv_reg;
          if (lane > 0) {
            const char *sr_reg = fmt_text("%%!vec_sr_%d", id);
            ins_t lr = {0};
            lr.line = src->line; lr.op = OP_LSHR; lr.dst = sr_reg; lr.ty = src_wide;
            lr.a = make_reg_opnd(sv_reg); lr.b = make_const_opnd(ST, (u128)lane * W);
            push_lowered(out, &out_count, &lr);
            cur_sv = sr_reg;
          }
          ins_t tr = {0};
          tr.line = src->line; tr.op = OP_TRUNC; tr.dst = elt_reg; tr.src_ty = src_wide; tr.ty = lane_ty;
          tr.a = make_reg_opnd(cur_sv);
          push_lowered(out, &out_count, &tr);
        }
        emit_splat_lowered(out, &out_count, src->line, src->dst, src->ty, make_reg_opnd(elt_reg), "vec", id);
      } else {
        push_lowered(out, &out_count, src);
      }
    }
    fn->blocks[b].first = new_first;
    fn->blocks[b].count = out_count - new_first;
  }
  fn->ins = out;
  fn->ins_count = out_count;
}

typedef struct {
  const ins_t *gep;
  const const_global_t *cg;
  int block;
  int pos;
  int total_uses;
  int load_uses;
} cg_gep_info_t;

static const const_global_t *find_const_global(const fn_t *fn, const char *name) {
  for (int i = 0; i < fn->const_global_count; i++) {
    if (strcmp(fn->const_globals[i].name, name) == 0) {
      return fn->const_globals[i].ambiguous ? NULL : &fn->const_globals[i];
    }
  }
  return NULL;
}

static int find_cg_gep(const cg_gep_info_t *geps, int count, const char *ref) {
  if (ref == NULL) {
    return -1;
  }
  for (int i = 0; i < count; i++) {
    if (strcmp(geps[i].gep->dst, ref) == 0) {
      return i;
    }
  }
  return -1;
}

static void count_cg_gep_use(cg_gep_info_t *geps, int count, const char *ref) {
  int idx = find_cg_gep(geps, count, ref);
  if (idx >= 0) {
    geps[idx].total_uses++;
  }
}

static void emit_const_global_lookup(ins_t *out, int *out_count, int line, const char *dst,
                                     const const_global_t *cg, bool is_var, ty_t idx_ty, opnd_t idx_opnd,
                                     uint64_t const_off, int id) {
  ty_t i8_ty = {TY_INT, 1, 8, false};
  ty_t i64_ty = {TY_INT, 1, 64, false};
  ty_t v8i8 = {TY_VEC, 8, 8, false};
  if (!is_var) {
    if (const_off >= cg->len) {
      /* Out-of-bounds constant load: force UB via range [0, N) + noundef. */
      const char *chk = fmt_text("%%!lut_oob_%d", id);
      ins_t ob = {0};
      ob.line = line; ob.op = OP_BITCAST; ob.dst = chk; ob.src_ty = i64_ty; ob.ty = i64_ty;
      ob.a = make_const_opnd(64, (u128)const_off);
      ob.result_range = (range_t){true, 64, 0, (u128)cg->len};
      ob.result_noundef = true;
      push_lowered(out, out_count, &ob);
      ins_t rv = {0};
      rv.line = line; rv.op = OP_BITCAST; rv.dst = dst; rv.src_ty = i8_ty; rv.ty = i8_ty;
      rv.a = make_const_opnd(8, 0);
      push_lowered(out, out_count, &rv);
      return;
    }
    ins_t rv = {0};
    rv.line = line; rv.op = OP_BITCAST; rv.dst = dst; rv.src_ty = i8_ty; rv.ty = i8_ty;
    rv.a = make_const_opnd(8, cg->bytes[const_off]);
    push_lowered(out, out_count, &rv);
    return;
  }
  if (idx_ty.bits > 64) {
    unsupported(line, "constant global array index wider than 64 bits is not supported");
  }
  /* Bounds check: LLVM sign-extends GEP index to 64 bits; must lie in [0, cg->len). */
  const char *idx64 = fmt_text("%%!lut_i64_%d", id);
  ins_t ic = {0};
  ic.line = line;
  ic.op = idx_ty.bits < 64 ? OP_SEXT : OP_BITCAST;
  ic.dst = idx64;
  ic.src_ty = idx_ty;
  ic.ty = i64_ty;
  ic.a = idx_opnd;
  ic.result_range = (range_t){true, 64, 0, (u128)cg->len};
  ic.result_noundef = true;
  push_lowered(out, out_count, &ic);

  /* Place low byte of idx64 into lane 0 of <8 x i8> for OP_TBL (tbl1..tbl4). */
  const char *i8_reg = fmt_text("%%!lut_i8_%d", id);
  const char *z64_reg = fmt_text("%%!lut_z64_%d", id);
  const char *vidx_reg = fmt_text("%%!lut_vi_%d", id);
  ins_t t1 = {0};
  t1.line = line; t1.op = OP_TRUNC; t1.dst = i8_reg; t1.src_ty = i64_ty; t1.ty = i8_ty; t1.a = make_reg_opnd(idx64);
  ins_t z1 = {0};
  z1.line = line; z1.op = OP_ZEXT; z1.dst = z64_reg; z1.src_ty = i8_ty; z1.ty = i64_ty; z1.a = make_reg_opnd(i8_reg);
  ins_t b1 = {0};
  b1.line = line; b1.op = OP_BITCAST; b1.dst = vidx_reg; b1.src_ty = i64_ty; b1.ty = v8i8; b1.a = make_reg_opnd(z64_reg);
  push_lowered(out, out_count, &t1);
  push_lowered(out, out_count, &z1);
  push_lowered(out, out_count, &b1);

  uint32_t chunks = (cg->len + 63) / 64;
  const char *acc_reg = NULL;
  for (uint32_t c = 0; c < chunks; c++) {
    uint32_t base = c * 64;
    uint32_t rem = cg->len - base;
    uint32_t chunk_bytes = rem < 64 ? rem : 64;
    int ntables = (int)((chunk_bytes + 15) / 16);
    const char *cur_vidx = vidx_reg;
    if (c > 0) {
      const char *sub_reg = fmt_text("%%!lut_sub_%d_%u", id, c);
      ins_t sb = {0};
      sb.line = line; sb.op = OP_SUB; sb.dst = sub_reg; sb.ty = v8i8;
      sb.a = make_reg_opnd(vidx_reg);
      sb.b = make_vec_splat_const_opnd(8, 8, (u128)base);
      push_lowered(out, out_count, &sb);
      cur_vidx = sub_reg;
    }
    const char *q_reg = fmt_text("%%!lut_q_%d_%u", id, c);
    ins_t tb = {0};
    tb.line = line;
    tb.op = OP_TBL;
    tb.dst = q_reg;
    tb.ty = v8i8;
    tb.tbl_count = ntables;
    for (int t = 0; t < ntables; t++) {
      u128 vals[16];
      for (uint32_t j = 0; j < 16; j++) {
        uint32_t pos = base + (uint32_t)t * 16 + j;
        vals[j] = pos < cg->len ? (u128)cg->bytes[pos] : 0;
      }
      tb.tbl[t] = make_vec_const_opnd(16, 8, vals);
    }
    tb.a = make_reg_opnd(cur_vidx);
    push_lowered(out, out_count, &tb);
    if (acc_reg == NULL) {
      acc_reg = q_reg;
    } else {
      const char *or_reg = fmt_text("%%!lut_or_%d_%u", id, c);
      ins_t oi = {0};
      oi.line = line; oi.op = OP_OR; oi.dst = or_reg; oi.ty = v8i8;
      oi.a = make_reg_opnd(acc_reg); oi.b = make_reg_opnd(q_reg);
      push_lowered(out, out_count, &oi);
      acc_reg = or_reg;
    }
  }
  const char *o64_reg = fmt_text("%%!lut_o64_%d", id);
  ins_t b2 = {0};
  b2.line = line; b2.op = OP_BITCAST; b2.dst = o64_reg; b2.src_ty = v8i8; b2.ty = i64_ty; b2.a = make_reg_opnd(acc_reg);
  ins_t t2 = {0};
  t2.line = line; t2.op = OP_TRUNC; t2.dst = dst; t2.src_ty = i64_ty; t2.ty = i8_ty; t2.a = make_reg_opnd(o64_reg);
  push_lowered(out, out_count, &b2);
  push_lowered(out, out_count, &t2);
}

static void lower_const_globals(fn_t *fn) {
  bool any = false;
  for (int i = 0; i < fn->ins_count; i++) {
    if (fn->ins[i].global_name != NULL) {
      any = true;
      break;
    }
  }
  if (!any) {
    return;
  }
  cg_gep_info_t *geps = arena_alloc(sizeof(cg_gep_info_t) * (size_t)fn->ins_count);
  int gep_count = 0;
  for (int b = 0; b < fn->block_count; b++) {
    for (int k = 0; k < fn->blocks[b].count; k++) {
      const ins_t *ins = &fn->ins[fn->blocks[b].first + k];
      if (ins->op == OP_GEP && ins->global_name != NULL) {
        const const_global_t *cg = find_const_global(fn, ins->global_name);
        if (cg == NULL) {
          unsupported(ins->line, "global '%s' is not a supported constant [N x i8] array (1..%d bytes)",
                      ins->global_name, MAX_CONST_GLOBAL_BYTES);
        }
        if (ins->global_gep_len != 0 && ins->global_gep_len != cg->len) {
          unsupported(ins->line, "getelementptr array length %u does not match global '%s' length %u",
                      ins->global_gep_len, ins->global_name, cg->len);
        }
        geps[gep_count].gep = ins;
        geps[gep_count].cg = cg;
        geps[gep_count].block = b;
        geps[gep_count].pos = k;
        gep_count++;
      }
    }
  }
  /* Count uses of each constant-global GEP register; only load i8 align 1 is allowed. */
  for (int b = 0; b < fn->block_count; b++) {
    for (int k = 0; k < fn->blocks[b].count; k++) {
      const ins_t *ins = &fn->ins[fn->blocks[b].first + k];
      if (ins->op == OP_LOAD && ins->global_name == NULL) {
        int gi = find_cg_gep(geps, gep_count, ins->a.ref);
        if (gi >= 0) {
          geps[gi].total_uses++;
          bool dom = (geps[gi].block == b && geps[gi].pos < k) || (geps[gi].block == 0 && b != 0);
          if (dom && ins->ty.kind == TY_INT && ins->ty.bits == 8 && ins->load_lg == 0) {
            geps[gi].load_uses++;
          }
        }
      } else if (ins->op == OP_PHI) {
        for (int j = 0; j < ins->incoming_count; j++) {
          count_cg_gep_use(geps, gep_count, ins->incoming[j].ref);
        }
      } else if (ins->op == OP_TBL) {
        for (int j = 0; j < ins->tbl_count; j++) {
          count_cg_gep_use(geps, gep_count, ins->tbl[j].ref);
        }
        count_cg_gep_use(geps, gep_count, ins->a.ref);
      } else {
        count_cg_gep_use(geps, gep_count, ins->a.ref);
        count_cg_gep_use(geps, gep_count, ins->b.ref);
        count_cg_gep_use(geps, gep_count, ins->c.ref);
      }
    }
  }
  for (int i = 0; i < gep_count; i++) {
    if (geps[i].total_uses != geps[i].load_uses) {
      unsupported(geps[i].gep->line,
                  "pointer to constant global '%s' may only be used by 'load i8, align 1'",
                  geps[i].cg->name);
    }
  }
  ins_t *out = arena_alloc(sizeof(ins_t) * MAX_INSTRUCTIONS);
  int out_count = 0;
  int seq = 0;
  for (int b = 0; b < fn->block_count; b++) {
    int old_first = fn->blocks[b].first;
    int old_count = fn->blocks[b].count;
    int new_first = out_count;
    for (int k = 0; k < old_count; k++) {
      const ins_t *src = &fn->ins[old_first + k];
      if (src->op == OP_GEP && src->global_name != NULL) {
        continue;
      }
      if (src->op == OP_LOAD && src->global_name != NULL) {
        const const_global_t *cg = find_const_global(fn, src->global_name);
        if (cg == NULL) {
          unsupported(src->line, "global '%s' is not a supported constant [N x i8] array (1..%d bytes)",
                      src->global_name, MAX_CONST_GLOBAL_BYTES);
        }
        if (src->ty.kind != TY_INT || src->ty.bits != 8 || src->load_lg != 0) {
          unsupported(src->line, "load from constant global '%s' must be 'load i8, align 1'", cg->name);
        }
        opnd_t dummy = {0};
        emit_const_global_lookup(out, &out_count, src->line, src->dst, cg, false, (ty_t){TY_INT, 1, 64, false}, dummy,
                                 0, seq++);
        continue;
      }
      if (src->op == OP_LOAD) {
        int gi = find_cg_gep(geps, gep_count, src->a.ref);
        if (gi >= 0) {
          const ins_t *g = geps[gi].gep;
          emit_const_global_lookup(out, &out_count, src->line, src->dst, geps[gi].cg, g->gep_var, g->src_ty, g->b,
                                   g->gep_offset, seq++);
          continue;
        }
      }
      push_lowered(out, &out_count, src);
    }
    fn->blocks[b].first = new_first;
    fn->blocks[b].count = out_count - new_first;
  }
  fn->ins = out;
  fn->ins_count = out_count;
}

static uint32_t offset_align_lg(uint32_t base_lg, uint32_t off) {
  if (off == 0) {
    return base_lg;
  }
  uint32_t ctz = 0;
  while (((off >> ctz) & 1U) == 0 && ctz < base_lg) {
    ctz++;
  }
  return ctz < base_lg ? ctz : base_lg;
}

static void lower_memset(fn_t *fn) {
  bool any = false;
  for (int i = 0; i < fn->ins_count; i++) {
    if (fn->ins[i].op == OP_MEMSET) {
      any = true;
      break;
    }
  }
  if (!any) {
    return;
  }
  ins_t *out = arena_alloc(sizeof(ins_t) * MAX_INSTRUCTIONS);
  int out_count = 0;
  int seq = 0;
  int msw_seq = 0;
  ty_t ptr_ty = {TY_PTR, 1, 0, false};
  ty_t i8_ty = {TY_INT, 1, 8, false};
  for (int b = 0; b < fn->block_count; b++) {
    int old_first = fn->blocks[b].first;
    int old_count = fn->blocks[b].count;
    int new_first = out_count;
    for (int k = 0; k < old_count; k++) {
      const ins_t *src = &fn->ins[old_first + k];
      if (src->op != OP_MEMSET) {
        push_lowered(out, &out_count, src);
        continue;
      }
      int id = seq++;
      if (src->arg_noundef[1]) {
        const char *nd_reg = fmt_text("%%!ms_nd_%d", id);
        ins_t nd = {0};
        nd.line = src->line;
        nd.op = OP_BITCAST;
        nd.dst = nd_reg;
        nd.src_ty = i8_ty;
        nd.ty = i8_ty;
        nd.a = src->b;
        nd.result_noundef = true;
        push_lowered(out, &out_count, &nd);
      }
      uint32_t total = src->memset_len;
      if (total == 0) {
        if (src->arg_noundef[0] || src->load_lg > 0) {
          unsupported(src->line, "zero-length memset with pointer noundef or alignment > 1 is not supported");
        }
        continue;
      }
      bool val_is_const = (src->b.ref == NULL);
      u128 cbyte = val_is_const ? (src->b.lane_value[0] & 0xFFU) : 0;
      const char *splat16_reg = NULL;
      if (!val_is_const && total >= 16) {
        splat16_reg = fmt_text("%%!ms_v16_%d", id);
        ty_t v16i8 = {TY_VEC, 16, 8, false};
        emit_splat_lowered(out, &out_count, src->line, splat16_reg, v16i8, src->b, "ms", id);
      }
      uint32_t off = 0;
      int chunk_idx = 0;
      while (off < total) {
        uint32_t rem = total - off;
        uint32_t sz = rem >= 16 ? 16 : rem >= 8 ? 8 : rem >= 4 ? 4 : rem >= 2 ? 2 : 1;
        ty_t store_ty = (sz == 16) ? (ty_t){TY_VEC, 16, 8, false} : (ty_t){TY_INT, 1, sz * 8, false};
        opnd_t val_opnd;
        if (val_is_const) {
          if (sz == 16) {
            val_opnd = make_vec_splat_const_opnd(16, 8, cbyte);
          } else {
            u128 rep = 0;
            for (uint32_t j = 0; j < sz; j++) {
              rep |= cbyte << (j * 8);
            }
            val_opnd = make_const_opnd(sz * 8, rep);
          }
        } else if (sz == 16) {
          val_opnd = make_reg_opnd(splat16_reg);
        } else if (sz == 1) {
          val_opnd = src->b;
        } else {
          const char *sv_reg = fmt_text("%%!ms_s%u_%d_%d", sz, id, chunk_idx);
          const char *sc_reg = fmt_text("%%!ms_i%u_%d_%d", sz, id, chunk_idx);
          ty_t v_sz = {TY_VEC, sz, 8, false};
          emit_splat_lowered(out, &out_count, src->line, sv_reg, v_sz, src->b, "msw", msw_seq++);
          ins_t bc = {0};
          bc.line = src->line;
          bc.op = OP_BITCAST;
          bc.dst = sc_reg;
          bc.src_ty = v_sz;
          bc.ty = store_ty;
          bc.a = make_reg_opnd(sv_reg);
          push_lowered(out, &out_count, &bc);
          val_opnd = make_reg_opnd(sc_reg);
        }
        opnd_t dst_ptr = src->a;
        if (off > 0) {
          const char *gep_reg = fmt_text("%%!ms_p_%d_%d", id, chunk_idx);
          ins_t gp = {0};
          gp.line = src->line;
          gp.op = OP_GEP;
          gp.dst = gep_reg;
          gp.inbounds = true;
          gp.ty = ptr_ty;
          gp.a = src->a;
          gp.gep_offset = off;
          push_lowered(out, &out_count, &gp);
          dst_ptr = make_reg_opnd(gep_reg);
        }
        ins_t st = {0};
        st.line = src->line;
        st.op = OP_STORE;
        st.ty = store_ty;
        st.a = val_opnd;
        st.b = dst_ptr;
        st.load_lg = offset_align_lg(src->load_lg, off);
        st.is_tail_call = src->is_tail_call;
        push_lowered(out, &out_count, &st);
        off += sz;
        chunk_idx++;
      }
    }
    fn->blocks[b].first = new_first;
    fn->blocks[b].count = out_count - new_first;
  }
  fn->ins = out;
  fn->ins_count = out_count;
}

static int slot_of(const fn_t *fn, const char *name) {
  if (name == NULL) {
    return 0;
  }
  if (fn->out_bytes > 0 && fn->out_param >= 0 && fn->out_param < fn->arg_count &&
      strcmp(fn->args[fn->out_param].name, name) == 0) {
    return -1;
  }
  for (int i = 0; i < fn->ins_count; i++) {
    if (fn->ins[i].dst != NULL && strcmp(fn->ins[i].dst, name) == 0) {
      return fn->ins[i].op == OP_ALLOCA ? i + 1 : fn->ins[i].op == OP_GEP ? fn->ins[i].slot1 : 0;
    }
  }
  return 0;
}

static void resolve_slots(fn_t *fn) {
  if (fn->out_bytes > 0) {
    if (fn->out_param < 0 || fn->out_param >= fn->arg_count) {
      unsupported(fn->line, "--out-param %d is out of range for function with %d parameters", fn->out_param,
                  fn->arg_count);
    }
    if (fn->args[fn->out_param].ty.kind != TY_PTR) {
      unsupported(fn->line, "--out-param %d must be a pointer parameter", fn->out_param);
    }
  }
  int input_pointers = 0;
  for (int i = 0; i < fn->arg_count; i++) {
    if (fn->args[i].ty.kind == TY_PTR && !(fn->out_bytes > 0 && i == fn->out_param)) {
      input_pointers++;
    }
  }
  if (input_pointers > 1) {
    unsupported(fn->line, "functions may take at most one input pointer parameter, found %d", input_pointers);
  }
  bool any = fn->out_bytes > 0;
  for (int i = 0; i < fn->ins_count; i++) {
    any = any || fn->ins[i].op == OP_ALLOCA;
  }
  if (!any) {
    for (int i = 0; i < fn->ins_count; i++) {
      if (fn->ins[i].op == OP_STORE) {
        unsupported(fn->ins[i].line, "a store into the input buffer is not supported (only into a local object)");
      }
      if (fn->ins[i].op == OP_LIFE) {
        unsupported(fn->ins[i].line, "a lifetime marker must name an alloca itself");
      }
      if (fn->ins[i].op == OP_LOAD && fn->in_readnone) {
        unsupported(fn->ins[i].line, "load from a readnone input parameter is not supported");
      }
    }
    return;
  }
  /* A getelementptr may come before its base in the file (blocks out of order), so repeat until
     nothing changes; a chain of n getelementptrs settles within n rounds. */
  for (bool changed = true; changed;) {
    changed = false;
    for (int i = 0; i < fn->ins_count; i++) {
      ins_t *ins = &fn->ins[i];
      int slot = ins->op == OP_ALLOCA ? i + 1
                 : ins->op == OP_GEP || ins->op == OP_LOAD || ins->op == OP_LIFE ? slot_of(fn, ins->a.ref)
                 : ins->op == OP_STORE ? slot_of(fn, ins->b.ref)
                                       : 0;
      if (slot != ins->slot1) {
        ins->slot1 = slot;
        changed = true;
      }
    }
  }
  for (int i = 0; i < fn->ins_count; i++) {
    ins_t *ins = &fn->ins[i];
    if (ins->op == OP_ALLOCA) {
      if (i >= fn->blocks[0].count) {
        unsupported(ins->line, "an alloca outside the entry block is not supported");
      }
      ins->alloca_live = true;
    }
  }
  for (int i = 0; i < fn->ins_count; i++) {
    ins_t *ins = &fn->ins[i];
    if (ins->op == OP_STORE && ins->slot1 == 0) {
      unsupported(ins->line, "a store into the input buffer is not supported (only into a local object)");
    }
    if (ins->op == OP_STORE && ins->slot1 > 0 && ins->is_tail_call) {
      unsupported(ins->line, "tail call memset into a local alloca is undefined behaviour (not supported)");
    }
    if (ins->op == OP_LIFE) {
      const ins_t *obj = ins->slot1 > 0 ? &fn->ins[ins->slot1 - 1] : NULL;
      if (obj == NULL || strcmp(obj->dst, ins->a.ref) != 0) {
        unsupported(ins->line, "a lifetime marker must name an alloca itself");
      }
      if (ins->life_size != obj->alloca_size) {
        unsupported(ins->line, "a lifetime marker of %llu bytes on an object of %u bytes is not supported",
                    (unsigned long long)ins->life_size, obj->alloca_size);
      }
      if (ins->life_start) {
        fn->ins[ins->slot1 - 1].alloca_live = false; /* initially dead (LangRef) */
      }
    }
    if ((ins->op == OP_LOAD || ins->op == OP_STORE) && ins->slot1 > 0 &&
        ins->load_lg > fn->ins[ins->slot1 - 1].load_lg) {
      /* The object is placed at a multiple of its own alignment only; a stronger promise would
         depend on where it lands. */
      unsupported(ins->line, "an access with align %u to an object with align %u is not supported",
                  1U << ins->load_lg, 1U << fn->ins[ins->slot1 - 1].load_lg);
    }
    if (ins->op == OP_LOAD && ins->slot1 == 0 && fn->in_readnone) {
      unsupported(ins->line, "load from a readnone input parameter is not supported");
    }
    if ((ins->op == OP_LOAD || ins->op == OP_STORE) && ins->slot1 < 0) {
      if (fn->out_readnone) {
        unsupported(ins->line, "access to a readnone output parameter is not supported");
      }
      if (ins->op == OP_LOAD && fn->out_writeonly) {
        unsupported(ins->line, "load from a writeonly output parameter is not supported");
      }
      if (ins->op == OP_STORE && fn->out_readonly) {
        unsupported(ins->line, "store to a readonly output parameter is not supported");
      }
      if (ins->load_lg > 4) {
        unsupported(ins->line, "access with align %u on output buffer is not supported (at most 16)",
                    1U << ins->load_lg);
      }
    }
    /* Every other use of a pointer to a local object. */
    const opnd_t *uses[4 + MAX_PHI_INCOMING];
    int n = 0;
    switch (ins->op) {
    case OP_ALLOCA:
    case OP_LIFE:
      break;
    case OP_GEP:
      uses[n++] = &ins->b;
      break;
    case OP_LOAD:
      break;
    case OP_STORE:
      uses[n++] = &ins->a;
      break;
    case OP_PHI:
      for (int k = 0; k < ins->incoming_count; k++) {
        uses[n++] = &ins->incoming[k];
      }
      break;
    case OP_TBL:
      for (int k = 0; k < ins->tbl_count; k++) {
        uses[n++] = &ins->tbl[k];
      }
      uses[n++] = &ins->a;
      break;
    default:
      uses[n++] = &ins->a;
      uses[n++] = &ins->b;
      uses[n++] = &ins->c;
      break;
    }
    for (int k = 0; k < n; k++) {
      if (slot_of(fn, uses[k]->ref) != 0) {
        unsupported(ins->line, "a pointer to a local object may only be used by getelementptr, load, store and "
                               "llvm.lifetime (found a use of '%s')", uses[k]->ref);
      }
    }
  }
}

/* ---------- control-flow order ---------- */

static bool is_terminator(op_t op) {
  return op == OP_BR || op == OP_CONDBR || op == OP_SWITCH || op == OP_RET;
}

/* Does this terminator have an edge to the block called `label`? */
static bool branches_to(const ins_t *term, const char *label) {
  if (term->op == OP_RET) {
    return false;
  }
  if (strcmp(term->target_true, label) == 0 || (term->op == OP_CONDBR && strcmp(term->target_false, label) == 0)) {
    return true;
  }
  for (int i = 0; i < term->case_count; i++) {
    if (strcmp(term->case_label[i], label) == 0) {
      return true;
    }
  }
  return false;
}

static int find_block(const fn_t *fn, const char *label, int line) {
  for (int i = 0; i < fn->block_count; i++) {
    if (strcmp(fn->blocks[i].label, label) == 0) {
      return i;
    }
  }
  unsupported(line, "branch to unknown label '%%%s'", label);
  return -1;
}

static const ins_t *terminator_of(const fn_t *fn, int block) {
  const block_t *b = &fn->blocks[block];
  return &fn->ins[b->first + b->count - 1];
}

static void check_block_shape(const fn_t *fn) {
  for (int i = 0; i < fn->block_count; i++) {
    const block_t *b = &fn->blocks[i];
    if (b->count == 0) {
      unsupported(b->label_line, "basic block '%%%s' is empty", b->label);
    }
    for (int k = 0; k < b->count; k++) {
      const ins_t *ins = &fn->ins[b->first + k];
      bool last = k == b->count - 1;
      if (is_terminator(ins->op) != last) {
        unsupported(ins->line, "basic block '%%%s' must end with exactly one terminator", b->label);
      }
    }
    for (int j = 0; j < i; j++) {
      if (strcmp(fn->blocks[j].label, b->label) == 0) {
        unsupported(b->label_line, "duplicate label '%%%s'", b->label);
      }
    }
  }
}

typedef struct {
  const fn_t *fn;
  uint8_t *state; /* 0 unvisited, 1 on the stack, 2 finished */
  int *postorder;
  int count;
} dfs_t;

static void dfs_visit(dfs_t *dfs, int block) {
  if (dfs->state[block] == 2) {
    return;
  }
  const ins_t *term = terminator_of(dfs->fn, block);
  if (dfs->state[block] == 1) {
    unsupported(term->line, "loop through block '%%%s'; only acyclic control flow is supported",
                dfs->fn->blocks[block].label);
  }
  dfs->state[block] = 1;
  if (term->op != OP_RET) {
    dfs_visit(dfs, find_block(dfs->fn, term->target_true, term->line));
    if (term->op == OP_CONDBR) {
      dfs_visit(dfs, find_block(dfs->fn, term->target_false, term->line));
    }
    for (int i = 0; i < term->case_count; i++) {
      dfs_visit(dfs, find_block(dfs->fn, term->case_label[i], term->line));
    }
  }
  dfs->state[block] = 2;
  dfs->postorder[dfs->count++] = block;
}

/* ---------- SMT emission ---------- */

typedef struct {
  const char *name;
  ty_t ty;
  uint64_t ptr_offset;
} value_t;

typedef struct {
  const fn_t *fn;
  const char *side; /* "A" or "B" */
  uint32_t bytes;
  sb_t *out;
  value_t *values;
  int value_count;
  sb_t undefined;   /* disjuncts: reachable undefined behaviour */
  sb_t ret_value;   /* nested ite over return blocks */
  sb_t ret_poison;
  int ret_count;
  bool *emitted;    /* per block */
} emit_t;

static const value_t *lookup(const emit_t *em, const char *name, int line) {
  for (int i = 0; i < em->value_count; i++) {
    if (strcmp(em->values[i].name, name) == 0) {
      return &em->values[i];
    }
  }
  unsupported(line, "use of undefined value '%s'", name);
  return NULL;
}

static void define_value(emit_t *em, const char *name, ty_t ty, uint64_t ptr_offset, int line) {
  for (int i = 0; i < em->value_count; i++) {
    if (strcmp(em->values[i].name, name) == 0) {
      unsupported(line, "value '%s' is defined twice", name);
    }
  }
  value_t value = {name, ty, ptr_offset};
  em->values[em->value_count++] = value;
}

/* SMT term for the value of an operand; checks the operand's type. */
static const char *val(const emit_t *em, opnd_t opnd, ty_t ty, int line) {
  if (opnd.ref == NULL) {
    return opnd.lit;
  }
  const value_t *value = lookup(em, opnd.ref, line);
  if (!ty_eq(value->ty, ty)) {
    unsupported(line, "value '%s' has type %s but is used as %s", opnd.ref, ty_name(value->ty), ty_name(ty));
  }
  return fmt_text("|%s.%s|", em->side, opnd.ref);
}

static const char *poi(const emit_t *em, opnd_t opnd) {
  return opnd.ref == NULL ? "false" : fmt_text("|%s.%s.p|", em->side, opnd.ref);
}

static const char *lane(ty_t ty, const char *term, uint32_t index) {
  if (ty.kind != TY_VEC) {
    return term;
  }
  return fmt_text("((_ extract %u %u) %s)", (index + 1) * ty.bits - 1, index * ty.bits, term);
}

static const char *sign_bit(uint32_t bits, const char *term) {
  return fmt_text("((_ extract %u %u) %s)", bits - 1, bits - 1, term);
}

static void emit_def(emit_t *em, const ins_t *ins, const char *value, const char *poison) {
  sb_add(em->out, "(define-fun |%s.%s| () (_ BitVec %u) %s)\n", em->side, ins->dst, ty_total_bits(ins->ty), value);
  sb_add(em->out, "(define-fun |%s.%s.p| () Bool %s)\n", em->side, ins->dst, poison);
  define_value(em, ins->dst, ins->ty, 0, ins->line);
}

static const char *range_violation(range_t range, const char *term) {
  return fmt_text("(not (bvult (bvsub %s %s) %s))", term, bv_lit(range.bits, range.lo),
                  bv_lit(range.bits, range.hi - range.lo));
}

/* Value of one lane of a binary operator, and the condition under which its flags make it poison. */
/* Value of one lane of a binary intrinsic; these never make poison themselves. */
static const char *intrinsic_lane(const ins_t *ins, const char *x, const char *y) {
  uint32_t n = ins->ty.bits;
  const char *ones = fmt_text("(bvnot %s)", bv_lit(n, 0));
  const char *smax = fmt_text("(bvlshr %s %s)", ones, bv_lit(n, 1));
  const char *smin = fmt_text("(bvnot %s)", smax);
  const char *sum = fmt_text("(bvadd %s %s)", x, y);
  const char *diff = fmt_text("(bvsub %s %s)", x, y);
  const char *sx = sign_bit(n, x);
  const char *sy = sign_bit(n, y);
  switch (ins->op) {
  case OP_UMAX:
    return fmt_text("(ite (bvuge %s %s) %s %s)", x, y, x, y);
  case OP_UMIN:
    return fmt_text("(ite (bvule %s %s) %s %s)", x, y, x, y);
  case OP_SMAX:
    return fmt_text("(ite (bvsge %s %s) %s %s)", x, y, x, y);
  case OP_SMIN:
    return fmt_text("(ite (bvsle %s %s) %s %s)", x, y, x, y);
  case OP_UADDSAT:
    return fmt_text("(ite (bvult %s %s) %s %s)", sum, x, ones, sum);
  case OP_USUBSAT:
    return fmt_text("(ite (bvult %s %s) %s %s)", x, y, bv_lit(n, 0), diff);
  case OP_SADDSAT:
    /* Overflow: the operands agree in sign and the wrapped sum does not. */
    return fmt_text("(ite (and (= %s %s) (not (= %s %s))) (ite (= %s #b1) %s %s) %s)", sx, sy, sx, sign_bit(n, sum), sx,
                    smin, smax, sum);
  case OP_SSUBSAT:
    /* Overflow: the operands differ in sign and the wrapped difference leaves x's. */
    return fmt_text("(ite (and (not (= %s %s)) (not (= %s %s))) (ite (= %s #b1) %s %s) %s)", sx, sy, sx,
                    sign_bit(n, diff), sx, smin, smax, diff);
  default:
    fprintf(stderr, "internal: not a binary intrinsic\n");
    fail_exit();
    return NULL;
  }
}

static const char *binop_lane(const ins_t *ins, const char *x, const char *y, sb_t *violation) {
  static const char *const smt_name[] = {"bvadd", "bvsub", "bvmul", "bvand", "bvor", "bvxor", "bvshl", "bvlshr", "bvashr"};
  uint32_t n = ins->ty.bits;
  if (ins->op >= OP_UMAX && ins->op <= OP_SSUBSAT) {
    return intrinsic_lane(ins, x, y);
  }
  const char *r = fmt_text("(%s %s %s)", smt_name[ins->op], x, y);
  const char *sx = sign_bit(n, x);
  const char *sy = sign_bit(n, y);
  const char *sr = sign_bit(n, r);
  switch (ins->op) {
  case OP_ADD:
    if (ins->nuw) {
      sb_add(violation, " (bvult %s %s)", r, x);
    }
    if (ins->nsw) {
      sb_add(violation, " (and (= %s %s) (not (= %s %s)))", sx, sy, sx, sr);
    }
    break;
  case OP_SUB:
    if (ins->nuw) {
      sb_add(violation, " (bvult %s %s)", x, y);
    }
    if (ins->nsw) {
      sb_add(violation, " (and (not (= %s %s)) (not (= %s %s)))", sx, sy, sx, sr);
    }
    break;
  case OP_MUL:
    if (ins->nuw) {
      sb_add(violation, " (not (= ((_ extract %u %u) (bvmul ((_ zero_extend %u) %s) ((_ zero_extend %u) %s))) %s))",
             2 * n - 1, n, n, x, n, y, bv_lit(n, 0));
    }
    if (ins->nsw) {
      sb_add(violation, " (not (= (bvmul ((_ sign_extend %u) %s) ((_ sign_extend %u) %s)) ((_ sign_extend %u) %s)))",
             n, x, n, y, n, r);
    }
    break;
  case OP_SHL:
  case OP_LSHR:
  case OP_ASHR:
    sb_add(violation, " (bvuge %s %s)", y, bv_lit(n, n));
    if (ins->nuw) {
      sb_add(violation, " (not (= (bvlshr %s %s) %s))", r, y, x);
    }
    if (ins->nsw) {
      sb_add(violation, " (not (= (bvashr %s %s) %s))", r, y, x);
    }
    if (ins->exact) {
      sb_add(violation, " (not (= (bvshl %s %s) %s))", r, y, x);
    }
    break;
  case OP_OR:
    if (ins->disjoint) {
      sb_add(violation, " (not (= (bvand %s %s) %s))", x, y, bv_lit(n, 0));
    }
    break;
  default:
    break;
  }
  return r;
}

static const char *icmp_lane(const ins_t *ins, const char *x, const char *y, sb_t *violation) {
  static const struct {
    const char *pred;
    const char *fmt;
  } table[] = {{"eq", "(= %s %s)"},     {"ne", "(not (= %s %s))"}, {"ugt", "(bvugt %s %s)"}, {"uge", "(bvuge %s %s)"},
               {"ult", "(bvult %s %s)"}, {"ule", "(bvule %s %s)"},  {"sgt", "(bvsgt %s %s)"}, {"sge", "(bvsge %s %s)"},
               {"slt", "(bvslt %s %s)"}, {"sle", "(bvsle %s %s)"}};
  const char *cond = NULL;
  for (size_t i = 0; i < sizeof(table) / sizeof(table[0]); i++) {
    if (strcmp(ins->pred, table[i].pred) == 0) {
      cond = fmt_text(table[i].fmt, x, y);
    }
  }
  if (ins->samesign) {
    uint32_t n = ins->src_ty.bits;
    sb_add(violation, " (not (= %s %s))", sign_bit(n, x), sign_bit(n, y));
  }
  return fmt_text("(ite %s #b1 #b0)", cond);
}

static const char *cast_lane(const ins_t *ins, const char *x, sb_t *violation) {
  uint32_t from = ins->src_ty.bits;
  uint32_t to = ins->ty.bits;
  if (ins->op == OP_ZEXT) {
    if (ins->nneg) {
      sb_add(violation, " (= %s #b1)", sign_bit(from, x));
    }
    return fmt_text("((_ zero_extend %u) %s)", to - from, x);
  }
  if (ins->op == OP_SEXT) {
    return fmt_text("((_ sign_extend %u) %s)", to - from, x);
  }
  const char *r = fmt_text("((_ extract %u 0) %s)", to - 1, x);
  if (ins->nuw) {
    sb_add(violation, " (not (= ((_ extract %u %u) %s) %s))", from - 1, to, x, bv_lit(from - to, 0));
  }
  if (ins->nsw) {
    sb_add(violation, " (not (= ((_ sign_extend %u) %s) %s))", from - to, r, x);
  }
  return r;
}

/* Apply a per-lane operator across all lanes and define the result. */
static void emit_lanewise(emit_t *em, const ins_t *ins) {
  ty_t operand_ty = ins->op == OP_ICMP || ins->op == OP_ZEXT || ins->op == OP_SEXT || ins->op == OP_TRUNC ? ins->src_ty
                                                                                                         : ins->ty;
  bool unary = ins->op == OP_ZEXT || ins->op == OP_SEXT || ins->op == OP_TRUNC;
  const char *a = val(em, ins->a, operand_ty, ins->line);
  const char *b = unary ? NULL : val(em, ins->b, operand_ty, ins->line);
  sb_t value = {0};
  sb_t violation = {0};
  if (ins->ty.lanes > 1) {
    sb_add(&value, "(concat");
  }
  for (uint32_t i = ins->ty.lanes; i > 0; i--) {
    const char *x = lane(operand_ty, a, i - 1);
    const char *y = unary ? NULL : lane(operand_ty, b, i - 1);
    const char *r = ins->op == OP_ICMP ? icmp_lane(ins, x, y, &violation)
                    : unary            ? cast_lane(ins, x, &violation)
                                       : binop_lane(ins, x, y, &violation);
    sb_add(&value, ins->ty.lanes > 1 ? " %s" : "%s", r);
  }
  if (ins->ty.lanes > 1) {
    sb_add(&value, ")");
  }
  const char *poison = fmt_text("(or %s %s%s)", poi(em, ins->a), unary ? "false" : poi(em, ins->b), sb_text(&violation));
  emit_def(em, ins, sb_text(&value), poison);
}

static void emit_select(emit_t *em, const ins_t *ins) {
  const char *c = val(em, ins->c, ins->cond_ty, ins->line);
  const char *a = val(em, ins->a, ins->ty, ins->line);
  const char *b = val(em, ins->b, ins->ty, ins->line);
  if (ins->cond_ty.kind == TY_INT) {
    /* Only the chosen arm's poison propagates. */
    emit_def(em, ins, fmt_text("(ite (= %s #b1) %s %s)", c, a, b),
             fmt_text("(or %s (ite (= %s #b1) %s %s))", poi(em, ins->c), c, poi(em, ins->a), poi(em, ins->b)));
    return;
  }
  sb_t value = {0};
  bool many = ins->ty.lanes > 1;
  sb_add(&value, many ? "(concat" : "");
  for (uint32_t i = ins->ty.lanes; i > 0; i--) {
    sb_add(&value, " (ite (= %s #b1) %s %s)", lane(ins->cond_ty, c, i - 1), lane(ins->ty, a, i - 1),
           lane(ins->ty, b, i - 1));
  }
  sb_add(&value, many ? ")" : "");
  emit_def(em, ins, sb_text(&value),
           fmt_text("(or %s %s %s)", poi(em, ins->c), poi(em, ins->a), poi(em, ins->b)));
}

static void emit_cttz(emit_t *em, const ins_t *ins) {
  uint32_t n = ins->ty.bits;
  const char *x = val(em, ins->a, ins->ty, ins->line);
  sb_t value = {0};
  for (uint32_t i = 0; i < n; i++) {
    sb_add(&value, "(ite (= ((_ extract %u %u) %s) #b1) %s ", i, i, x, bv_lit(n, i));
  }
  sb_add(&value, "%s", bv_lit(n, n));
  for (uint32_t i = 0; i < n; i++) {
    sb_add(&value, ")");
  }
  sb_t poison = {0};
  sb_add(&poison, "(or %s", poi(em, ins->a));
  if (ins->zero_is_poison) {
    sb_add(&poison, " (= %s %s)", x, bv_lit(n, 0));
  }
  if (ins->arg_range.present) {
    sb_add(&poison, " %s", range_violation(ins->arg_range, x));
  }
  if (ins->result_range.present) {
    sb_add(&poison, " %s", range_violation(ins->result_range, fmt_text("|%s.%s|", em->side, ins->dst)));
  }
  sb_add(&poison, ")");
  emit_def(em, ins, sb_text(&value), sb_text(&poison));
}

/* llvm.bswap, llvm.ctpop and llvm.abs, lane by lane. Only abs with is_int_min_poison
   adds poison: on the most negative value. */
static void emit_un(emit_t *em, const ins_t *ins) {
  uint32_t n = ins->ty.bits;
  const char *a = val(em, ins->a, ins->ty, ins->line);
  sb_t value = {0};
  sb_t violation = {0};
  bool many = ins->ty.lanes > 1;
  sb_add(&value, many ? "(concat" : "");
  for (uint32_t i = ins->ty.lanes; i > 0; i--) {
    const char *x = lane(ins->ty, a, i - 1);
    sb_t r = {0};
    if (ins->un_op == 0) {
      /* the low byte of x becomes the high byte of the result */
      sb_add(&r, "(concat");
      for (uint32_t byte = 0; byte < n / 8; byte++) {
        sb_add(&r, " ((_ extract %u %u) %s)", 8 * byte + 7, 8 * byte, x);
      }
      sb_add(&r, ")");
    } else if (ins->un_op == 1) {
      if (n == 1) {
        sb_add(&r, "%s", x);
      } else {
        sb_add(&r, "(bvadd");
        for (uint32_t bit = 0; bit < n; bit++) {
          sb_add(&r, " ((_ zero_extend %u) ((_ extract %u %u) %s))", n - 1, bit, bit, x);
        }
        sb_add(&r, ")");
      }
    } else {
      sb_add(&r, "(ite (= %s #b1) (bvneg %s) %s)", sign_bit(n, x), x, x);
      if (ins->zero_is_poison) {
        sb_add(&violation, " (= %s (bvnot (bvlshr (bvnot %s) %s)))", x, bv_lit(n, 0), bv_lit(n, 1));
      }
    }
    sb_add(&value, many ? " %s" : "%s", sb_text(&r));
  }
  sb_add(&value, many ? ")" : "");
  emit_def(em, ins, sb_text(&value), fmt_text("(or %s%s)", poi(em, ins->a), sb_text(&violation)));
}

/* fshl: the high half of (a:b) << (c mod n); fshr: the low half of (a:b) >> (c mod n). */
static void emit_fsh(emit_t *em, const ins_t *ins) {
  uint32_t n = ins->ty.bits;
  const char *a = val(em, ins->a, ins->ty, ins->line);
  const char *b = val(em, ins->b, ins->ty, ins->line);
  const char *c = val(em, ins->c, ins->ty, ins->line);
  const char *amount = fmt_text("((_ zero_extend %u) (bvurem %s %s))", n, c, bv_lit(n, n));
  const char *value =
      ins->fsh_left ? fmt_text("((_ extract %u %u) (bvshl (concat %s %s) %s))", 2 * n - 1, n, a, b, amount)
                    : fmt_text("((_ extract %u 0) (bvlshr (concat %s %s) %s))", n - 1, a, b, amount);
  emit_def(em, ins, value, fmt_text("(or %s %s %s)", poi(em, ins->a), poi(em, ins->b), poi(em, ins->c)));
}

/* ucmp/scmp: -1 (all ones), 0 or 1 at the result width. */
/* NEON TBL, as PEquiv.Sem.tbl_lanes: lane i is the byte idx_i of the tables put end to end (the
   first in the low bits), which is the table shifted right by 8 idx_i bits: past the end the
   shift empties it, and the lane is 0. Poison in any operand poisons the result. */
static void emit_tbl(emit_t *em, const ins_t *ins) {
  ty_t vec16 = {TY_VEC, 16, 8, false};
  uint32_t width = 128u * (uint32_t)ins->tbl_count;
  sb_t table = {0};
  sb_t poison = {0};
  for (int k = ins->tbl_count - 1; k >= 0; k--) {
    const char *t = val(em, ins->tbl[k], vec16, ins->line);
    sb_add(&table, k == ins->tbl_count - 1 ? "%s" : " %s", t);
    sb_add(&poison, " %s", poi(em, ins->tbl[k]));
  }
  const char *joined = ins->tbl_count == 1 ? sb_text(&table) : fmt_text("(concat %s)", sb_text(&table));
  const char *idx = val(em, ins->a, ins->ty, ins->line);
  sb_t value = {0};
  sb_add(&value, "(let ((tbl %s) (idx %s)) (concat", joined, idx);
  for (uint32_t i = ins->ty.lanes; i-- > 0;) {
    sb_add(&value, " ((_ extract 7 0) (bvlshr tbl (bvshl ((_ zero_extend %u) %s) %s)))", width - 8, lane(ins->ty, "idx", i),
           bv_lit(width, 3));
  }
  sb_add(&value, "))");
  emit_def(em, ins, sb_text(&value), fmt_text("(or%s %s)", sb_text(&poison), poi(em, ins->a)));
}

static void emit_cmp3(emit_t *em, const ins_t *ins) {
  uint32_t r = ins->ty.bits;
  const char *a = val(em, ins->a, ins->src_ty, ins->line);
  const char *b = val(em, ins->b, ins->src_ty, ins->line);
  emit_def(em, ins,
           fmt_text("(ite (%s %s %s) (bvnot %s) (ite (= %s %s) %s %s))", ins->cmp3_signed ? "bvslt" : "bvult", a, b,
                    bv_lit(r, 0), a, b, bv_lit(r, 0), bv_lit(r, 1)),
           fmt_text("(or %s %s)", poi(em, ins->a), poi(em, ins->b)));
}

/* A left fold over the lanes, lane 0 first, as PEquiv.Sem.red_lanes. Each step
   is let-bound so the min/max forms do not duplicate the accumulator. Any poison
   in the operand poisons the result. */
static void emit_reduce(emit_t *em, const ins_t *ins) {
  ty_t src = ins->src_ty;
  const char *a = val(em, ins->a, src, ins->line);
  sb_t value = {0};
  sb_add(&value, "(let ((r0 %s))", lane(src, a, 0));
  for (uint32_t i = 1; i < src.lanes; i++) {
    const char *acc = fmt_text("r%u", i - 1);
    const char *x = lane(src, a, i);
    const char *step = NULL;
    switch (ins->reduce_op) {
    case 0: step = fmt_text("(bvadd %s %s)", acc, x); break;
    case 1: step = fmt_text("(bvand %s %s)", acc, x); break;
    case 2: step = fmt_text("(bvor %s %s)", acc, x); break;
    case 3: step = fmt_text("(bvxor %s %s)", acc, x); break;
    case 4: step = fmt_text("(ite (bvult %s %s) %s %s)", acc, x, x, acc); break;
    case 5: step = fmt_text("(ite (bvult %s %s) %s %s)", x, acc, x, acc); break;
    case 6: step = fmt_text("(ite (bvslt %s %s) %s %s)", acc, x, x, acc); break;
    default: step = fmt_text("(ite (bvslt %s %s) %s %s)", x, acc, x, acc); break;
    }
    sb_add(&value, " (let ((r%u %s))", i, step);
  }
  sb_add(&value, " r%u", src.lanes - 1);
  for (uint32_t i = 0; i < src.lanes; i++) {
    sb_add(&value, ")");
  }
  emit_def(em, ins, sb_text(&value), poi(em, ins->a));
}

static const value_t *pointer_operand(const emit_t *em, const ins_t *ins) {
  const value_t *ptr = lookup(em, ins->a.ref, ins->line);
  if (ptr->ty.kind != TY_PTR) {
    unsupported(ins->line, "value '%s' has type %s but is used as ptr", ins->a.ref, ty_name(ptr->ty));
  }
  return ptr;
}

/* SMT-LIB's bvudiv/bvurem/bvsdiv/bvsrem truncate toward zero like LLVM. The undefined cases go
   into the side's undefined disjunction (whenever the block runs): a poison or zero divisor, and
   for the signed forms -1 with a poison or smallest dividend. exact makes a nonzero remainder
   poison. */
static void emit_div(emit_t *em, const ins_t *ins, const char *reach) {
  uint32_t n = ins->ty.bits;
  const char *x = val(em, ins->a, ins->ty, ins->line);
  const char *y = val(em, ins->b, ins->ty, ins->line);
  const char *zero = bv_lit(n, 0);
  const char *quot = fmt_text("(%s %s %s)", ins->div_signed ? "bvsdiv" : "bvudiv", x, y);
  const char *rem = fmt_text("(%s %s %s)", ins->div_signed ? "bvsrem" : "bvurem", x, y);
  sb_t undefined = {0};
  sb_add(&undefined, "(or %s (= %s %s)", poi(em, ins->b), y, zero);
  if (ins->div_signed) {
    const char *ones = fmt_text("(bvnot %s)", zero);
    const char *smin = fmt_text("(bvnot (bvlshr %s %s))", ones, bv_lit(n, 1));
    sb_add(&undefined, " (and (= %s %s) (or %s (= %s %s)))", y, ones, poi(em, ins->a), x, smin);
  }
  sb_add(&undefined, ")");
  sb_add(&em->undefined, " (and %s %s)", reach, sb_text(&undefined));
  const char *poison = ins->exact ? fmt_text("(or %s (not (= %s %s)))", poi(em, ins->a), rem, zero) : poi(em, ins->a);
  emit_def(em, ins, ins->div_rem ? rem : quot, poison);
}

static void emit_load(emit_t *em, const ins_t *ins, const char *reach) {
  const value_t *ptr = pointer_operand(em, ins);
  uint32_t size = ty_total_bits(ins->ty) / 8;
  if (ptr->ptr_offset + size > em->bytes || ptr->ptr_offset % (1ULL << ins->load_lg) != 0) {
    /* Reading outside the contract, or at an address the alignment rules out, is undefined
       whenever this block runs. */
    sb_add(&em->undefined, " %s", reach);
    emit_def(em, ins, fmt_text("(_ bv0 %u)", ty_total_bits(ins->ty)), "true");
    return;
  }
  sb_t value = {0};
  if (size > 1) {
    sb_add(&value, "(concat");
  }
  for (uint32_t i = size; i > 0; i--) {
    sb_add(&value, size > 1 ? " m%llu" : "m%llu", (unsigned long long)(ptr->ptr_offset + i - 1));
  }
  if (size > 1) {
    sb_add(&value, ")");
  }
  emit_def(em, ins, sb_text(&value), "false");
}

static const char *edge_name(const emit_t *em, const char *from, const char *to) {
  return fmt_text("|%s.edge.%s.%s|", em->side, from, to);
}

static void emit_phi(emit_t *em, const ins_t *ins, int block) {
  const fn_t *fn = em->fn;
  const char *label = fn->blocks[block].label;
  sb_t value = {0};
  sb_t poison = {0};
  int open = 0;
  int live = 0;
  for (int i = 0; i < ins->incoming_count; i++) {
    int pred = find_block(fn, ins->incoming_label[i], ins->line);
    const ins_t *term = terminator_of(fn, pred);
    if (!branches_to(term, label)) {
      unsupported(ins->line, "phi names '%%%s', which does not branch here", ins->incoming_label[i]);
    }
    if (!em->emitted[pred]) {
      continue; /* predecessor is unreachable from the entry block */
    }
    live++;
  }
  int seen = 0;
  for (int i = 0; i < ins->incoming_count; i++) {
    int pred = find_block(fn, ins->incoming_label[i], ins->line);
    if (!em->emitted[pred]) {
      continue;
    }
    const char *v = val(em, ins->incoming[i], ins->ty, ins->line);
    const char *p = poi(em, ins->incoming[i]);
    seen++;
    if (seen < live) {
      const char *edge = edge_name(em, fn->blocks[pred].label, label);
      sb_add(&value, "(ite %s %s ", edge, v);
      sb_add(&poison, "(ite %s %s ", edge, p);
      open++;
    } else {
      sb_add(&value, "%s", v);
      sb_add(&poison, "%s", p);
    }
  }
  if (live == 0) {
    unsupported(ins->line, "phi has no reachable predecessor");
  }
  for (int i = 0; i < open; i++) {
    sb_add(&value, ")");
    sb_add(&poison, ")");
  }
  emit_def(em, ins, sb_text(&value), sb_text(&poison));
}

/* One edge per distinct target: taken when the value matches one of that target's cases, or,
 * for the default target, when it matches no case at all. */
static void emit_switch(emit_t *em, const ins_t *ins, const char *label, const char *reach) {
  const char *v = val(em, ins->c, ins->cond_ty, ins->line);
  sb_add(&em->undefined, " (and %s %s)", reach, poi(em, ins->c));
  sb_t any_case = {0};
  sb_add(&any_case, "(or false");
  for (int i = 0; i < ins->case_count; i++) {
    for (int j = 0; j < i; j++) {
      if (strcmp(ins->case_value[i], ins->case_value[j]) == 0) {
        unsupported(ins->line, "duplicate switch case value");
      }
    }
    sb_add(&any_case, " (= %s %s)", v, ins->case_value[i]);
  }
  sb_add(&any_case, ")");
  for (int t = -1; t < ins->case_count; t++) {
    const char *target = t < 0 ? ins->target_true : ins->case_label[t];
    bool first_mention = t < 0 || strcmp(target, ins->target_true) != 0;
    for (int j = 0; j < t && first_mention; j++) {
      first_mention = strcmp(ins->case_label[j], target) != 0;
    }
    if (!first_mention) {
      continue;
    }
    sb_t taken = {0};
    sb_add(&taken, t < 0 ? "(or (not %s)" : "(or false", sb_text(&any_case));
    for (int i = 0; i < ins->case_count; i++) {
      if (strcmp(ins->case_label[i], target) == 0) {
        sb_add(&taken, " (= %s %s)", v, ins->case_value[i]);
      }
    }
    sb_add(em->out, "(define-fun %s () Bool (and %s %s)))\n", edge_name(em, label, target), reach, sb_text(&taken));
  }
}

static void emit_freeze(emit_t *em, const ins_t *ins) {
  if (ins->ty.kind == TY_VEC) {
    unsupported(ins->line, "freeze of a vector is not supported on the SMT path");
  }
  /* freeze turns poison into an arbitrary fixed value: a fresh unconstrained constant. */
  const char *x = val(em, ins->a, ins->ty, ins->line);
  sb_add(em->out, "(declare-const |%s.%s.frozen| (_ BitVec %u))\n", em->side, ins->dst, ty_total_bits(ins->ty));
  emit_def(em, ins, fmt_text("(ite %s |%s.%s.frozen| %s)", poi(em, ins->a), em->side, ins->dst, x), "false");
}

static void emit_terminator(emit_t *em, const ins_t *ins, int block, const char *reach) {
  const char *label = em->fn->blocks[block].label;
  if (ins->op == OP_SWITCH) {
    emit_switch(em, ins, label, reach);
    return;
  }
  if (ins->op == OP_RET) {
    const char *v = val(em, ins->a, ins->ty, ins->line);
    sb_add(&em->ret_value, "(ite %s %s ", reach, v);
    sb_add(&em->ret_poison, "(ite %s %s ", reach, poi(em, ins->a));
    em->ret_count++;
    return;
  }
  if (ins->op == OP_BR || strcmp(ins->target_true, ins->target_false) == 0) {
    sb_add(em->out, "(define-fun %s () Bool %s)\n", edge_name(em, label, ins->target_true), reach);
  }
  if (ins->op == OP_BR) {
    return;
  }
  ty_t bool_ty = {TY_INT, 1, 1, false};
  const char *c = val(em, ins->c, bool_ty, ins->line);
  sb_add(&em->undefined, " (and %s %s)", reach, poi(em, ins->c));
  if (strcmp(ins->target_true, ins->target_false) != 0) {
    sb_add(em->out, "(define-fun %s () Bool (and %s (= %s #b1)))\n", edge_name(em, label, ins->target_true), reach, c);
    sb_add(em->out, "(define-fun %s () Bool (and %s (= %s #b0)))\n", edge_name(em, label, ins->target_false), reach, c);
  }
}

static void emit_instr(emit_t *em, const ins_t *ins, int block, const char *reach);

static void emit_block(emit_t *em, int block, const int *order, int position) {
  const fn_t *fn = em->fn;
  const block_t *b = &fn->blocks[block];
  const char *reach = fmt_text("|%s.reach.%s|", em->side, b->label);
  sb_t reach_def = {0};
  sb_add(&reach_def, block == 0 ? "true" : "(or false");
  for (int k = 0; k < position && block != 0; k++) {
    const ins_t *term = terminator_of(fn, order[k]);
    if (branches_to(term, b->label)) {
      sb_add(&reach_def, " %s", edge_name(em, fn->blocks[order[k]].label, b->label));
    }
  }
  if (block != 0) {
    sb_add(&reach_def, ")");
  }
  sb_add(em->out, "(define-fun %s () Bool %s)\n", reach, sb_text(&reach_def));
  em->emitted[block] = true;
  for (int k = 0; k < b->count; k++) {
    const ins_t *ins = &fn->ins[b->first + k];
    opnd_t nd_ops[7];
    ty_t nd_tys[7];
    int nd_n = call_noundef_args(ins, nd_ops, nd_tys);
    for (int j = 0; j < nd_n; j++) {
      (void)val(em, nd_ops[j], nd_tys[j], ins->line);
      sb_add(&em->undefined, " (and %s %s)", reach, poi(em, nd_ops[j]));
    }
    if (!range_after_call(ins)) {
      emit_instr(em, ins, block, reach);
    } else {
      /* The call under a second name, then the result: poison outside the range. '#' cannot occur
         in an LLVM local name the parser accepts. */
      ins_t inner = *ins;
      inner.dst = fmt_text("%s#call", ins->dst);
      inner.result_range.present = false;
      emit_instr(em, &inner, block, reach);
      opnd_t ref = {0};
      ref.ref = inner.dst;
      const char *value = val(em, ref, ins->ty, ins->line);
      emit_def(em, ins, value, fmt_text("(or %s %s)", poi(em, ref), range_violation(ins->result_range, value)));
    }
    if (ins->result_noundef) {
      opnd_t rref = {0};
      rref.ref = ins->dst;
      sb_add(&em->undefined, " (and %s %s)", reach, poi(em, rref));
    }
  }
}

static void emit_fcmp(emit_t *em, const ins_t *ins) {
  const char *a = val(em, ins->a, ins->src_ty, ins->line);
  const char *b = val(em, ins->b, ins->src_ty, ins->line);
  const char *body = "false";
  bool need_keys = true;
  switch (ins->fpred) {
  case 0: body = "false"; need_keys = false; break;
  case 1: body = "(and (not _nan) (= _ka _kb))"; break;
  case 2: body = "(and (not _nan) (bvult _kb _ka))"; break;
  case 3: body = "(and (not _nan) (bvule _kb _ka))"; break;
  case 4: body = "(and (not _nan) (bvult _ka _kb))"; break;
  case 5: body = "(and (not _nan) (bvule _ka _kb))"; break;
  case 6: body = "(and (not _nan) (not (= _ka _kb)))"; break;
  case 7: body = "(not _nan)"; need_keys = false; break;
  case 8: body = "(or _nan (= _ka _kb))"; break;
  case 9: body = "(or _nan (bvult _kb _ka))"; break;
  case 10: body = "(or _nan (bvule _kb _ka))"; break;
  case 11: body = "(or _nan (bvult _ka _kb))"; break;
  case 12: body = "(or _nan (bvule _ka _kb))"; break;
  case 13: body = "(or _nan (not (= _ka _kb)))"; break;
  case 14: body = "_nan"; need_keys = false; break;
  case 15: body = "true"; need_keys = false; break;
  default: unsupported(ins->line, "internal: bad fcmp predicate");
  }
  const char *expr;
  if (ins->fpred == 0 || ins->fpred == 15) {
    expr = ins->fpred == 0 ? "#b0" : "#b1";
  } else if (!need_keys) {
    expr = fmt_text(
        "(let ((_a %s) (_b %s)) "
        "(let ((_nan (or (and (= ((_ extract 62 52) _a) #b11111111111) (not (= ((_ extract 51 0) _a) (_ bv0 52)))) "
        "(and (= ((_ extract 62 52) _b) #b11111111111) (not (= ((_ extract 51 0) _b) (_ bv0 52))))))) "
        "(ite %s #b1 #b0)))",
        a, b, body);
  } else {
    expr = fmt_text(
        "(let ((_a %s) (_b %s)) "
        "(let ((_nan (or (and (= ((_ extract 62 52) _a) #b11111111111) (not (= ((_ extract 51 0) _a) (_ bv0 52)))) "
        "(and (= ((_ extract 62 52) _b) #b11111111111) (not (= ((_ extract 51 0) _b) (_ bv0 52)))))) "
        "(_ka (ite (= ((_ extract 62 0) _a) (_ bv0 63)) #x8000000000000000 "
        "(ite (= ((_ extract 63 63) _a) #b1) (bvnot _a) (bvxor _a #x8000000000000000)))) "
        "(_kb (ite (= ((_ extract 62 0) _b) (_ bv0 63)) #x8000000000000000 "
        "(ite (= ((_ extract 63 63) _b) #b1) (bvnot _b) (bvxor _b #x8000000000000000))))) "
        "(ite %s #b1 #b0)))",
        a, b, body);
  }
  emit_def(em, ins, expr, fmt_text("(or %s %s)", poi(em, ins->a), poi(em, ins->b)));
}

static void emit_instr(emit_t *em, const ins_t *ins, int block, const char *reach) {
  {
    if (ins->op == OP_ICMP && ins->src_ty.kind == TY_PTR) {
      unsupported(ins->line, "icmp on pointers is only supported by the checked path (pequiv fstar)");
    }
    if (ins->op == OP_ALLOCA || ins->op == OP_STORE || ins->op == OP_LIFE || ins->slot1 != 0) {
      unsupported(ins->line, "local objects (alloca, store) are only supported by the checked path (pequiv fstar)");
    }
    switch (ins->op) {
    case OP_BITCAST:
      emit_def(em, ins, val(em, ins->a, ins->src_ty, ins->line), poi(em, ins->a));
      break;
    case OP_SELECT:
      emit_select(em, ins);
      break;
    case OP_LOAD:
      emit_load(em, ins, reach);
      break;
    case OP_GEP:
      if (ins->gep_var) {
        unsupported(ins->line, "a variable getelementptr index is only supported by the checked path (pequiv fstar)");
      }
      define_value(em, ins->dst, ins->ty, pointer_operand(em, ins)->ptr_offset + ins->gep_offset, ins->line);
      break;
    case OP_PHI:
      if (ins->ty.kind == TY_PTR) {
        unsupported(ins->line, "a phi of pointers is only supported by the checked path (pequiv fstar)");
      }
      emit_phi(em, ins, block);
      break;
    case OP_CTTZ:
      emit_cttz(em, ins);
      break;
    case OP_REDUCE:
      emit_reduce(em, ins);
      break;
    case OP_UN:
      emit_un(em, ins);
      break;
    case OP_FSH:
      emit_fsh(em, ins);
      break;
    case OP_CMP3:
      emit_cmp3(em, ins);
      break;
    case OP_CRC:
      unsupported(ins->line, "the CRC instructions are only supported by the checked path (pequiv fstar)");
      break;
    case OP_TBL:
      emit_tbl(em, ins);
      break;
    case OP_DIV:
      emit_div(em, ins, reach);
      break;
    case OP_FREEZE:
      emit_freeze(em, ins);
      break;
    case OP_FCMP:
      emit_fcmp(em, ins);
      break;
    case OP_OVF:
    case OP_EXTRACT:
    case OP_INSERTELEMENT:
    case OP_SHUFFLEVECTOR:
    case OP_PTESTZ:
    case OP_MEMSET:
      unsupported(ins->line, "internal: unlowered instruction");
      break;
    case OP_BR:
    case OP_CONDBR:
    case OP_SWITCH:
    case OP_RET:
      emit_terminator(em, ins, block, reach);
      break;
    default:
      emit_lanewise(em, ins);
      break;
    }
  }
}

static void emit_function(const fn_t *fn, const char *side, uint32_t bytes, sb_t *out) {
  emit_t em = {0};
  em.fn = fn;
  em.side = side;
  em.bytes = bytes;
  em.out = out;
  /* Each instruction defines at most two names (a call with a range also names the call). */
  em.values = arena_alloc(sizeof(value_t) * (size_t)(2 * fn->ins_count + fn->arg_count + 1));
  em.emitted = arena_alloc(sizeof(bool) * (size_t)fn->block_count);
  check_block_shape(fn);
  if (fn->blocks[0].count == 0) {
    unsupported(fn->line, "function has no instructions");
  }
  for (int i = 0; i < fn->arg_count; i++) {
    const arg_t *arg = &fn->args[i];
    define_value(&em, arg->name, arg->ty, 0, fn->line);
    if (arg->ty.kind == TY_INT) {
      sb_add(out, "(define-fun |%s.%s| () (_ BitVec %u) |arg.%d|)\n", side, arg->name, arg->ty.bits, i);
      sb_add(out, "(define-fun |%s.%s.p| () Bool false)\n", side, arg->name);
    }
  }
  dfs_t dfs = {fn, arena_alloc((size_t)fn->block_count), arena_alloc(sizeof(int) * (size_t)fn->block_count), 0};
  dfs_visit(&dfs, 0);
  int *order = arena_alloc(sizeof(int) * (size_t)dfs.count);
  for (int i = 0; i < dfs.count; i++) {
    order[i] = dfs.postorder[dfs.count - 1 - i];
  }
  for (int i = 0; i < dfs.count; i++) {
    emit_block(&em, order[i], order, i);
  }
  /* Control flow is acyclic and every block ends in ret or br, so exactly one ret is reached. */
  sb_add(&em.ret_value, "%s", bv_lit(fn->ret_ty.bits, 0));
  sb_add(&em.ret_poison, "true");
  for (int i = 0; i < em.ret_count; i++) {
    sb_add(&em.ret_value, ")");
    sb_add(&em.ret_poison, ")");
  }
  sb_add(out, "(define-fun |%s.ret| () (_ BitVec %u) %s)\n", side, fn->ret_ty.bits, sb_text(&em.ret_value));
  const char *ret = fmt_text("|%s.ret|", side);
  sb_add(out, "(define-fun |%s.undefined| () Bool (or %s%s%s%s))\n", side, sb_text(&em.ret_poison),
         fn->ret_range.present ? " " : "", fn->ret_range.present ? range_violation(fn->ret_range, ret) : "",
         sb_text(&em.undefined));
}

/* ---------- F* term output ----------
 *
 * `pequiv fstar` prints the parsed function as a term of type PEquiv.IR.func, so the F*
 * semantics and this translator can be run on the same input and compared. Registers are
 * numbered in order of definition (parameters first); blocks keep their order in the file.
 */

typedef struct {
  const fn_t *fn;
  const char **reg_name;
  int reg_count;
  sb_t *out;
} dump_t;

static int dump_reg(const dump_t *d, const char *name, int line) {
  for (int i = 0; i < d->reg_count; i++) {
    if (strcmp(d->reg_name[i], name) == 0) {
      return i;
    }
  }
  unsupported(line, "use of undefined value '%s'", name);
  return 0;
}

static const char *dump_ty(ty_t ty) {
  if (ty.kind == TY_PTR) {
    return "TPtr";
  }
  if (ty.kind == TY_VEC) {
    return fmt_text("(TVec %u %u)", ty.lanes, ty.bits);
  }
  return fmt_text("(TInt %u)", ty.bits);
}

static const char *dump_opnd(const dump_t *d, opnd_t opnd, ty_t ty, int line) {
  if (opnd.ref != NULL) {
    return fmt_text("(OReg %d)", dump_reg(d, opnd.ref, line));
  }
  if (ty.kind == TY_INT) {
    return fmt_text("(OInt %s)", u128_text(opnd.lane_value[0]));
  }
  sb_t sb = {0};
  sb_add(&sb, "(OVec [");
  for (uint32_t i = 0; i < opnd.lane_count; i++) {
    sb_add(&sb, i == 0 ? "%s" : "; %s", u128_text(opnd.lane_value[i]));
  }
  sb_add(&sb, "])");
  return sb_text(&sb);
}

static const char *dump_range(range_t range) {
  if (!range.present) {
    return "None";
  }
  return fmt_text("(Some (%s, %s))", u128_text(range.lo), u128_text(range.hi));
}

static const char *dump_flags(const ins_t *ins) {
  return fmt_text("({ nuw = %s; nsw = %s; exact = %s; disjoint = %s; nneg = %s; samesign = %s })",
                  ins->nuw ? "true" : "false", ins->nsw ? "true" : "false", ins->exact ? "true" : "false",
                  ins->disjoint ? "true" : "false", ins->nneg ? "true" : "false", ins->samesign ? "true" : "false");
}

static const char *dump_pred(const char *pred) {
  char *name = fmt_text("%s", pred);
  name[0] = (char)(name[0] - 'a' + 'A');
  return name;
}

/* A variable index scaled by an element of 2^k bytes becomes up to three steps on the register of
   the result: the index sign-extended to 64 bits (LLVM extends indices to the pointer width first),
   shifted left by k with the GEP's promises (inbounds and nusw: the multiplication does not wrap
   signed; nuw: not unsigned), then an i8 getelementptr by that offset. Writes the steps to `steps`
   and returns how many there are (1 when nothing is scaled). */
static int gep_steps(const ins_t *ins, ins_t steps[3]) {
  steps[0] = *ins;
  if (!(ins->op == OP_GEP && ins->gep_var && ins->gep_shift > 0)) {
    return 1;
  }
  ty_t i64 = {TY_INT, 1, 64, false};
  opnd_t self = {0};
  self.ref = ins->dst;
  int n = 0;
  opnd_t index = ins->b;
  if (ins->src_ty.bits != 64) {
    ins_t ext = {0};
    ext.op = OP_SEXT;
    ext.dst = ins->dst;
    ext.line = ins->line;
    ext.src_ty = ins->src_ty;
    ext.ty = i64;
    ext.a = ins->b;
    steps[n++] = ext;
    index = self;
  }
  u128 *amount = arena_alloc(sizeof(u128));
  *amount = ins->gep_shift;
  ins_t sh = {0};
  sh.op = OP_SHL;
  sh.dst = ins->dst;
  sh.line = ins->line;
  sh.ty = i64;
  sh.a = index;
  sh.b.lit = fmt_text("(_ bv%u 64)", ins->gep_shift);
  sh.b.lane_value = amount;
  sh.b.lane_count = 1;
  sh.nsw = ins->inbounds || ins->nusw;
  sh.nuw = ins->nuw;
  steps[n++] = sh;
  ins_t gep = *ins;
  gep.src_ty = i64;
  gep.b = self;
  steps[n++] = gep;
  return n;
}

static int out_chunks(uint32_t out_bytes, uint32_t offs[16], uint32_t szs[16]) {
  int n = 0;
  uint32_t off = 0;
  while (off < out_bytes) {
    uint32_t rem = out_bytes - off;
    uint32_t sz = rem >= 8 ? 8 : rem >= 4 ? 4 : rem >= 2 ? 2 : 1;
    offs[n] = off;
    szs[n] = sz;
    n++;
    off += sz;
  }
  return n;
}

static int out_cell_reg(const dump_t *d) {
  return d->reg_count + d->fn->ins_count;
}

static int slot_cell_reg(const dump_t *d, int slot1) {
  return slot1 < 0 ? out_cell_reg(d) : d->reg_count + slot1 - 1;
}

static void dump_body_instr(const dump_t *d, const ins_t *ins) {
  static const char *const binop[] = {"Add",  "Sub",  "Mul",  "And",     "Or",      "Xor",     "Shl",    "LShr",
                                      "AShr", "UMax", "UMin", "SMax",    "SMin",    "UAddSat", "USubSat", "SAddSat",
                                      "SSubSat"};
  int dst = ins->dst != NULL ? dump_reg(d, ins->dst, ins->line) : 0;
  ty_t ptr_ty = {TY_PTR, 1, 0, false};
  ty_t i64 = {TY_INT, 1, 64, false};
  int cell = slot_cell_reg(d, ins->slot1); /* the register of a local object's state */
  if (ins->op == OP_ALLOCA) {
    sb_add(d->out, "IAlloca %d %d %u %s", dst, cell, ins->alloca_size, ins->alloca_live ? "true" : "false");
    return;
  }
  if (ins->op == OP_LIFE) {
    sb_add(d->out, "ILife %d %s", cell, ins->life_start ? "true" : "false");
    return;
  }
  if (ins->op == OP_STORE) {
    sb_add(d->out, "IStore %d %s %s %s %u", cell, dump_ty(ins->ty), dump_opnd(d, ins->a, ins->ty, ins->line),
           dump_opnd(d, ins->b, i64, ins->line), ins->load_lg);
    return;
  }
  if (ins->op == OP_LOAD && ins->slot1 != 0) {
    sb_add(d->out, "ISlotLoad %d %d %s %s %u", dst, cell, dump_ty(ins->ty), dump_opnd(d, ins->a, i64, ins->line),
           ins->load_lg);
    return;
  }
  if (ins->op == OP_GEP && ins->slot1 != 0) {
    if (ins->gep_var) {
      sb_add(d->out, "ISlotGep %d %d %s %s %s %s %s", dst, cell, ins->inbounds ? "true" : "false",
             ins->nuw ? "true" : "false", dump_opnd(d, ins->a, i64, ins->line), dump_ty(ins->src_ty),
             dump_opnd(d, ins->b, ins->src_ty, ins->line));
    } else {
      sb_add(d->out, "ISlotGep %d %d %s %s %s (TInt 64) (OInt %llu)", dst, cell, ins->inbounds ? "true" : "false",
             ins->nuw ? "true" : "false", dump_opnd(d, ins->a, i64, ins->line), (unsigned long long)ins->gep_offset);
    }
    return;
  }
  switch (ins->op) {
  case OP_ICMP:
    sb_add(d->out, "ICmp %d %s %s %s %s %s", dst, dump_pred(ins->pred), dump_flags(ins), dump_ty(ins->src_ty),
           dump_opnd(d, ins->a, ins->src_ty, ins->line), dump_opnd(d, ins->b, ins->src_ty, ins->line));
    break;
  case OP_FCMP:
    sb_add(d->out, "IFCmp %d %s %s %s", dst, fpred_fstar[ins->fpred], dump_opnd(d, ins->a, ins->src_ty, ins->line),
           dump_opnd(d, ins->b, ins->src_ty, ins->line));
    break;
  case OP_ZEXT:
  case OP_SEXT:
  case OP_TRUNC:
    sb_add(d->out, "ICast %d %s %s %s %s %s", dst, ins->op == OP_ZEXT ? "ZExt" : ins->op == OP_SEXT ? "SExt" : "Trunc",
           dump_flags(ins), dump_ty(ins->src_ty), dump_opnd(d, ins->a, ins->src_ty, ins->line), dump_ty(ins->ty));
    break;
  case OP_BITCAST:
    sb_add(d->out, "IBitcast %d %s %s %s", dst, dump_ty(ins->src_ty), dump_opnd(d, ins->a, ins->src_ty, ins->line),
           dump_ty(ins->ty));
    break;
  case OP_SELECT:
    sb_add(d->out, "ISelect %d %s %s %s %s %s", dst, dump_ty(ins->cond_ty), dump_opnd(d, ins->c, ins->cond_ty, ins->line),
           dump_ty(ins->ty), dump_opnd(d, ins->a, ins->ty, ins->line), dump_opnd(d, ins->b, ins->ty, ins->line));
    break;
  case OP_LOAD:
    sb_add(d->out, "ILoad %d %s %s %u", dst, dump_ty(ins->ty), dump_opnd(d, ins->a, ptr_ty, ins->line), ins->load_lg);
    break;
  case OP_GEP:
    if (ins->gep_var) {
      sb_add(d->out, "IGepV %d %s %s %s %s %s", dst, ins->inbounds ? "true" : "false", ins->nuw ? "true" : "false",
             dump_opnd(d, ins->a, ptr_ty, ins->line), dump_ty(ins->src_ty), dump_opnd(d, ins->b, ins->src_ty, ins->line));
    } else {
      sb_add(d->out, "IGep %d %s %s %llu", dst, ins->inbounds ? "true" : "false", dump_opnd(d, ins->a, ptr_ty, ins->line),
             (unsigned long long)ins->gep_offset);
    }
    break;
  case OP_CTTZ:
    sb_add(d->out, "ICttz %d %s %s %s %s %s", dst, dump_ty(ins->ty), dump_opnd(d, ins->a, ins->ty, ins->line),
           ins->zero_is_poison ? "true" : "false", dump_range(ins->arg_range), dump_range(ins->result_range));
    break;
  case OP_REDUCE:
    sb_add(d->out, "IReduce %d %s %s %s", dst, reduce_fstar[ins->reduce_op], dump_ty(ins->src_ty),
           dump_opnd(d, ins->a, ins->src_ty, ins->line));
    break;
  case OP_FREEZE:
    sb_add(d->out, "IFreeze %d %s %s", dst, dump_ty(ins->ty), dump_opnd(d, ins->a, ins->ty, ins->line));
    break;
  case OP_UN:
    sb_add(d->out, "IUn %d %s %s %s", dst,
           ins->un_op == 0 ? "Bswap" : ins->un_op == 1 ? "Ctpop" : ins->zero_is_poison ? "(Abs true)" : "(Abs false)",
           dump_ty(ins->ty), dump_opnd(d, ins->a, ins->ty, ins->line));
    break;
  case OP_FSH:
    sb_add(d->out, "IFsh %d %s %s %s %s %s", dst, ins->fsh_left ? "true" : "false", dump_ty(ins->ty),
           dump_opnd(d, ins->a, ins->ty, ins->line), dump_opnd(d, ins->b, ins->ty, ins->line),
           dump_opnd(d, ins->c, ins->ty, ins->line));
    break;
  case OP_CMP3:
    sb_add(d->out, "ICmp3 %d %s %s %s %s %s", dst, ins->cmp3_signed ? "true" : "false", dump_ty(ins->src_ty),
           dump_opnd(d, ins->a, ins->src_ty, ins->line), dump_opnd(d, ins->b, ins->src_ty, ins->line),
           dump_ty(ins->ty));
    break;
  case OP_CRC:
    sb_add(d->out, "ICrc %d %u %s %s %s %s %u", dst, ins->crc_poly, dump_ty(ins->ty), dump_opnd(d, ins->a, ins->ty, ins->line),
           dump_ty(ins->src_ty), dump_opnd(d, ins->b, ins->src_ty, ins->line), ins->crc_fed);
    break;
  case OP_TBL: {
    ty_t vec16 = {TY_VEC, 16, 8, false};
    sb_add(d->out, "ITbl %d %s [", dst, dump_ty(ins->ty));
    for (int k = 0; k < ins->tbl_count; k++) {
      sb_add(d->out, "%s%s", k ? "; " : "", dump_opnd(d, ins->tbl[k], vec16, ins->line));
    }
    sb_add(d->out, "] %s", dump_opnd(d, ins->a, ins->ty, ins->line));
    break;
  }
  case OP_DIV:
    sb_add(d->out, "IDiv %d %s %s %s %s %s %s", dst, ins->div_signed ? "true" : "false", ins->div_rem ? "true" : "false",
           ins->exact ? "true" : "false", dump_ty(ins->ty), dump_opnd(d, ins->a, ins->ty, ins->line),
           dump_opnd(d, ins->b, ins->ty, ins->line));
    break;
  default:
    sb_add(d->out, "IBin %d %s %s %s %s %s", dst, binop[ins->op], dump_flags(ins), dump_ty(ins->ty),
           dump_opnd(d, ins->a, ins->ty, ins->line), dump_opnd(d, ins->b, ins->ty, ins->line));
    break;
  }
}

static void dump_terminator(const dump_t *d, const ins_t *ins) {
  const fn_t *fn = d->fn;
  ty_t bool_ty = {TY_INT, 1, 1, false};
  if (ins->op == OP_RET) {
    sb_add(d->out, "TRet %s %s", dump_ty(ins->ty), dump_opnd(d, ins->a, ins->ty, ins->line));
  } else if (ins->op == OP_BR) {
    sb_add(d->out, "TBr %d", find_block(fn, ins->target_true, ins->line));
  } else if (ins->op == OP_CONDBR) {
    sb_add(d->out, "TCondBr %s %d %d", dump_opnd(d, ins->c, bool_ty, ins->line),
           find_block(fn, ins->target_true, ins->line), find_block(fn, ins->target_false, ins->line));
  } else {
    sb_add(d->out, "TSwitch %u %s %d [", ins->cond_ty.bits, dump_opnd(d, ins->c, ins->cond_ty, ins->line),
           find_block(fn, ins->target_true, ins->line));
    for (int i = 0; i < ins->case_count; i++) {
      sb_add(d->out, "%s(%s, %d)", i == 0 ? "" : "; ", u128_text(ins->case_number[i]),
             find_block(fn, ins->case_label[i], ins->line));
    }
    sb_add(d->out, "]");
  }
}

static void dump_block(const dump_t *d, int block) {
  static const char *const no_flags =
      "({ nuw = false; nsw = false; exact = false; disjoint = false; nneg = false; samesign = false })";
  const fn_t *fn = d->fn;
  const block_t *b = &fn->blocks[block];
  int phi_count = 0;
  while (phi_count < b->count && fn->ins[b->first + phi_count].op == OP_PHI) {
    phi_count++;
  }
  sb_add(d->out, "  { phis = [");
  for (int k = 0; k < phi_count; k++) {
    const ins_t *ins = &fn->ins[b->first + k];
    sb_add(d->out, "%s\n      { phi_dst = %d; phi_ty = %s; phi_in = [", k == 0 ? "" : ";",
           dump_reg(d, ins->dst, ins->line), dump_ty(ins->ty));
    for (int i = 0; i < ins->incoming_count; i++) {
      sb_add(d->out, "%s(%d, %s)", i == 0 ? "" : "; ", find_block(fn, ins->incoming_label[i], ins->line),
             dump_opnd(d, ins->incoming[i], ins->ty, ins->line));
    }
    sb_add(d->out, "] }");
  }
  sb_add(d->out, "];\n    body = [");
  bool emitted = false;
  if (block == 0 && fn->out_bytes > 0) {
    int cell = out_cell_reg(d);
    sb_add(d->out, "\n      IAlloca %d %d %u true", fn->out_param, cell, fn->out_bytes);
    emitted = true;
    if (fn->out_init != OUT_INIT_POISON) {
      uint32_t offs[16], szs[16];
      int nchunks = out_chunks(fn->out_bytes, offs, szs);
      for (int c = 0; c < nchunks; c++) {
        if (fn->out_init == OUT_INIT_ZERO) {
          sb_add(d->out, ";\n      IStore %d (TInt %u) (OInt 0) (OInt %u) 0", cell, szs[c] * 8, offs[c]);
        } else {
          sb_add(d->out, ";\n      IStore %d (TInt %u) (OReg %d) (OInt %u) 0", cell, szs[c] * 8, fn->arg_count + c,
                 offs[c]);
        }
      }
    }
  }
  for (int k = phi_count; k + 1 < b->count; k++) {
    const ins_t *ins = &fn->ins[b->first + k];
    if (ins->op == OP_PHI) {
      unsupported(ins->line, "phi after a non-phi instruction");
    }
    ins_t steps[3];
    opnd_t nd_ops[7];
    ty_t nd_tys[7];
    int nd_n = call_noundef_args(ins, nd_ops, nd_tys);
    for (int j = 0; j < nd_n; j++) {
      sb_add(d->out, "%s\n      INoundef %s %s", emitted ? ";" : "", dump_ty(nd_tys[j]),
             dump_opnd(d, nd_ops[j], nd_tys[j], ins->line));
      emitted = true;
    }
    int count = gep_steps(ins, steps);
    for (int j = 0; j < count; j++) {
      sb_add(d->out, "%s\n      ", emitted ? ";" : "");
      dump_body_instr(d, &steps[j]);
      emitted = true;
    }
    if (range_after_call(ins)) {
      int dst = dump_reg(d, ins->dst, ins->line);
      sb_add(d->out, ";\n      IRange %d %s (OReg %d) %s", dst, dump_ty(ins->ty), dst, dump_range(ins->result_range));
      emitted = true;
    }
    if (ins->result_noundef) {
      int dst = dump_reg(d, ins->dst, ins->line);
      sb_add(d->out, ";\n      INoundef %s (OReg %d)", dump_ty(ins->ty), dst);
      emitted = true;
    }
  }
  const ins_t *term = &fn->ins[b->first + b->count - 1];
  int packed_reg = -1;
  uint32_t packed_bits = 0;
  if (fn->out_bytes > 0 && term->op == OP_RET) {
    int cell = out_cell_reg(d);
    int next_r = cell + 1;
    uint32_t offs[16], szs[16];
    int nchunks = out_chunks(fn->out_bytes, offs, szs);
    uint32_t ret_bits = fn->ret_void ? 0 : fn->ret_ty.bits;
    packed_bits = ret_bits + fn->out_bytes * 8;
    if (fn->ret_void && nchunks == 1) {
      int r = next_r++;
      sb_add(d->out, "%s\n      ISlotLoad %d %d (TInt %u) (OInt 0) 0", emitted ? ";" : "", r, cell, packed_bits);
      emitted = true;
      packed_reg = r;
    } else {
      int acc = -1;
      int start_c = 0;
      if (fn->ret_void) {
        int ld = next_r++;
        acc = next_r++;
        sb_add(d->out, "%s\n      ISlotLoad %d %d (TInt %u) (OInt 0) 0", emitted ? ";" : "", ld, cell, szs[0] * 8);
        sb_add(d->out, ";\n      ICast %d ZExt %s (TInt %u) (OReg %d) (TInt %u)", acc, no_flags, szs[0] * 8, ld,
               packed_bits);
        emitted = true;
        start_c = 1;
      } else {
        const char *ret_op = dump_opnd(d, term->a, term->ty, term->line);
        if (fn->ret_range.present) {
          int rv = next_r++;
          sb_add(d->out, "%s\n      IRange %d (TInt %u) %s %s", emitted ? ";" : "", rv, ret_bits, ret_op,
                 dump_range(fn->ret_range));
          emitted = true;
          ret_op = fmt_text("(OReg %d)", rv);
        }
        acc = next_r++;
        sb_add(d->out, "%s\n      ICast %d ZExt %s (TInt %u) %s (TInt %u)", emitted ? ";" : "", acc, no_flags,
               ret_bits, ret_op, packed_bits);
        emitted = true;
      }
      for (int c = start_c; c < nchunks; c++) {
        int ld = next_r++;
        int z = next_r++;
        int sh = next_r++;
        int nxt = next_r++;
        uint32_t shift = ret_bits + offs[c] * 8;
        sb_add(d->out, ";\n      ISlotLoad %d %d (TInt %u) (OInt %u) 0", ld, cell, szs[c] * 8, offs[c]);
        sb_add(d->out, ";\n      ICast %d ZExt %s (TInt %u) (OReg %d) (TInt %u)", z, no_flags, szs[c] * 8, ld,
               packed_bits);
        sb_add(d->out, ";\n      IBin %d Shl %s (TInt %u) (OReg %d) (OInt %u)", sh, no_flags, packed_bits, z, shift);
        sb_add(d->out, ";\n      IBin %d Or %s (TInt %u) (OReg %d) (OReg %d)", nxt, no_flags, packed_bits, acc, sh);
        acc = nxt;
      }
      packed_reg = acc;
    }
  }
  sb_add(d->out, "];\n    term = ");
  if (packed_reg >= 0) {
    sb_add(d->out, "TRet (TInt %u) (OReg %d)", packed_bits, packed_reg);
  } else {
    dump_terminator(d, term);
  }
  sb_add(d->out, " }");
}

static void dump_fstar(const fn_t *fn, sb_t *out) {
  uint32_t sym_offs[16], sym_szs[16];
  int sym_n = (fn->out_bytes > 0 && fn->out_init == OUT_INIT_SYMBOLIC) ? out_chunks(fn->out_bytes, sym_offs, sym_szs) : 0;
  dump_t d = {fn, arena_alloc(sizeof(char *) * (size_t)(fn->ins_count + fn->arg_count + sym_n + 1)), 0, out};
  check_block_shape(fn);
  for (int i = 0; i < fn->arg_count; i++) {
    d.reg_name[d.reg_count++] = fn->args[i].name;
  }
  for (int c = 0; c < sym_n; c++) {
    d.reg_name[d.reg_count++] = fmt_text("%%!out_init_%d", c);
  }
  for (int i = 0; i < fn->ins_count; i++) {
    if (fn->ins[i].dst != NULL) {
      d.reg_name[d.reg_count++] = fn->ins[i].dst;
    }
  }
  sb_add(out, "{ params = [");
  for (int i = 0; i < fn->arg_count; i++) {
    sb_add(out, "%s%s", i == 0 ? "" : "; ", dump_ty(fn->args[i].ty));
  }
  for (int c = 0; c < sym_n; c++) {
    sb_add(out, "%s(TInt %u)", (fn->arg_count + c) == 0 ? "" : "; ", sym_szs[c] * 8);
  }
  range_t no_range = {0};
  sb_add(out, "];\n  ret_range = %s;\n  blocks = [\n", dump_range(fn->out_bytes > 0 ? no_range : fn->ret_range));
  for (int block = 0; block < fn->block_count; block++) {
    dump_block(&d, block);
    sb_add(out, block + 1 < fn->block_count ? ";\n" : "\n");
  }
  sb_add(out, "  ] }\n");
}

/* ---------- number list output ----------
 *
 * `pequiv tokens` writes the same function as `pequiv fstar`, as the list of natural numbers that
 * PEquiv.Decode.func_of_tokens reads (see the layout there): a constructor is its index in
 * PEquiv.IR, a bool is 0 or 1, a list is its length then its elements. The checked path reads
 * this list, so the checker is compiled once; test/diff-fstar.py checks that both outputs denote
 * the same term.
 */

static void tok_ty(sb_t *out, ty_t ty) {
  if (ty.kind == TY_PTR) {
    sb_add(out, " 2");
  } else if (ty.kind == TY_VEC) {
    sb_add(out, " 1 %u %u", ty.lanes, ty.bits);
  } else {
    sb_add(out, " 0 %u", ty.bits);
  }
}

static void tok_bool(sb_t *out, bool b) { sb_add(out, b ? " 1" : " 0"); }

static void tok_opnd(const dump_t *d, opnd_t opnd, ty_t ty, int line) {
  if (opnd.ref != NULL) {
    sb_add(d->out, " 0 %d", dump_reg(d, opnd.ref, line));
  } else if (ty.kind == TY_INT) {
    sb_add(d->out, " 1 %s", u128_text(opnd.lane_value[0]));
  } else {
    sb_add(d->out, " 2 %u", opnd.lane_count);
    for (uint32_t i = 0; i < opnd.lane_count; i++) {
      sb_add(d->out, " %s", u128_text(opnd.lane_value[i]));
    }
  }
}

static void tok_range(sb_t *out, range_t range) {
  if (range.present) {
    sb_add(out, " 1 %s %s", u128_text(range.lo), u128_text(range.hi));
  } else {
    sb_add(out, " 0");
  }
}

static void tok_flags(sb_t *out, const ins_t *ins) {
  tok_bool(out, ins->nuw);
  tok_bool(out, ins->nsw);
  tok_bool(out, ins->exact);
  tok_bool(out, ins->disjoint);
  tok_bool(out, ins->nneg);
  tok_bool(out, ins->samesign);
}

static int tok_pred(const char *pred) {
  static const char *const preds[] = {"eq", "ne", "ugt", "uge", "ult", "ule", "sgt", "sge", "slt", "sle"};
  for (int i = 0; i < 10; i++) {
    if (strcmp(pred, preds[i]) == 0) {
      return i;
    }
  }
  fprintf(stderr, "unsupported: icmp predicate '%s'\n", pred);
  fail_exit();
  return 0;
}

static void tok_body_instr(const dump_t *d, const ins_t *ins) {
  sb_t *out = d->out;
  int dst = ins->dst != NULL ? dump_reg(d, ins->dst, ins->line) : 0;
  ty_t ptr_ty = {TY_PTR, 1, 0, false};
  ty_t i64 = {TY_INT, 1, 64, false};
  int cell = slot_cell_reg(d, ins->slot1); /* the register of a local object's state */
  if (ins->op == OP_ALLOCA) {
    sb_add(out, " 18 %d %d %u", dst, cell, ins->alloca_size);
    tok_bool(out, ins->alloca_live);
    return;
  }
  if (ins->op == OP_LIFE) {
    sb_add(out, " 19 %d", cell);
    tok_bool(out, ins->life_start);
    return;
  }
  if (ins->op == OP_STORE) {
    sb_add(out, " 22 %d", cell);
    tok_ty(out, ins->ty);
    tok_opnd(d, ins->a, ins->ty, ins->line);
    tok_opnd(d, ins->b, i64, ins->line);
    sb_add(out, " %u", ins->load_lg);
    return;
  }
  if (ins->op == OP_LOAD && ins->slot1 != 0) {
    sb_add(out, " 21 %d %d", dst, cell);
    tok_ty(out, ins->ty);
    tok_opnd(d, ins->a, i64, ins->line);
    sb_add(out, " %u", ins->load_lg);
    return;
  }
  if (ins->op == OP_GEP && ins->slot1 != 0) {
    sb_add(out, " 20 %d %d", dst, cell);
    tok_bool(out, ins->inbounds);
    tok_bool(out, ins->nuw);
    tok_opnd(d, ins->a, i64, ins->line);
    if (ins->gep_var) {
      tok_ty(out, ins->src_ty);
      tok_opnd(d, ins->b, ins->src_ty, ins->line);
    } else {
      tok_ty(out, i64);
      sb_add(out, " 1 %llu", (unsigned long long)ins->gep_offset);
    }
    return;
  }
  switch (ins->op) {
  case OP_ICMP:
    sb_add(out, " 1 %d %d", dst, tok_pred(ins->pred));
    tok_flags(out, ins);
    tok_ty(out, ins->src_ty);
    tok_opnd(d, ins->a, ins->src_ty, ins->line);
    tok_opnd(d, ins->b, ins->src_ty, ins->line);
    break;
  case OP_FCMP:
    sb_add(out, " 24 %d %d", dst, ins->fpred);
    tok_opnd(d, ins->a, ins->src_ty, ins->line);
    tok_opnd(d, ins->b, ins->src_ty, ins->line);
    break;
  case OP_ZEXT:
  case OP_SEXT:
  case OP_TRUNC:
    sb_add(out, " 2 %d %d", dst, ins->op == OP_ZEXT ? 0 : ins->op == OP_SEXT ? 1 : 2);
    tok_flags(out, ins);
    tok_ty(out, ins->src_ty);
    tok_opnd(d, ins->a, ins->src_ty, ins->line);
    tok_ty(out, ins->ty);
    break;
  case OP_BITCAST:
    sb_add(out, " 3 %d", dst);
    tok_ty(out, ins->src_ty);
    tok_opnd(d, ins->a, ins->src_ty, ins->line);
    tok_ty(out, ins->ty);
    break;
  case OP_SELECT:
    sb_add(out, " 4 %d", dst);
    tok_ty(out, ins->cond_ty);
    tok_opnd(d, ins->c, ins->cond_ty, ins->line);
    tok_ty(out, ins->ty);
    tok_opnd(d, ins->a, ins->ty, ins->line);
    tok_opnd(d, ins->b, ins->ty, ins->line);
    break;
  case OP_LOAD:
    sb_add(out, " 5 %d", dst);
    tok_ty(out, ins->ty);
    tok_opnd(d, ins->a, ptr_ty, ins->line);
    sb_add(out, " %u", ins->load_lg);
    break;
  case OP_GEP:
    if (ins->gep_var) {
      sb_add(out, " 7 %d", dst);
      tok_bool(out, ins->inbounds);
      tok_bool(out, ins->nuw);
      tok_opnd(d, ins->a, ptr_ty, ins->line);
      tok_ty(out, ins->src_ty);
      tok_opnd(d, ins->b, ins->src_ty, ins->line);
    } else {
      sb_add(out, " 6 %d", dst);
      tok_bool(out, ins->inbounds);
      tok_opnd(d, ins->a, ptr_ty, ins->line);
      sb_add(out, " %llu", (unsigned long long)ins->gep_offset);
    }
    break;
  case OP_CTTZ:
    sb_add(out, " 8 %d", dst);
    tok_ty(out, ins->ty);
    tok_opnd(d, ins->a, ins->ty, ins->line);
    tok_bool(out, ins->zero_is_poison);
    tok_range(out, ins->arg_range);
    tok_range(out, ins->result_range);
    break;
  case OP_FREEZE:
    sb_add(out, " 9 %d", dst);
    tok_ty(out, ins->ty);
    tok_opnd(d, ins->a, ins->ty, ins->line);
    break;
  case OP_REDUCE:
    sb_add(out, " 10 %d %d", dst, (int)ins->reduce_op);
    tok_ty(out, ins->src_ty);
    tok_opnd(d, ins->a, ins->src_ty, ins->line);
    break;
  case OP_UN:
    sb_add(out, " 11 %d", dst);
    if (ins->un_op == 0 || ins->un_op == 1) {
      sb_add(out, " %d", ins->un_op);
    } else {
      sb_add(out, " 2");
      tok_bool(out, ins->zero_is_poison);
    }
    tok_ty(out, ins->ty);
    tok_opnd(d, ins->a, ins->ty, ins->line);
    break;
  case OP_FSH:
    sb_add(out, " 12 %d", dst);
    tok_bool(out, ins->fsh_left);
    tok_ty(out, ins->ty);
    tok_opnd(d, ins->a, ins->ty, ins->line);
    tok_opnd(d, ins->b, ins->ty, ins->line);
    tok_opnd(d, ins->c, ins->ty, ins->line);
    break;
  case OP_CMP3:
    sb_add(out, " 13 %d", dst);
    tok_bool(out, ins->cmp3_signed);
    tok_ty(out, ins->src_ty);
    tok_opnd(d, ins->a, ins->src_ty, ins->line);
    tok_opnd(d, ins->b, ins->src_ty, ins->line);
    tok_ty(out, ins->ty);
    break;
  case OP_CRC:
    sb_add(out, " 14 %d %u", dst, ins->crc_poly);
    tok_ty(out, ins->ty);
    tok_opnd(d, ins->a, ins->ty, ins->line);
    tok_ty(out, ins->src_ty);
    tok_opnd(d, ins->b, ins->src_ty, ins->line);
    sb_add(out, " %u", ins->crc_fed);
    break;
  case OP_TBL: {
    ty_t vec16 = {TY_VEC, 16, 8, false};
    sb_add(out, " 17 %d", dst);
    tok_ty(out, ins->ty);
    sb_add(out, " %d", ins->tbl_count);
    for (int k = 0; k < ins->tbl_count; k++) {
      tok_opnd(d, ins->tbl[k], vec16, ins->line);
    }
    tok_opnd(d, ins->a, ins->ty, ins->line);
    break;
  }
  case OP_DIV:
    sb_add(out, " 15 %d", dst);
    tok_bool(out, ins->div_signed);
    tok_bool(out, ins->div_rem);
    tok_bool(out, ins->exact);
    tok_ty(out, ins->ty);
    tok_opnd(d, ins->a, ins->ty, ins->line);
    tok_opnd(d, ins->b, ins->ty, ins->line);
    break;
  default:
    /* The binary operations are numbered as in PEquiv.IR.binop (the binop table of dump_body_instr). */
    sb_add(out, " 0 %d %d", dst, (int)ins->op);
    tok_flags(out, ins);
    tok_ty(out, ins->ty);
    tok_opnd(d, ins->a, ins->ty, ins->line);
    tok_opnd(d, ins->b, ins->ty, ins->line);
    break;
  }
}

static void tok_terminator(const dump_t *d, const ins_t *ins) {
  const fn_t *fn = d->fn;
  ty_t bool_ty = {TY_INT, 1, 1, false};
  if (ins->op == OP_RET) {
    sb_add(d->out, " 0");
    tok_ty(d->out, ins->ty);
    tok_opnd(d, ins->a, ins->ty, ins->line);
  } else if (ins->op == OP_BR) {
    sb_add(d->out, " 1 %d", find_block(fn, ins->target_true, ins->line));
  } else if (ins->op == OP_CONDBR) {
    sb_add(d->out, " 2");
    tok_opnd(d, ins->c, bool_ty, ins->line);
    sb_add(d->out, " %d %d", find_block(fn, ins->target_true, ins->line), find_block(fn, ins->target_false, ins->line));
  } else {
    sb_add(d->out, " 3 %u", ins->cond_ty.bits);
    tok_opnd(d, ins->c, ins->cond_ty, ins->line);
    sb_add(d->out, " %d %d", find_block(fn, ins->target_true, ins->line), ins->case_count);
    for (int i = 0; i < ins->case_count; i++) {
      sb_add(d->out, " %s %d", u128_text(ins->case_number[i]), find_block(fn, ins->case_label[i], ins->line));
    }
  }
}

static void tok_block(const dump_t *d, int block) {
  const fn_t *fn = d->fn;
  const block_t *b = &fn->blocks[block];
  int phi_count = 0;
  while (phi_count < b->count && fn->ins[b->first + phi_count].op == OP_PHI) {
    phi_count++;
  }
  sb_add(d->out, "\n %d", phi_count);
  for (int k = 0; k < phi_count; k++) {
    const ins_t *ins = &fn->ins[b->first + k];
    sb_add(d->out, " %d", dump_reg(d, ins->dst, ins->line));
    tok_ty(d->out, ins->ty);
    sb_add(d->out, " %d", ins->incoming_count);
    for (int i = 0; i < ins->incoming_count; i++) {
      sb_add(d->out, " %d", find_block(fn, ins->incoming_label[i], ins->line));
      tok_opnd(d, ins->incoming[i], ins->ty, ins->line);
    }
  }
  int body = 0;
  uint32_t out_offs[16], out_szs[16];
  int out_nchunks = fn->out_bytes > 0 ? out_chunks(fn->out_bytes, out_offs, out_szs) : 0;
  if (block == 0 && fn->out_bytes > 0) {
    body += 1 + (fn->out_init != OUT_INIT_POISON ? out_nchunks : 0);
  }
  for (int k = phi_count; k + 1 < b->count; k++) {
    const ins_t *ins = &fn->ins[b->first + k];
    ins_t steps[3];
    opnd_t nd_ops[7];
    ty_t nd_tys[7];
    body += call_noundef_args(ins, nd_ops, nd_tys) + gep_steps(ins, steps) + (range_after_call(ins) ? 1 : 0) +
            (ins->result_noundef ? 1 : 0);
  }
  const ins_t *term = &fn->ins[b->first + b->count - 1];
  if (fn->out_bytes > 0 && term->op == OP_RET) {
    if (fn->ret_void) {
      body += out_nchunks == 1 ? 1 : 2 + 4 * (out_nchunks - 1);
    } else {
      body += (fn->ret_range.present ? 1 : 0) + 1 + 4 * out_nchunks;
    }
  }
  sb_add(d->out, " %d", body);
  if (block == 0 && fn->out_bytes > 0) {
    int cell = out_cell_reg(d);
    sb_add(d->out, " 18 %d %d %u 1", fn->out_param, cell, fn->out_bytes);
    if (fn->out_init != OUT_INIT_POISON) {
      for (int c = 0; c < out_nchunks; c++) {
        if (fn->out_init == OUT_INIT_ZERO) {
          sb_add(d->out, " 22 %d 0 %u 1 0 1 %u 0", cell, out_szs[c] * 8, out_offs[c]);
        } else {
          sb_add(d->out, " 22 %d 0 %u 0 %d 1 %u 0", cell, out_szs[c] * 8, fn->arg_count + c, out_offs[c]);
        }
      }
    }
  }
  for (int k = phi_count; k + 1 < b->count; k++) {
    const ins_t *ins = &fn->ins[b->first + k];
    if (ins->op == OP_PHI) {
      unsupported(ins->line, "phi after a non-phi instruction");
    }
    opnd_t nd_ops[7];
    ty_t nd_tys[7];
    int nd_n = call_noundef_args(ins, nd_ops, nd_tys);
    for (int j = 0; j < nd_n; j++) {
      sb_add(d->out, " 23 0");
      tok_ty(d->out, nd_tys[j]);
      tok_opnd(d, nd_ops[j], nd_tys[j], ins->line);
    }
    ins_t steps[3];
    int count = gep_steps(ins, steps);
    for (int j = 0; j < count; j++) {
      tok_body_instr(d, &steps[j]);
    }
    if (range_after_call(ins)) {
      int dst = dump_reg(d, ins->dst, ins->line);
      sb_add(d->out, " 16 %d", dst);
      tok_ty(d->out, ins->ty);
      sb_add(d->out, " 0 %d", dst);
      tok_range(d->out, ins->result_range);
    }
    if (ins->result_noundef) {
      int dst = dump_reg(d, ins->dst, ins->line);
      sb_add(d->out, " 23 0");
      tok_ty(d->out, ins->ty);
      sb_add(d->out, " 0 %d", dst);
    }
  }
  if (fn->out_bytes > 0 && term->op == OP_RET) {
    int cell = out_cell_reg(d);
    int next_r = cell + 1;
    uint32_t ret_bits = fn->ret_void ? 0 : fn->ret_ty.bits;
    uint32_t packed_bits = ret_bits + fn->out_bytes * 8;
    int packed_reg = -1;
    if (fn->ret_void && out_nchunks == 1) {
      int r = next_r++;
      sb_add(d->out, " 21 %d %d 0 %u 1 0 0", r, cell, packed_bits);
      packed_reg = r;
    } else {
      int acc = -1;
      int start_c = 0;
      if (fn->ret_void) {
        int ld = next_r++;
        acc = next_r++;
        sb_add(d->out, " 21 %d %d 0 %u 1 0 0", ld, cell, out_szs[0] * 8);
        sb_add(d->out, " 2 %d 0 0 0 0 0 0 0 0 %u 0 %d 0 %u", acc, out_szs[0] * 8, ld, packed_bits);
        start_c = 1;
      } else {
        int rv = -1;
        if (fn->ret_range.present) {
          rv = next_r++;
          sb_add(d->out, " 16 %d 0 %u", rv, ret_bits);
          tok_opnd(d, term->a, term->ty, term->line);
          tok_range(d->out, fn->ret_range);
        }
        acc = next_r++;
        sb_add(d->out, " 2 %d 0 0 0 0 0 0 0 0 %u", acc, ret_bits);
        if (rv >= 0) {
          sb_add(d->out, " 0 %d", rv);
        } else {
          tok_opnd(d, term->a, term->ty, term->line);
        }
        sb_add(d->out, " 0 %u", packed_bits);
      }
      for (int c = start_c; c < out_nchunks; c++) {
        int ld = next_r++;
        int z = next_r++;
        int sh = next_r++;
        int nxt = next_r++;
        uint32_t shift = ret_bits + out_offs[c] * 8;
        sb_add(d->out, " 21 %d %d 0 %u 1 %u 0", ld, cell, out_szs[c] * 8, out_offs[c]);
        sb_add(d->out, " 2 %d 0 0 0 0 0 0 0 0 %u 0 %d 0 %u", z, out_szs[c] * 8, ld, packed_bits);
        sb_add(d->out, " 0 %d 6 0 0 0 0 0 0 0 %u 0 %d 1 %u", sh, packed_bits, z, shift);
        sb_add(d->out, " 0 %d 4 0 0 0 0 0 0 0 %u 0 %d 0 %d", nxt, packed_bits, acc, sh);
        acc = nxt;
      }
      packed_reg = acc;
    }
    sb_add(d->out, " 0 0 %u 0 %d", packed_bits, packed_reg);
  } else {
    tok_terminator(d, term);
  }
}

static void dump_tokens(const fn_t *fn, sb_t *out) {
  uint32_t sym_offs[16], sym_szs[16];
  int sym_n = (fn->out_bytes > 0 && fn->out_init == OUT_INIT_SYMBOLIC) ? out_chunks(fn->out_bytes, sym_offs, sym_szs) : 0;
  dump_t d = {fn, arena_alloc(sizeof(char *) * (size_t)(fn->ins_count + fn->arg_count + sym_n + 1)), 0, out};
  check_block_shape(fn);
  for (int i = 0; i < fn->arg_count; i++) {
    d.reg_name[d.reg_count++] = fn->args[i].name;
  }
  for (int c = 0; c < sym_n; c++) {
    d.reg_name[d.reg_count++] = fmt_text("%%!out_init_%d", c);
  }
  for (int i = 0; i < fn->ins_count; i++) {
    if (fn->ins[i].dst != NULL) {
      d.reg_name[d.reg_count++] = fn->ins[i].dst;
    }
  }
  sb_add(out, "%d", fn->arg_count + sym_n);
  for (int i = 0; i < fn->arg_count; i++) {
    tok_ty(out, fn->args[i].ty);
  }
  for (int c = 0; c < sym_n; c++) {
    sb_add(out, " 0 %u", sym_szs[c] * 8);
  }
  range_t no_range = {0};
  tok_range(out, fn->out_bytes > 0 ? no_range : fn->ret_range);
  sb_add(out, " %d", fn->block_count);
  for (int block = 0; block < fn->block_count; block++) {
    tok_block(&d, block);
  }
  sb_add(out, "\n");
}

/* ---------- driver ---------- */

static void check_signatures(const fn_t *a, const fn_t *b) {
  bool same = ty_eq(a->ret_ty, b->ret_ty) && a->arg_count == b->arg_count;
  int pointers = 0;
  for (int i = 0; same && i < a->arg_count; i++) {
    same = ty_eq(a->args[i].ty, b->args[i].ty);
    pointers += a->args[i].ty.kind == TY_PTR ? 1 : 0;
  }
  if (!same) {
    fprintf(stderr, "unsupported: signature of '%s' and '%s' differ\n", a->name, b->name);
    fail_exit();
  }
  if (pointers != 1) {
    fprintf(stderr, "unsupported: functions must take exactly one pointer parameter, found %d\n", pointers);
    fail_exit();
  }
}

static void emit_query(sb_t *out, const char *title, const char *assertion, bool want_model, const fn_t *fn,
                       uint32_t bytes) {
  sb_add(out, "(push)\n(echo \"query: %s\")\n(assert %s)\n(check-sat)\n", title, assertion);
  if (want_model) {
    sb_add(out, "(get-value (");
    for (uint32_t i = 0; i < bytes; i++) {
      sb_add(out, "m%u ", i);
    }
    for (int i = 0; i < fn->arg_count; i++) {
      if (fn->args[i].ty.kind == TY_INT) {
        sb_add(out, "|arg.%d| ", i);
      }
    }
    sb_add(out, "|A.ret| |B.ret|))\n");
  }
  sb_add(out, "(pop)\n");
}

static bool is_function_name(const char *name) {
  for (const char *p = name; *p != '\0'; p++) {
    if (!is_word_char(*p)) {
      return false;
    }
  }
  return true;
}

static int write_out(sb_t *out) {
  bool ok = fwrite(sb_text(out), 1, out->len, stdout) == out->len && fflush(stdout) == 0;
  arena_release();
  if (!ok) {
    fprintf(stderr, "unsupported: cannot write output\n");
    return 2;
  }
  return 0;
}

static void dump_sig(const fn_t *fn, sb_t *out) {
  sb_add(out, "%s (", fn->ret_void ? "void" : ty_name(fn->ret_ty));
  for (int i = 0; i < fn->arg_count; i++) {
    sb_add(out, "%s%s", i == 0 ? "" : ", ", ty_name(fn->args[i].ty));
  }
  sb_add(out, ")\n");
}

static int usage(void) {
  fprintf(stderr, "usage: pequiv emit --a FILE FUNCTION --b FILE FUNCTION --bytes N [--only 1|2|3]\n"
                  "  Writes an SMT-LIB2 script to stdout. Query 1: A undefined. Query 2: B undefined.\n"
                  "  Query 3: return values differ. Equal means all three are unsat.\n"
                  "  --only K emits query K alone and asks the solver for the witness.\n"
                  "       pequiv fstar --fn FILE FUNCTION [--out-param K --out-bytes M [--out-init poison|zero|symbolic]]\n"
                  "  Writes the function as an F* term of type PEquiv.IR.func to stdout.\n"
                  "  (--out-param models a disjoint, 16-byte-aligned writable output buffer of M bytes;\n"
                  "   --out-init poison requires all M bytes written; zero assumes 0; symbolic quantifies over all initial bytes.)\n"
                  "       pequiv tokens --fn FILE FUNCTION [--out-param K --out-bytes M [--out-init poison|zero|symbolic]]\n"
                  "  Writes the same function as the number list PEquiv.Decode.func_of_tokens reads.\n"
                  "       pequiv sig --fn FILE FUNCTION [--out-param K --out-bytes M [--out-init poison|zero|symbolic]]\n"
                  "  Writes the canonical IR type signature (distinguishing double from i64 and void).\n");
  return 2;
}

static uint32_t parse_cli_number(const char *text, uint32_t lo, uint32_t hi, const char *what) {
  if (!all_digits(text) || strlen(text) > 9 || strtoul(text, NULL, 10) < lo || strtoul(text, NULL, 10) > hi) {
    fprintf(stderr, "unsupported: --%s must be a number in %u..%u\n", what, lo, hi);
    fail_exit();
  }
  return (uint32_t)strtoul(text, NULL, 10);
}

#ifndef PEQUIV_FUZZ
int main(int argc, char **argv) {
  if (argc == 2 && (strcmp(argv[1], "--version") == 0 || strcmp(argv[1], "-V") == 0)) {
    printf("pequiv %s\n", PEQUIV_VERSION);
    return 0;
  }
  if (argc == 3 && strcmp(argv[1], "capabilities") == 0 && strcmp(argv[2], "--json") == 0) {
    printf("{\n"
           "  \"schema\": \"pequiv-capabilities-v1\",\n"
           "  \"version\": \"%s\",\n"
           "  \"bundle_schema\": \"pequiv-bundle-v1\",\n"
           "  \"max_align_bytes\": 16,\n"
           "  \"max_input_pointers\": 1,\n"
           "  \"max_scalar_arg_bits\": 64,\n"
           "  \"footprint_modes\": [\"none\", \"lhs-implied\", \"window\"],\n"
           "  \"requires_no_strict_aliasing\": true\n"
           "}\n",
           PEQUIV_VERSION);
    return 0;
  }
  const char *file_a = NULL, *name_a = NULL, *file_b = NULL, *name_b = NULL;
  uint32_t bytes = 0;
  uint32_t only = 0;
  if (argc >= 5 && (strcmp(argv[1], "fstar") == 0 || strcmp(argv[1], "tokens") == 0 || strcmp(argv[1], "sig") == 0)) {
    int mode = strcmp(argv[1], "tokens") == 0 ? 1 : strcmp(argv[1], "sig") == 0 ? 2 : 0;
    const char *fn_file = NULL, *fn_name = NULL;
    g_out_cfg = (out_cfg_t){-1, 0, OUT_INIT_POISON};
    bool saw_out_init = false;
    for (int i = 2; i < argc; i++) {
      if (strcmp(argv[i], "--fn") == 0 && i + 2 < argc) {
        if (fn_file != NULL) {
          fprintf(stderr, "unsupported: duplicate --fn option\n");
          return 2;
        }
        fn_file = argv[i + 1];
        fn_name = argv[i + 2];
        i += 2;
      } else if (strcmp(argv[i], "--out-param") == 0 && i + 1 < argc) {
        g_out_cfg.param = (int)parse_cli_number(argv[++i], 0, MAX_ARGS - 1, "out-param");
      } else if (strcmp(argv[i], "--out-bytes") == 0 && i + 1 < argc) {
        g_out_cfg.bytes = parse_cli_number(argv[++i], 1, MAX_OUT_BYTES, "out-bytes");
      } else if (strcmp(argv[i], "--out-init") == 0 && i + 1 < argc) {
        const char *imode = argv[++i];
        if (strcmp(imode, "poison") == 0) {
          g_out_cfg.init = OUT_INIT_POISON;
        } else if (strcmp(imode, "zero") == 0) {
          g_out_cfg.init = OUT_INIT_ZERO;
        } else if (strcmp(imode, "symbolic") == 0) {
          g_out_cfg.init = OUT_INIT_SYMBOLIC;
        } else {
          fprintf(stderr, "unsupported: --out-init must be 'poison', 'zero', or 'symbolic'\n");
          return 2;
        }
        saw_out_init = true;
      } else {
        return usage();
      }
    }
    if (fn_file == NULL || fn_name == NULL || !is_function_name(fn_name)) {
      return usage();
    }
    if ((g_out_cfg.param >= 0) != (g_out_cfg.bytes > 0) || (saw_out_init && g_out_cfg.bytes == 0)) {
      fprintf(stderr, "unsupported: --out-param and --out-bytes must be given together\n");
      return 2;
    }
    sb_t out = {0};
    const fn_t *fn = parse_module(fn_file, fn_name);
    if (mode == 1) {
      dump_tokens(fn, &out);
    } else if (mode == 2) {
      dump_sig(fn, &out);
    } else {
      dump_fstar(fn, &out);
    }
    return write_out(&out);
  }
  if (argc >= 2 && strcmp(argv[1], "pair-tokens") == 0) {
    const char *pa = NULL, *na = NULL, *pb = NULL, *nb = NULL, *oa = NULL, *ob = NULL;
    g_out_cfg = (out_cfg_t){-1, 0, OUT_INIT_POISON};
    bool saw_out_init = false;
    for (int i = 2; i < argc; i++) {
      if (strcmp(argv[i], "--a") == 0 && i + 2 < argc) {
        pa = argv[i + 1]; na = argv[i + 2]; i += 2;
      } else if (strcmp(argv[i], "--b") == 0 && i + 2 < argc) {
        pb = argv[i + 1]; nb = argv[i + 2]; i += 2;
      } else if (strcmp(argv[i], "--out-a") == 0 && i + 1 < argc) {
        oa = argv[++i];
      } else if (strcmp(argv[i], "--out-b") == 0 && i + 1 < argc) {
        ob = argv[++i];
      } else if (strcmp(argv[i], "--out-param") == 0 && i + 1 < argc) {
        g_out_cfg.param = (int)parse_cli_number(argv[++i], 0, MAX_ARGS - 1, "out-param");
      } else if (strcmp(argv[i], "--out-bytes") == 0 && i + 1 < argc) {
        g_out_cfg.bytes = parse_cli_number(argv[++i], 1, MAX_OUT_BYTES, "out-bytes");
      } else if (strcmp(argv[i], "--out-init") == 0 && i + 1 < argc) {
        const char *imode = argv[++i];
        if (strcmp(imode, "poison") == 0) g_out_cfg.init = OUT_INIT_POISON;
        else if (strcmp(imode, "zero") == 0) g_out_cfg.init = OUT_INIT_ZERO;
        else if (strcmp(imode, "symbolic") == 0) g_out_cfg.init = OUT_INIT_SYMBOLIC;
        else { fprintf(stderr, "unsupported: --out-init must be 'poison', 'zero', or 'symbolic'\n"); return 2; }
        saw_out_init = true;
      } else {
        return usage();
      }
    }
    if (pa == NULL || na == NULL || pb == NULL || nb == NULL || oa == NULL || ob == NULL ||
        !is_function_name(na) || !is_function_name(nb)) {
      return usage();
    }
    if ((g_out_cfg.param >= 0) != (g_out_cfg.bytes > 0) || (saw_out_init && g_out_cfg.bytes == 0)) {
      fprintf(stderr, "unsupported: --out-param and --out-bytes must be given together\n");
      return 2;
    }
    const fn_t *fa = parse_module(pa, na);
    sb_t tok_a = {0}, sig_a = {0};
    dump_tokens(fa, &tok_a);
    dump_sig(fa, &sig_a);
    const fn_t *fb = parse_module(pb, nb);
    sb_t tok_b = {0}, sig_b = {0};
    dump_tokens(fb, &tok_b);
    dump_sig(fb, &sig_b);
    if (sig_a.len != sig_b.len || memcmp(sig_a.text, sig_b.text, sig_a.len) != 0) {
      size_t la = sig_a.len, lb = sig_b.len;
      while (la > 0 && sig_a.text[la - 1] == '\n') la--;
      while (lb > 0 && sig_b.text[lb - 1] == '\n') lb--;
      fprintf(stderr, "signature mismatch: %.*s vs %.*s\n", (int)la, sig_a.text, (int)lb, sig_b.text);
      return 3;
    }
    FILE *fa_out = fopen(oa, "wb");
    if (fa_out == NULL || (tok_a.len > 0 && fwrite(tok_a.text, 1, tok_a.len, fa_out) != tok_a.len) || fclose(fa_out) != 0) {
      fprintf(stderr, "error: failed to write %s\n", oa);
      return 4;
    }
    FILE *fb_out = fopen(ob, "wb");
    if (fb_out == NULL || (tok_b.len > 0 && fwrite(tok_b.text, 1, tok_b.len, fb_out) != tok_b.len) || fclose(fb_out) != 0) {
      fprintf(stderr, "error: failed to write %s\n", ob);
      return 4;
    }
    return 0;
  }
  if (argc < 2 || strcmp(argv[1], "emit") != 0) {
    return usage();
  }
  for (int i = 2; i < argc; i++) {
    if (strcmp(argv[i], "--a") == 0 && i + 2 < argc) {
      file_a = argv[i + 1];
      name_a = argv[i + 2];
      i += 2;
    } else if (strcmp(argv[i], "--b") == 0 && i + 2 < argc) {
      file_b = argv[i + 1];
      name_b = argv[i + 2];
      i += 2;
    } else if (strcmp(argv[i], "--bytes") == 0 && i + 1 < argc) {
      bytes = parse_cli_number(argv[++i], 1, MAX_CONTRACT_BYTES, "bytes");
    } else if (strcmp(argv[i], "--only") == 0 && i + 1 < argc) {
      only = parse_cli_number(argv[++i], 1, 3, "only");
    } else {
      return usage();
    }
  }
  if (file_a == NULL || file_b == NULL || bytes == 0) {
    return usage();
  }
  if (!is_function_name(name_a) || !is_function_name(name_b)) {
    return usage();
  }
  const fn_t *fn_a = parse_module(file_a, name_a);
  const fn_t *fn_b = parse_module(file_b, name_b);
  g_file = "(pair)";
  check_signatures(fn_a, fn_b);

  sb_t out = {0};
  sb_add(&out, "(set-logic QF_BV)\n");
  for (uint32_t i = 0; i < bytes; i++) {
    sb_add(&out, "(declare-const m%u (_ BitVec 8))\n", i);
  }
  for (int i = 0; i < fn_a->arg_count; i++) {
    if (fn_a->args[i].ty.kind == TY_INT) {
      sb_add(&out, "(declare-const |arg.%d| (_ BitVec %u))\n", i, fn_a->args[i].ty.bits);
    }
  }
  g_file = file_a;
  emit_function(fn_a, "A", bytes, &out);
  g_file = file_b;
  emit_function(fn_b, "B", bytes, &out);
  if (only == 0 || only == 1) {
    emit_query(&out, "A undefined", "|A.undefined|", only != 0, fn_a, bytes);
  }
  if (only == 0 || only == 2) {
    emit_query(&out, "B undefined", "|B.undefined|", only != 0, fn_a, bytes);
  }
  if (only == 0 || only == 3) {
    emit_query(&out, "results differ", "(not (= |A.ret| |B.ret|))", only != 0, fn_a, bytes);
  }
  return write_out(&out);
}
#endif /* PEQUIV_FUZZ */
