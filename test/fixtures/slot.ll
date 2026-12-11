; Local objects: alloca, store, load and llvm.lifetime on the checked path (PEquiv.IR.IAlloca).
;
; An object's bytes start uninitialized (poison); a store writes the value's bytes least significant
; first; a load of a byte nobody wrote is poison. An object that has llvm.lifetime.start is dead
; until then; a store to a dead object is undefined and a load from it gives poison. Each *_spec
; function computes the same value without memory.

target datalayout = "e"

declare void @llvm.lifetime.start.p0(i64, ptr)
declare void @llvm.lifetime.end.p0(i64, ptr)

define i64 @ident(i64 %x) {
  ret i64 %x
}

define i64 @ident2(i64 %x, i8 %i) {
  ret i64 %x
}

define i8 @ident8(i8 %x) {
  ret i8 %x
}

; ---- a store then a load ----

define i64 @roundtrip(i64 %x) {
  %o = alloca i64, align 8
  store i64 %x, ptr %o, align 8
  %v = load i64, ptr %o, align 8
  ret i64 %v
}

; Byte 1 of the stored word (little-endian), and the mutant that reads byte 2.
define i8 @byte1(i64 %x) {
  %o = alloca [8 x i8], align 8
  store i64 %x, ptr %o, align 8
  %q = getelementptr inbounds i8, ptr %o, i64 1
  %v = load i8, ptr %q, align 1
  ret i8 %v
}

define i8 @byte2(i64 %x) {
  %o = alloca [8 x i8], align 8
  store i64 %x, ptr %o, align 8
  %q = getelementptr inbounds i8, ptr %o, i64 2
  %v = load i8, ptr %q, align 1
  ret i8 %v
}

define i8 @byte1_spec(i64 %x) {
  %s = lshr i64 %x, 8
  %t = trunc i64 %s to i8
  ret i8 %t
}

; The high byte was never written: the load is poison on every input.
define i16 @half_written(i8 %x) {
  %o = alloca i16, align 2
  store i8 %x, ptr %o, align 2
  %v = load i16, ptr %o, align 2
  ret i16 %v
}

define i16 @zext8_spec(i8 %x) {
  %v = zext i8 %x to i16
  ret i16 %v
}

; Two i32 stores read back as one i64.
define i64 @two_halves(i32 %a, i32 %b) {
  %o = alloca [2 x i32], align 8
  store i32 %a, ptr %o, align 8
  %q = getelementptr inbounds nuw i8, ptr %o, i64 4
  store i32 %b, ptr %q, align 4
  %v = load i64, ptr %o, align 8
  ret i64 %v
}

define i64 @two_halves_spec(i32 %a, i32 %b) {
  %za = zext i32 %a to i64
  %zb = zext i32 %b to i64
  %hi = shl i64 %zb, 32
  %v = or i64 %hi, %za
  ret i64 %v
}

; A vector store read back as a scalar.
define i64 @vector_store(i64 %x) {
  %o = alloca i64, align 8
  store <2 x i32> <i32 3, i32 5>, ptr %o, align 8
  %v = load i64, ptr %o, align 8
  %r = add i64 %v, %x
  ret i64 %r
}

define i64 @vector_store_spec(i64 %x) {
  %r = add i64 %x, 21474836483
  ret i64 %r
}

; A byte written over a word, and the mutant that writes it one byte further.
define i64 @overwrite(i64 %x, i8 %y) {
  %o = alloca i64, align 8
  store i64 %x, ptr %o, align 8
  %q = getelementptr inbounds i8, ptr %o, i64 1
  store i8 %y, ptr %q, align 1
  %v = load i64, ptr %o, align 8
  ret i64 %v
}

define i64 @overwrite_off(i64 %x, i8 %y) {
  %o = alloca i64, align 8
  store i64 %x, ptr %o, align 8
  %q = getelementptr inbounds i8, ptr %o, i64 2
  store i8 %y, ptr %q, align 1
  %v = load i64, ptr %o, align 8
  ret i64 %v
}

define i64 @overwrite_spec(i64 %x, i8 %y) {
  %k = and i64 %x, -65281
  %z = zext i8 %y to i64
  %s = shl i64 %z, 8
  %v = or i64 %k, %s
  ret i64 %v
}

; An i64 store with align 8 at offset 4 of an object aligned to 8: undefined.
define i64 @misaligned(i64 %x) {
  %o = alloca [16 x i8], align 8
  %q = getelementptr inbounds i8, ptr %o, i64 4
  store i64 %x, ptr %q, align 8
  %v = load i64, ptr %q, align 4
  ret i64 %v
}

define i64 @misaligned_ok(i64 %x) {
  %o = alloca [16 x i8], align 8
  %q = getelementptr inbounds i8, ptr %o, i64 4
  store i64 %x, ptr %q, align 4
  %v = load i64, ptr %q, align 4
  ret i64 %v
}

; ---- a variable index ----

; Four zeroed words, x written at index i & 3 and read back.
define i64 @word_at(i64 %x, i8 %i) {
  %o = alloca [4 x i64], align 8
  store i64 0, ptr %o, align 8
  %o1 = getelementptr inbounds i8, ptr %o, i64 8
  store i64 0, ptr %o1, align 8
  %o2 = getelementptr inbounds i8, ptr %o, i64 16
  store i64 0, ptr %o2, align 8
  %o3 = getelementptr inbounds i8, ptr %o, i64 24
  store i64 0, ptr %o3, align 8
  %j = and i8 %i, 3
  %k = zext i8 %j to i64
  %p = getelementptr inbounds i64, ptr %o, i64 %k
  store i64 %x, ptr %p, align 8
  %v = load i64, ptr %p, align 8
  ret i64 %v
}

; The same, then word 0: x when i & 3 is 0, else the zero stored there.
define i64 @word0_after(i64 %x, i8 %i) {
  %o = alloca [4 x i64], align 8
  store i64 0, ptr %o, align 8
  %o1 = getelementptr inbounds i8, ptr %o, i64 8
  store i64 0, ptr %o1, align 8
  %o2 = getelementptr inbounds i8, ptr %o, i64 16
  store i64 0, ptr %o2, align 8
  %o3 = getelementptr inbounds i8, ptr %o, i64 24
  store i64 0, ptr %o3, align 8
  %j = and i8 %i, 3
  %k = zext i8 %j to i64
  %p = getelementptr inbounds i64, ptr %o, i64 %k
  store i64 %x, ptr %p, align 8
  %v = load i64, ptr %o, align 8
  ret i64 %v
}

define i64 @word0_after_spec(i64 %x, i8 %i) {
  %j = and i8 %i, 3
  %z = icmp eq i8 %j, 0
  %v = select i1 %z, i64 %x, i64 0
  ret i64 %v
}

; Index i & 7 into four words: past the object for half of the inputs, so undefined.
define i64 @word_past(i64 %x, i8 %i) {
  %o = alloca [4 x i64], align 8
  %j = and i8 %i, 7
  %k = zext i8 %j to i64
  %p = getelementptr inbounds i64, ptr %o, i64 %k
  store i64 %x, ptr %p, align 8
  %v = load i64, ptr %p, align 8
  ret i64 %v
}

; ---- lifetime ----

define i8 @life(i8 %x) {
  %o = alloca i8, align 1
  call void @llvm.lifetime.start.p0(i64 1, ptr nonnull %o)
  store i8 %x, ptr %o, align 1
  %v = load i8, ptr %o, align 1
  call void @llvm.lifetime.end.p0(i64 1, ptr nonnull %o)
  ret i8 %v
}

; A store before llvm.lifetime.start: the object is dead there, so undefined.
define i8 @store_before_start(i8 %x) {
  %o = alloca i8, align 1
  store i8 %x, ptr %o, align 1
  call void @llvm.lifetime.start.p0(i64 1, ptr nonnull %o)
  store i8 %x, ptr %o, align 1
  %v = load i8, ptr %o, align 1
  ret i8 %v
}

; A load after llvm.lifetime.end gives poison.
define i8 @load_after_end(i8 %x) {
  %o = alloca i8, align 1
  call void @llvm.lifetime.start.p0(i64 1, ptr nonnull %o)
  store i8 %x, ptr %o, align 1
  call void @llvm.lifetime.end.p0(i64 1, ptr nonnull %o)
  %v = load i8, ptr %o, align 1
  ret i8 %v
}

; ---- refused by the translator (test/cases.tsv) ----

define i32 @ok(ptr %p) {
  ret i32 5
}

define i32 @slot_icmp(ptr %p) {
  %o = alloca i8, align 1
  %c = icmp eq ptr %o, %p
  %v = zext i1 %c to i32
  ret i32 %v
}

define i32 @slot_phi(ptr %p, i1 %c) {
  %o = alloca i8, align 1
  br i1 %c, label %a, label %b
a:
  br label %b
b:
  %q = phi ptr [ %o, %a ], [ %p, %0 ]
  %v = load i8, ptr %q, align 1
  %r = zext i8 %v to i32
  ret i32 %r
}

define i32 @alloca_late(ptr %p) {
  br label %next
next:
  %o = alloca i8, align 1
  store i8 1, ptr %o, align 1
  ret i32 5
}

define i32 @over_aligned(ptr %p) {
  %o = alloca i64, align 4
  store i64 1, ptr %o, align 8
  ret i32 5
}

define i32 @life_size(ptr %p) {
  %o = alloca i64, align 8
  call void @llvm.lifetime.start.p0(i64 4, ptr %o)
  ret i32 5
}

define i32 @life_inner(ptr %p) {
  %o = alloca i64, align 8
  %q = getelementptr inbounds i8, ptr %o, i64 4
  call void @llvm.lifetime.start.p0(i64 8, ptr %q)
  ret i32 5
}

define i32 @alloca_i24(ptr %p) {
  %o = alloca i24, align 4
  ret i32 5
}

define i32 @alloca_big(ptr %p) {
  %o = alloca [2048 x i8], align 1
  ret i32 5
}

define i32 @store_pointer(ptr %p) {
  %o = alloca i64, align 8
  store ptr %p, ptr %o, align 8
  ret i32 5
}

define i32 @store_volatile(ptr %p) {
  %o = alloca i64, align 8
  store volatile i64 1, ptr %o, align 8
  ret i32 5
}

define i32 @slot_load_on_smt_path(ptr %p) {
  %o = alloca i32, align 4
  store i32 5, ptr %o, align 4
  %v = load i32, ptr %o, align 4
  ret i32 %v
}

; getelementptr i8 255 is -1 (LLVM sign-extends the index): refused like a negative constant.
define i32 @gep_narrow_negative(ptr %p) {
  %q = getelementptr inbounds i8, ptr %p, i8 255
  %v = load i8, ptr %q, align 1
  %r = zext i8 %v to i32
  ret i32 %r
}

define i32 @gep_nusw_alone(ptr %p) {
  %q = getelementptr nusw i8, ptr %p, i64 1
  %v = load i8, ptr %q, align 1
  %r = zext i8 %v to i32
  ret i32 %r
}
