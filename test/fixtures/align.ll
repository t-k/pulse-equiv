; Aligned loads and getelementptr over elements wider than a byte.
;
; A load with align 2^k is undefined unless its address is a multiple of 2^k; the buffer starts at
; an address aligned to 16, so the offset decides (PEquiv.Sem.load). A getelementptr over iN steps
; by N/8 bytes, and its index is first sign-extended to 64 bits. Each *_bytes function reads the
; same bytes through an i8 getelementptr and an align 1 load, so it is defined wherever the bytes
; are inside the buffer.

target datalayout = "e"

; ---- constant offsets (both paths) ----

define i64 @at8_align8(ptr %p) {
  %q = getelementptr inbounds i8, ptr %p, i64 8
  %v = load i64, ptr %q, align 8
  ret i64 %v
}

define i64 @at8_bytes(ptr %p) {
  %q = getelementptr inbounds i8, ptr %p, i64 8
  %v = load i64, ptr %q, align 1
  ret i64 %v
}

; 4 is not a multiple of 8: undefined.
define i64 @at4_align8(ptr %p) {
  %q = getelementptr inbounds i8, ptr %p, i64 4
  %v = load i64, ptr %q, align 8
  ret i64 %v
}

define i64 @at4_bytes(ptr %p) {
  %q = getelementptr inbounds i8, ptr %p, i64 4
  %v = load i64, ptr %q, align 1
  ret i64 %v
}

; 4 is a multiple of 4.
define i64 @at4_align4(ptr %p) {
  %q = getelementptr inbounds i8, ptr %p, i64 4
  %v = load i64, ptr %q, align 4
  ret i64 %v
}

define i128 @at16_align16(ptr %p) {
  %q = getelementptr inbounds i8, ptr %p, i64 16
  %v = load <16 x i8>, ptr %q, align 16
  %r = bitcast <16 x i8> %v to i128
  ret i128 %r
}

define i128 @at16_bytes(ptr %p) {
  %q = getelementptr inbounds i8, ptr %p, i64 16
  %v = load <16 x i8>, ptr %q, align 1
  %r = bitcast <16 x i8> %v to i128
  ret i128 %r
}

; Two i32 steps are 8 bytes.
define i64 @i32_step2(ptr %p) {
  %q = getelementptr inbounds i32, ptr %p, i64 2
  %v = load i64, ptr %q, align 8
  ret i64 %v
}

; i24 is padded to 4 bytes in memory, so its step is not its width: refused.
define i64 @i24_step(ptr %p) {
  %q = getelementptr inbounds i24, ptr %p, i64 1
  %v = load i64, ptr %q, align 1
  ret i64 %v
}

; ---- variable indices (checked path) ----

; The word at 8 * (b & 3).
define i64 @word_scaled(ptr %p, i8 %b) {
  %i = and i8 %b, 3
  %q = getelementptr inbounds i64, ptr %p, i8 %i
  %v = load i64, ptr %q, align 8
  ret i64 %v
}

define i64 @word_bytes(ptr %p, i8 %b) {
  %i = and i8 %b, 3
  %z = zext i8 %i to i64
  %o = shl i64 %z, 3
  %q = getelementptr inbounds i8, ptr %p, i64 %o
  %v = load i64, ptr %q, align 1
  ret i64 %v
}

; The same word read with align 16: undefined at the odd words.
define i64 @word_align16(ptr %p, i8 %b) {
  %i = and i8 %b, 3
  %q = getelementptr inbounds i64, ptr %p, i8 %i
  %v = load i64, ptr %q, align 16
  ret i64 %v
}

; From 4 bytes in, every word is misaligned for align 8, and aligned for align 4.
define i64 @word_at4_align8(ptr %p, i8 %b) {
  %q0 = getelementptr inbounds i8, ptr %p, i64 4
  %i = and i8 %b, 1
  %q = getelementptr inbounds i64, ptr %q0, i8 %i
  %v = load i64, ptr %q, align 8
  ret i64 %v
}

define i64 @word_at4_align4(ptr %p, i8 %b) {
  %q0 = getelementptr inbounds i8, ptr %p, i64 4
  %i = and i8 %b, 1
  %q = getelementptr inbounds i64, ptr %q0, i8 %i
  %v = load i64, ptr %q, align 4
  ret i64 %v
}

define i64 @word_at4_bytes(ptr %p, i8 %b) {
  %i = and i8 %b, 1
  %z = zext i8 %i to i64
  %o0 = shl i64 %z, 3
  %o = add i64 %o0, 4
  %q = getelementptr inbounds i8, ptr %p, i64 %o
  %v = load i64, ptr %q, align 1
  ret i64 %v
}

; A negative index: b | -2 is -2 or -1, so from 16 bytes in the word is at 0 or 8. Read as an
; unsigned 8-bit index instead (254, 255) it would be far past the end.
define i64 @word_negative(ptr %p, i8 %b) {
  %q0 = getelementptr inbounds i8, ptr %p, i64 16
  %i = or i8 %b, -2
  %q = getelementptr inbounds i64, ptr %q0, i8 %i
  %v = load i64, ptr %q, align 8
  ret i64 %v
}

define i64 @word_negative_bytes(ptr %p, i8 %b) {
  %i = and i8 %b, 1
  %z = zext i8 %i to i64
  %o = shl i64 %z, 3
  %q = getelementptr inbounds i8, ptr %p, i64 %o
  %v = load i64, ptr %q, align 1
  ret i64 %v
}

; nuw promises that the sign-extended index times 8 does not wrap unsigned, which a negative
; index breaks: poison pointer, undefined load.
define i64 @word_negative_nuw(ptr %p, i8 %b) {
  %q0 = getelementptr inbounds i8, ptr %p, i64 16
  %i = or i8 %b, -2
  %q = getelementptr inbounds nuw i64, ptr %q0, i8 %i
  %v = load i64, ptr %q, align 8
  ret i64 %v
}

; An i32 index over i16 elements: 2 * (b & 7).
define i16 @half_scaled(ptr %p, i8 %b) {
  %i8 = and i8 %b, 7
  %i = zext i8 %i8 to i32
  %q = getelementptr inbounds i16, ptr %p, i32 %i
  %v = load i16, ptr %q, align 2
  ret i16 %v
}

define i16 @half_bytes(ptr %p, i8 %b) {
  %i8 = and i8 %b, 7
  %z = zext i8 %i8 to i64
  %o = shl i64 %z, 1
  %q = getelementptr inbounds i8, ptr %p, i64 %o
  %v = load i16, ptr %q, align 1
  ret i16 %v
}

; i128 elements: 16 * (b & 1), align 16.
define i128 @wide_scaled(ptr %p, i8 %b) {
  %i8 = and i8 %b, 1
  %i = zext i8 %i8 to i64
  %q = getelementptr inbounds i128, ptr %p, i64 %i
  %v = load i128, ptr %q, align 16
  ret i128 %v
}

define i128 @wide_bytes(ptr %p, i8 %b) {
  %i8 = and i8 %b, 1
  %z = zext i8 %i8 to i64
  %o = shl i64 %z, 4
  %q = getelementptr inbounds i8, ptr %p, i64 %o
  %v = load i128, ptr %q, align 1
  ret i128 %v
}
