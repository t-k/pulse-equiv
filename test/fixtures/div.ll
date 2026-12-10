; udiv, sdiv, urem and srem. The integer-parameter functions are pairs for the checked path
; (test/e2e-checked.sh); the buf_ functions take the buffer for the SMT path (test/cases.tsv).
target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"

; ---- by powers of two ----

define i32 @udiv8(i32 %x) {
  %r = udiv i32 %x, 8
  ret i32 %r
}

define i32 @lshr3(i32 %x) {
  %r = lshr i32 %x, 3
  ret i32 %r
}

define i32 @urem8(i32 %x) {
  %r = urem i32 %x, 8
  ret i32 %r
}

define i32 @and7(i32 %x) {
  %r = and i32 %x, 7
  ret i32 %r
}

; sdiv by 2 rounds toward zero: add the sign bit before shifting
define i32 @sdiv2(i32 %x) {
  %r = sdiv i32 %x, 2
  ret i32 %r
}

define i32 @sdiv2_open(i32 %x) {
  %s = lshr i32 %x, 31
  %t = add i32 %x, %s
  %r = ashr i32 %t, 1
  ret i32 %r
}

; ashr alone rounds toward minus infinity: -1 / 2 is 0, -1 >> 1 is -1
define i32 @ashr1(i32 %x) {
  %r = ashr i32 %x, 1
  ret i32 %r
}

define i32 @srem2(i32 %x) {
  %r = srem i32 %x, 2
  ret i32 %r
}

define i32 @srem2_open(i32 %x) {
  %s = lshr i32 %x, 31
  %t = add i32 %x, %s
  %m = and i32 %t, -2
  %r = sub i32 %x, %m
  ret i32 %r
}

; ---- by constants that are not powers of two ----

; x / 10 as the backend computes it: (x * 0xCCCCCCCD) >> 35 in 64 bits
define i32 @udiv10(i32 %x) {
  %r = udiv i32 %x, 10
  ret i32 %r
}

define i32 @udiv10_magic(i32 %x) {
  %w = zext i32 %x to i64
  %p = mul nuw i64 %w, 3435973837
  %s = lshr i64 %p, 35
  %r = trunc i64 %s to i32
  ret i32 %r
}

; the same with the multiplier one too small: 10 * 0xCCCCCCCC >> 35 is 0
define i32 @udiv10_magic_off(i32 %x) {
  %w = zext i32 %x to i64
  %p = mul nuw i64 %w, 3435973836
  %s = lshr i64 %p, 35
  %r = trunc i64 %s to i32
  ret i32 %r
}

define i16 @udiv10_16(i16 %x) {
  %r = udiv i16 %x, 10
  ret i16 %r
}

define i16 @udiv10_16_magic(i16 %x) {
  %w = zext i16 %x to i32
  %p = mul nuw i32 %w, 52429
  %s = lshr i32 %p, 19
  %r = trunc i32 %s to i16
  ret i16 %r
}

define i16 @urem10_16(i16 %x) {
  %r = urem i16 %x, 10
  ret i16 %r
}

define i16 @urem10_16_open(i16 %x) {
  %q = udiv i16 %x, 10
  %p = mul i16 %q, 10
  %r = sub i16 %x, %p
  ret i16 %r
}

; ---- two variables (i8): the division identity, with the divisor kept defined ----

; b | 1 is never zero
define i8 @urem_ab(i8 %a, i8 %b) {
  %d = or i8 %b, 1
  %r = urem i8 %a, %d
  ret i8 %r
}

define i8 @urem_ab_open(i8 %a, i8 %b) {
  %d = or i8 %b, 1
  %q = udiv i8 %a, %d
  %p = mul i8 %q, %d
  %r = sub i8 %a, %p
  ret i8 %r
}

; (b | 1) & 127 is a positive odd number: never zero, never -1
define i8 @srem_ab(i8 %a, i8 %b) {
  %o = or i8 %b, 1
  %d = and i8 %o, 127
  %r = srem i8 %a, %d
  ret i8 %r
}

define i8 @srem_ab_open(i8 %a, i8 %b) {
  %o = or i8 %b, 1
  %d = and i8 %o, 127
  %q = sdiv i8 %a, %d
  %p = mul i8 %q, %d
  %r = sub i8 %a, %p
  ret i8 %r
}

; the quotient of the negated dividend is the negated quotient (truncation toward zero), except
; for a = -128, whose negation is itself: -128 / 3 is -42, and so is (0 - -128) / 3
define i8 @sdiv_neg(i8 %a, i8 %b) {
  %o = or i8 %b, 1
  %d = and i8 %o, 127
  %n = sub i8 0, %a
  %q = sdiv i8 %n, %d
  ret i8 %q
}

define i8 @neg_sdiv(i8 %a, i8 %b) {
  %o = or i8 %b, 1
  %d = and i8 %o, 127
  %q = sdiv i8 %a, %d
  %n = sub i8 0, %q
  ret i8 %n
}

define i8 @sdiv_neg_guarded(i8 %a0, i8 %b) {
  %c = icmp eq i8 %a0, -128
  %a = select i1 %c, i8 0, i8 %a0
  %o = or i8 %b, 1
  %d = and i8 %o, 127
  %n = sub i8 0, %a
  %q = sdiv i8 %n, %d
  ret i8 %q
}

define i8 @neg_sdiv_guarded(i8 %a0, i8 %b) {
  %c = icmp eq i8 %a0, -128
  %a = select i1 %c, i8 0, i8 %a0
  %o = or i8 %b, 1
  %d = and i8 %o, 127
  %q = sdiv i8 %a, %d
  %n = sub i8 0, %q
  ret i8 %n
}

; ---- undefined behaviour and poison ----

; a divisor that can be zero: the division is undefined there
define i8 @udiv_any(i8 %a, i8 %b) {
  %r = udiv i8 %a, %b
  ret i8 %r
}

; sdiv by -1 is undefined for -2^31, 0 - x is not
define i32 @sdiv_m1(i32 %x) {
  %r = sdiv i32 %x, -1
  ret i32 %r
}

define i32 @neg32(i32 %x) {
  %r = sub i32 0, %x
  ret i32 %r
}

; with the smallest value excluded the two agree
define i32 @sdiv_m1_guarded(i32 %x) {
  %y = and i32 %x, 2147483647
  %r = sdiv i32 %y, -1
  ret i32 %r
}

define i32 @neg32_guarded(i32 %x) {
  %y = and i32 %x, 2147483647
  %r = sub i32 0, %y
  ret i32 %r
}

; udiv by -1 is defined: 1 for the largest value, 0 otherwise
define i32 @udiv_m1(i32 %x) {
  %r = udiv i32 %x, -1
  ret i32 %r
}

define i32 @is_max(i32 %x) {
  %c = icmp eq i32 %x, -1
  %r = zext i1 %c to i32
  ret i32 %r
}

; exact: poison when the remainder is not zero
define i32 @udiv_exact4(i32 %x) {
  %r = udiv exact i32 %x, 4
  ret i32 %r
}

define i32 @lshr2(i32 %x) {
  %r = lshr i32 %x, 2
  ret i32 %r
}

define i32 @sdiv_exact4_aligned(i32 %x) {
  %y = and i32 %x, -4
  %r = sdiv exact i32 %y, 4
  ret i32 %r
}

define i32 @ashr2_aligned(i32 %x) {
  %y = and i32 %x, -4
  %r = ashr i32 %y, 2
  ret i32 %r
}

; ---- the buffer form for the SMT path ----

define i32 @buf_udiv8(ptr %0) {
  %x = load i32, ptr %0, align 1
  %r = udiv i32 %x, 8
  ret i32 %r
}

define i32 @buf_lshr3(ptr %0) {
  %x = load i32, ptr %0, align 1
  %r = lshr i32 %x, 3
  ret i32 %r
}

define i32 @buf_sdiv2(ptr %0) {
  %x = load i32, ptr %0, align 1
  %r = sdiv i32 %x, 2
  ret i32 %r
}

define i32 @buf_ashr1(ptr %0) {
  %x = load i32, ptr %0, align 1
  %r = ashr i32 %x, 1
  ret i32 %r
}

; i8: at i32, Z3 does not settle the identity within the oracle's time limit
define i8 @buf_srem_ab(ptr %0) {
  %a = load i8, ptr %0, align 1
  %p = getelementptr i8, ptr %0, i64 1
  %b = load i8, ptr %p, align 1
  %o = or i8 %b, 1
  %d = and i8 %o, 127
  %r = srem i8 %a, %d
  ret i8 %r
}

define i8 @buf_srem_ab_open(ptr %0) {
  %a = load i8, ptr %0, align 1
  %p = getelementptr i8, ptr %0, i64 1
  %b = load i8, ptr %p, align 1
  %o = or i8 %b, 1
  %d = and i8 %o, 127
  %q = sdiv i8 %a, %d
  %m = mul i8 %q, %d
  %r = sub i8 %a, %m
  ret i8 %r
}

define i32 @buf_udiv_any(ptr %0) {
  %a = load i32, ptr %0, align 1
  %p = getelementptr i8, ptr %0, i64 4
  %b = load i32, ptr %p, align 1
  %r = udiv i32 %a, %b
  ret i32 %r
}

define i32 @buf_sdiv_m1(ptr %0) {
  %x = load i32, ptr %0, align 1
  %r = sdiv i32 %x, -1
  ret i32 %r
}

define i32 @buf_neg(ptr %0) {
  %x = load i32, ptr %0, align 1
  %r = sub i32 0, %x
  ret i32 %r
}

define i32 @buf_udiv_exact4(ptr %0) {
  %x = load i32, ptr %0, align 1
  %r = udiv exact i32 %x, 4
  ret i32 %r
}

define i32 @buf_lshr2(ptr %0) {
  %x = load i32, ptr %0, align 1
  %r = lshr i32 %x, 2
  ret i32 %r
}

; ---- one operation each on two read bytes, for test/diff-fstar.py: the F* semantics and the SMT
; encoding must agree input by input on whether the division is defined and on its value ----

define i32 @buf_udiv(ptr %0) {
  %a = load i8, ptr %0, align 1
  %p = getelementptr i8, ptr %0, i64 1
  %b = load i8, ptr %p, align 1
  %r = udiv i8 %a, %b
  %z = sext i8 %r to i32
  ret i32 %z
}

define i32 @buf_sdiv(ptr %0) {
  %a = load i8, ptr %0, align 1
  %p = getelementptr i8, ptr %0, i64 1
  %b = load i8, ptr %p, align 1
  %r = sdiv i8 %a, %b
  %z = sext i8 %r to i32
  ret i32 %z
}

define i32 @buf_urem(ptr %0) {
  %a = load i8, ptr %0, align 1
  %p = getelementptr i8, ptr %0, i64 1
  %b = load i8, ptr %p, align 1
  %r = urem i8 %a, %b
  %z = sext i8 %r to i32
  ret i32 %z
}

define i32 @buf_srem(ptr %0) {
  %a = load i8, ptr %0, align 1
  %p = getelementptr i8, ptr %0, i64 1
  %b = load i8, ptr %p, align 1
  %r = srem i8 %a, %b
  %z = sext i8 %r to i32
  ret i32 %z
}

define i32 @buf_udiv_exact(ptr %0) {
  %a = load i8, ptr %0, align 1
  %p = getelementptr i8, ptr %0, i64 1
  %b = load i8, ptr %p, align 1
  %r = udiv exact i8 %a, %b
  %z = sext i8 %r to i32
  ret i32 %z
}

define i32 @buf_sdiv_exact(ptr %0) {
  %a = load i8, ptr %0, align 1
  %p = getelementptr i8, ptr %0, i64 1
  %b = load i8, ptr %p, align 1
  %r = sdiv exact i8 %a, %b
  %z = sext i8 %r to i32
  ret i32 %z
}

define i32 @buf_sdiv16(ptr %0) {
  %a = load i16, ptr %0, align 1
  %p = getelementptr i8, ptr %0, i64 2
  %b = load i16, ptr %p, align 1
  %r = sdiv i16 %a, %b
  %z = sext i16 %r to i32
  ret i32 %z
}

define i32 @buf_srem16(ptr %0) {
  %a = load i16, ptr %0, align 1
  %p = getelementptr i8, ptr %0, i64 2
  %b = load i16, ptr %p, align 1
  %r = srem i16 %a, %b
  %z = sext i16 %r to i32
  ret i32 %z
}

; by -1 at i8, so that the inputs reach the smallest dividend (the all-128 buffer)
define i32 @buf_sdiv_m1_i8(ptr %0) {
  %a = load i8, ptr %0, align 1
  %r = sdiv i8 %a, -1
  %z = sext i8 %r to i32
  ret i32 %z
}

define i32 @buf_srem_m1_i8(ptr %0) {
  %a = load i8, ptr %0, align 1
  %r = srem i8 %a, -1
  %z = sext i8 %r to i32
  ret i32 %z
}

; ---- the same divider on both sides (structural hashing) ----
; Two copies of one function, and srem against the remainder of the absolute values (as clang
; writes a specification that computes with magnitudes, range attributes included). Without
; structural hashing CaDiCaL answered neither within 120 s; with it, both sides share the divider.

declare i64 @llvm.abs.i64(i64, i1)
declare i8 @llvm.abs.i8(i8, i1)

define i64 @srem64_guarded(i64 %a, i64 %b) {
  %z = icmp eq i64 %b, 0
  br i1 %z, label %out, label %t
t:
  %m = icmp eq i64 %a, -9223372036854775808
  %n = icmp eq i64 %b, -1
  %mn = and i1 %m, %n
  br i1 %mn, label %out, label %d
d:
  %r = srem i64 %a, %b
  br label %out
out:
  %v = phi i64 [ 0, %0 ], [ 0, %t ], [ %r, %d ]
  ret i64 %v
}

define i64 @rem64_abs(i64 %a, i64 %b) {
  %z = icmp eq i64 %b, 0
  br i1 %z, label %out, label %d
d:
  %x = call range(i64 0, -9223372036854775807) i64 @llvm.abs.i64(i64 %a, i1 false)
  %y = call range(i64 0, -9223372036854775807) i64 @llvm.abs.i64(i64 %b, i1 false)
  %r = urem i64 %x, %y
  %s = icmp slt i64 %a, 0
  %ng = sub i64 0, %r
  %res = select i1 %s, i64 %ng, i64 %r
  br label %out
out:
  %v = phi i64 [ 0, %0 ], [ %res, %d ]
  ret i64 %v
}

define i64 @rem64_abs_copy(i64 %a, i64 %b) {
  %z = icmp eq i64 %b, 0
  br i1 %z, label %out, label %d
d:
  %x = call range(i64 0, -9223372036854775807) i64 @llvm.abs.i64(i64 %a, i1 false)
  %y = call range(i64 0, -9223372036854775807) i64 @llvm.abs.i64(i64 %b, i1 false)
  %r = urem i64 %x, %y
  %s = icmp slt i64 %a, 0
  %ng = sub i64 0, %r
  %res = select i1 %s, i64 %ng, i64 %r
  br label %out
out:
  %v = phi i64 [ 0, %0 ], [ %res, %d ]
  ret i64 %v
}

; ---- range attributes on call results ----
; abs(x, false) lies in [0, 128] as an unsigned i8; range(0, -127) is [0, 129) and holds always.

define i8 @abs8(i8 %x) {
  %r = call i8 @llvm.abs.i8(i8 %x, i1 false)
  ret i8 %r
}

define i8 @abs8_range_all(i8 %x) {
  %r = call range(i8 0, -127) i8 @llvm.abs.i8(i8 %x, i1 false)
  ret i8 %r
}

; [0, 100): poison for |x| >= 100.
define i8 @abs8_range_100(i8 %x) {
  %r = call range(i8 0, 100) i8 @llvm.abs.i8(i8 %x, i1 false)
  ret i8 %r
}

; The same with the input kept below 100 in magnitude: the range holds again.
define i8 @abs8_small(i8 %x) {
  %lo = icmp sgt i8 %x, -100
  %hi = icmp slt i8 %x, 100
  %in = and i1 %lo, %hi
  %c = select i1 %in, i8 %x, i8 0
  %r = call i8 @llvm.abs.i8(i8 %c, i1 false)
  ret i8 %r
}

define i8 @abs8_small_range_100(i8 %x) {
  %lo = icmp sgt i8 %x, -100
  %hi = icmp slt i8 %x, 100
  %in = and i1 %lo, %hi
  %c = select i1 %in, i8 %x, i8 0
  %r = call range(i8 0, 100) i8 @llvm.abs.i8(i8 %c, i1 false)
  ret i8 %r
}

; A wrapping range [250, 3): 250..255 and 0..2. umax(x, 250) always lies in it.
declare i8 @llvm.umax.i8(i8, i8)

define i8 @umax250(i8 %x) {
  %r = call i8 @llvm.umax.i8(i8 %x, i8 250)
  ret i8 %r
}

define i8 @umax250_range_wrap(i8 %x) {
  %r = call range(i8 -6, 3) i8 @llvm.umax.i8(i8 %x, i8 250)
  ret i8 %r
}

; [250, 255) leaves out 255, which umax(255, 250) is.
define i8 @umax250_range_short(i8 %x) {
  %r = call range(i8 -6, -1) i8 @llvm.umax.i8(i8 %x, i8 250)
  ret i8 %r
}

; For the SMT path: the same on a read byte.
define i32 @buf_abs8_range_100(ptr %0) {
  %a = load i8, ptr %0, align 1
  %r = call range(i8 0, 100) i8 @llvm.abs.i8(i8 %a, i1 false)
  %z = zext i8 %r to i32
  ret i32 %z
}

define i32 @buf_abs8(ptr %0) {
  %a = load i8, ptr %0, align 1
  %r = call i8 @llvm.abs.i8(i8 %a, i1 false)
  %z = zext i8 %r to i32
  ret i32 %z
}

define i32 @buf_abs8_range_all(ptr %0) {
  %a = load i8, ptr %0, align 1
  %r = call range(i8 0, -127) i8 @llvm.abs.i8(i8 %a, i1 false)
  %z = zext i8 %r to i32
  ret i32 %z
}
