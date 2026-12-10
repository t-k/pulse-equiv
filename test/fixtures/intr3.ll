; llvm.fshl/fshr, llvm.bswap, llvm.ctpop, llvm.abs and llvm.ucmp/scmp against
; open-coded forms, for the checked path (test/e2e-checked.sh).
target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"

; rotate left by a constant: the shape of the hash rounds in fireemu
define i64 @rotl13(i64 %x) {
  %r = call i64 @llvm.fshl.i64(i64 %x, i64 %x, i64 13)
  ret i64 %r
}

define i64 @rotl13_open(i64 %x) {
  %hi = shl i64 %x, 13
  %lo = lshr i64 %x, 51
  %r = or i64 %hi, %lo
  ret i64 %r
}

define i64 @rotl12_open(i64 %x) {
  %hi = shl i64 %x, 12
  %lo = lshr i64 %x, 52
  %r = or i64 %hi, %lo
  ret i64 %r
}

; rotate right by a variable amount = rotate left by its negation
define i32 @rotr_var(i32 %x, i32 %n) {
  %r = call i32 @llvm.fshr.i32(i32 %x, i32 %x, i32 %n)
  ret i32 %r
}

define i32 @rotl_neg(i32 %x, i32 %n) {
  %m = sub i32 0, %n
  %r = call i32 @llvm.fshl.i32(i32 %x, i32 %x, i32 %m)
  ret i32 %r
}

; a funnel with two halves, shifted by a variable amount below the width
define i32 @fshl_var(i32 %a, i32 %b, i32 %n) {
  %r = call i32 @llvm.fshl.i32(i32 %a, i32 %b, i32 %n)
  ret i32 %r
}

define i32 @fshl_var_open(i32 %a, i32 %b, i32 %n) {
  %s = and i32 %n, 31
  %z = icmp eq i32 %s, 0
  %hi = shl i32 %a, %s
  %t = sub i32 32, %s
  %t1 = and i32 %t, 31
  %lo0 = lshr i32 %b, %t1
  %lo = select i1 %z, i32 0, i32 %lo0
  %r = or i32 %hi, %lo
  ret i32 %r
}

; forgets the zero case: wrong when n mod 32 = 0
define i32 @fshl_var_nozero(i32 %a, i32 %b, i32 %n) {
  %s = and i32 %n, 31
  %hi = shl i32 %a, %s
  %t = sub i32 32, %s
  %t1 = and i32 %t, 31
  %lo = lshr i32 %b, %t1
  %r = or i32 %hi, %lo
  ret i32 %r
}

; i24 is not a power of two: outside the checked fragment
define i24 @fshl_i24(i24 %a, i24 %b, i24 %n) {
  %r = call i24 @llvm.fshl.i24(i24 %a, i24 %b, i24 %n)
  ret i24 %r
}

define i64 @bswap_twice(i64 %x) {
  %a = call i64 @llvm.bswap.i64(i64 %x)
  %b = call i64 @llvm.bswap.i64(i64 %a)
  ret i64 %b
}

define i64 @ident64(i64 %x) {
  ret i64 %x
}

define i32 @bswap32(i32 %x) {
  %r = call i32 @llvm.bswap.i32(i32 %x)
  ret i32 %r
}

define i32 @bswap32_open(i32 %x) {
  %b0 = shl i32 %x, 24
  %m1 = and i32 %x, 65280
  %b1 = shl i32 %m1, 8
  %m2 = lshr i32 %x, 8
  %b2 = and i32 %m2, 65280
  %b3 = lshr i32 %x, 24
  %o1 = or i32 %b0, %b1
  %o2 = or i32 %o1, %b2
  %r = or i32 %o2, %b3
  ret i32 %r
}

; vectors come in through memory and leave as an i128
define i128 @bswap_v8(ptr %p) {
  %x = load <8 x i16>, ptr %p, align 1
  %r = call <8 x i16> @llvm.bswap.v8i16(<8 x i16> %x)
  %o = bitcast <8 x i16> %r to i128
  ret i128 %o
}

define i128 @rot8_v8(ptr %p) {
  %x = load <8 x i16>, ptr %p, align 1
  %hi = shl <8 x i16> %x, splat (i16 8)
  %lo = lshr <8 x i16> %x, splat (i16 8)
  %r = or <8 x i16> %hi, %lo
  %o = bitcast <8 x i16> %r to i128
  ret i128 %o
}

define i8 @ctpop8(i8 %x) {
  %r = call i8 @llvm.ctpop.i8(i8 %x)
  ret i8 %r
}

; the classic SWAR count
define i8 @ctpop8_open(i8 %x) {
  %s1 = lshr i8 %x, 1
  %m1 = and i8 %s1, 85
  %x1 = sub i8 %x, %m1
  %a2 = and i8 %x1, 51
  %s2 = lshr i8 %x1, 2
  %b2 = and i8 %s2, 51
  %x2 = add i8 %a2, %b2
  %s4 = lshr i8 %x2, 4
  %x3 = add i8 %x2, %s4
  %r = and i8 %x3, 15
  ret i8 %r
}

define i64 @ctpop64(i64 %x) {
  %r = call i64 @llvm.ctpop.i64(i64 %x)
  ret i64 %r
}

; the popcount of the complement is 64 minus the popcount
define i64 @ctpop64_not(i64 %x) {
  %n = xor i64 %x, -1
  %c = call i64 @llvm.ctpop.i64(i64 %n)
  %r = sub i64 64, %c
  ret i64 %r
}

define i64 @abs_wrap(i64 %x) {
  %r = call i64 @llvm.abs.i64(i64 %x, i1 false)
  ret i64 %r
}

define i64 @abs_poison(i64 %x) {
  %r = call i64 @llvm.abs.i64(i64 %x, i1 true)
  ret i64 %r
}

define i64 @abs_open(i64 %x) {
  %neg = icmp slt i64 %x, 0
  %m = sub i64 0, %x
  %r = select i1 %neg, i64 %m, i64 %x
  ret i64 %r
}

; with is_int_min_poison the result is poison only on the most negative value, so
; abs_poison refines abs_wrap there
define i64 @abs_poison_guarded(i64 %x) {
  %min = icmp eq i64 %x, -9223372036854775808
  %y = select i1 %min, i64 0, i64 %x
  %a = call i64 @llvm.abs.i64(i64 %y, i1 true)
  %r = select i1 %min, i64 %x, i64 %a
  ret i64 %r
}

define i32 @ucmp64(i64 %a, i64 %b) {
  %r = call i32 @llvm.ucmp.i32.i64(i64 %a, i64 %b)
  ret i32 %r
}

define i32 @ucmp64_open(i64 %a, i64 %b) {
  %lt = icmp ult i64 %a, %b
  %ne = icmp ne i64 %a, %b
  %one = zext i1 %ne to i32
  %r = select i1 %lt, i32 -1, i32 %one
  ret i32 %r
}

define i32 @scmp64(i64 %a, i64 %b) {
  %r = call i32 @llvm.scmp.i32.i64(i64 %a, i64 %b)
  ret i32 %r
}

define i32 @scmp64_open(i64 %a, i64 %b) {
  %lt = icmp slt i64 %a, %b
  %gt = icmp sgt i64 %a, %b
  %g = zext i1 %gt to i32
  %l = zext i1 %lt to i32
  %r = sub i32 %g, %l
  ret i32 %r
}

; the i128 comparison of fireemu's clock: scmp of two 128-bit values. Integer parameters
; of the checked path are at most 64 bits, so the operands come from memory.
define i8 @scmp128(ptr %p) {
  %a = load i128, ptr %p, align 1
  %q = getelementptr i8, ptr %p, i64 16
  %b = load i128, ptr %q, align 1
  %r = call i8 @llvm.scmp.i8.i128(i128 %a, i128 %b)
  ret i8 %r
}

define i8 @scmp128_open(ptr %p) {
  %a = load i128, ptr %p, align 1
  %q = getelementptr i8, ptr %p, i64 16
  %b = load i128, ptr %q, align 1
  %lt = icmp slt i128 %a, %b
  %eq = icmp eq i128 %a, %b
  %s = select i1 %eq, i8 0, i8 1
  %r = select i1 %lt, i8 -1, i8 %s
  ret i8 %r
}

declare i64 @llvm.fshl.i64(i64, i64, i64)
declare i32 @llvm.fshl.i32(i32, i32, i32)
declare i32 @llvm.fshr.i32(i32, i32, i32)
declare i24 @llvm.fshl.i24(i24, i24, i24)
declare i64 @llvm.bswap.i64(i64)
declare i32 @llvm.bswap.i32(i32)
declare <8 x i16> @llvm.bswap.v8i16(<8 x i16>)
declare i8 @llvm.ctpop.i8(i8)
declare i64 @llvm.ctpop.i64(i64)
declare i64 @llvm.abs.i64(i64, i1)
declare i32 @llvm.ucmp.i32.i64(i64, i64)
declare i32 @llvm.scmp.i32.i64(i64, i64)
declare i8 @llvm.scmp.i8.i128(i128, i128)

; regression: a constant shl at 32 bits and more built 2^k zero literals per barrel stage
define i64 @shl13(i64 %x) {
  %r = shl i64 %x, 13
  ret i64 %r
}

define i64 @dbl_shl12(i64 %x) {
  %d = add i64 %x, %x
  %r = shl i64 %d, 12
  ret i64 %r
}

; shl nuw: poison when a set bit is shifted out
define i64 @shl_nuw3(i64 %x) {
  %r = shl nuw i64 %x, 3
  ret i64 %r
}

define i64 @shl3(i64 %x) {
  %r = shl i64 %x, 3
  ret i64 %r
}

define i64 @shl_nuw3_masked(i64 %x) {
  %m = and i64 %x, 2305843009213693951
  %r = shl nuw i64 %m, 3
  ret i64 %r
}

define i64 @shl3_masked(i64 %x) {
  %m = and i64 %x, 2305843009213693951
  %r = shl i64 %m, 3
  ret i64 %r
}

; by a variable amount: the low byte shifted by at most 7 never loses a bit of an i32
define i32 @shl_nuw_var(i32 %x, i32 %n) {
  %lo = and i32 %x, 255
  %s = and i32 %n, 7
  %r = shl nuw i32 %lo, %s
  ret i32 %r
}

define i32 @shl_var_plain(i32 %x, i32 %n) {
  %lo = and i32 %x, 255
  %s = and i32 %n, 7
  %r = shl i32 %lo, %s
  ret i32 %r
}

; shl nsw: poison when the signed product does not fit
define i64 @shl_nsw3(i64 %x) {
  %r = shl nsw i64 %x, 3
  ret i64 %r
}

define i64 @shl_nsw3_sext(i64 %x) {
  %t = trunc i64 %x to i32
  %e = sext i32 %t to i64
  %r = shl nsw i64 %e, 3
  ret i64 %r
}

define i64 @shl3_sext(i64 %x) {
  %t = trunc i64 %x to i32
  %e = sext i32 %t to i64
  %r = shl i64 %e, 3
  ret i64 %r
}

; an i8 shifted by 8 into an i16 always fits, -128 * 256 = -32768 at the edge; by 9 it does not
define i16 @shl_nsw8_i8(i16 %x) {
  %t = trunc i16 %x to i8
  %e = sext i8 %t to i16
  %r = shl nsw i16 %e, 8
  ret i16 %r
}

define i16 @shl8_i8(i16 %x) {
  %t = trunc i16 %x to i8
  %e = sext i8 %t to i16
  %r = shl i16 %e, 8
  ret i16 %r
}

define i16 @shl_nsw9_i8(i16 %x) {
  %t = trunc i16 %x to i8
  %e = sext i8 %t to i16
  %r = shl nsw i16 %e, 9
  ret i16 %r
}

define i16 @shl9_i8(i16 %x) {
  %t = trunc i16 %x to i8
  %e = sext i8 %t to i16
  %r = shl i16 %e, 9
  ret i16 %r
}

; both flags, by a variable amount below 8, on the low byte
define i32 @shl_nuw_nsw_var(i32 %x, i32 %n) {
  %lo = and i32 %x, 255
  %s = and i32 %n, 7
  %r = shl nuw nsw i32 %lo, %s
  ret i32 %r
}
