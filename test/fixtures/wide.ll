target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"

; Constants at the edges of their width, and 128-bit arithmetic.

define i32 @add_255(ptr %0) {
  %x = load i8, ptr %0, align 1
  %r = add i8 %x, 255
  %o = zext i8 %r to i32
  ret i32 %o
}

define i32 @sub_1(ptr %0) {
  %x = load i8, ptr %0, align 1
  %r = sub i8 %x, 1
  %o = zext i8 %r to i32
  ret i32 %o
}

define i32 @add_neg128(ptr %0) {
  %x = load i8, ptr %0, align 1
  %r = add i8 %x, -128
  %o = zext i8 %r to i32
  ret i32 %o
}

define i32 @xor_128(ptr %0) {
  %x = load i8, ptr %0, align 1
  %r = xor i8 %x, 128
  %o = zext i8 %r to i32
  ret i32 %o
}

; Adding 2^127 flips the top bit of an i128: the same as xor with -2^127.
define i32 @add_top128(ptr %0) {
  %x = load i128, ptr %0, align 1
  %r = add i128 %x, 170141183460469231731687303715884105728
  %h = lshr i128 %r, 96
  %o = trunc i128 %h to i32
  ret i32 %o
}

define i32 @xor_top128(ptr %0) {
  %x = load i128, ptr %0, align 1
  %r = xor i128 %x, -170141183460469231731687303715884105728
  %h = lshr i128 %r, 96
  %o = trunc i128 %h to i32
  ret i32 %o
}

; The same, but the constant misses the top bit by one place.
define i32 @xor_top127(ptr %0) {
  %x = load i128, ptr %0, align 1
  %r = xor i128 %x, 85070591730234615865843651857942052864
  %h = lshr i128 %r, 96
  %o = trunc i128 %h to i32
  ret i32 %o
}

; The largest unsigned i128 is -1.
define i32 @and_max128(ptr %0) {
  %x = load i128, ptr %0, align 1
  %r = and i128 %x, 340282366920938463463374607431768211455
  %o = trunc i128 %r to i32
  ret i32 %o
}

define i32 @and_neg1_128(ptr %0) {
  %x = load i128, ptr %0, align 1
  %r = and i128 %x, -1
  %o = trunc i128 %r to i32
  ret i32 %o
}

define i32 @const_i8_256(ptr %0) {
  %x = load i8, ptr %0, align 1
  %r = add i8 %x, 256
  %o = zext i8 %r to i32
  ret i32 %o
}

define i32 @const_i8_neg129(ptr %0) {
  %x = load i8, ptr %0, align 1
  %r = add i8 %x, -129
  %o = zext i8 %r to i32
  ret i32 %o
}

define i32 @const_i128_2pow128(ptr %0) {
  %x = load i128, ptr %0, align 1
  %r = add i128 %x, 340282366920938463463374607431768211456
  %o = trunc i128 %r to i32
  ret i32 %o
}
