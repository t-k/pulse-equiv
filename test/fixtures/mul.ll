; mul on the checked path (test/e2e-checked.sh): constant factors against shifts and adds, the nuw
; and nsw flags at their edges, and a product of two variables.
target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"

; x * 10 is (x << 3) + (x << 1): the decimal accumulation of a length prefix
define i64 @mul10(i64 %x) {
  %r = mul i64 %x, 10
  ret i64 %r
}

define i64 @mul10_open(i64 %x) {
  %a = shl i64 %x, 3
  %b = shl i64 %x, 1
  %r = add i64 %a, %b
  ret i64 %r
}

define i64 @mul11(i64 %x) {
  %r = mul i64 %x, 11
  ret i64 %r
}

; x * -1 is 0 - x
define i32 @mul_neg1(i32 %x) {
  %r = mul i32 %x, -1
  ret i32 %r
}

define i32 @neg(i32 %x) {
  %r = sub i32 0, %x
  ret i32 %r
}

; nuw: below 2^24 a product by 255 fits in 32 bits, so the flag changes nothing
define i32 @mul_nuw_masked(i32 %x) {
  %m = and i32 %x, 16777215
  %r = mul nuw i32 %m, 255
  ret i32 %r
}

define i32 @mul_masked(i32 %x) {
  %m = and i32 %x, 16777215
  %r = mul i32 %m, 255
  ret i32 %r
}

; with 2^24 allowed the product by 256 no longer fits: nuw makes it poison
define i32 @mul_nuw_wide(i32 %x) {
  %m = and i32 %x, 33554431
  %r = mul nuw i32 %m, 256
  ret i32 %r
}

define i32 @mul_wide(i32 %x) {
  %m = and i32 %x, 33554431
  %r = mul i32 %m, 256
  ret i32 %r
}

; nsw on i8: -128 * -1 overflows, every other value times -1 fits
define i8 @mul_nsw_neg1(i8 %x) {
  %r = mul nsw i8 %x, -1
  ret i8 %r
}

define i8 @mul_nsw_neg1_guarded(i8 %x) {
  %c = icmp eq i8 %x, -128
  %y = select i1 %c, i8 0, i8 %x
  %r = mul nsw i8 %y, -1
  ret i8 %r
}

define i8 @neg_guarded(i8 %x) {
  %c = icmp eq i8 %x, -128
  %y = select i1 %c, i8 0, i8 %x
  %r = sub i8 0, %y
  ret i8 %r
}

; a product of two variables commutes (i8, so the solver stays quick)
define i8 @mul_ab(i8 %a, i8 %b) {
  %r = mul i8 %a, %b
  ret i8 %r
}

define i8 @mul_ba(i8 %a, i8 %b) {
  %r = mul i8 %b, %a
  ret i8 %r
}

define i8 @mul_ab_plus_a(i8 %a, i8 %b) {
  %b1 = add i8 %b, 1
  %r = mul i8 %a, %b1
  ret i8 %r
}

define i8 @mul_ab_add_a(i8 %a, i8 %b) {
  %p = mul i8 %a, %b
  %r = add i8 %p, %a
  ret i8 %r
}

; nuw nsw on two variables: 7 * 15 = 105 fits both ways, 15 * 15 = 225 is unsigned but not signed
define i8 @mul_both_small(i8 %a, i8 %b) {
  %x = and i8 %a, 7
  %y = and i8 %b, 15
  %r = mul nuw nsw i8 %x, %y
  ret i8 %r
}

define i8 @mul_small(i8 %a, i8 %b) {
  %x = and i8 %a, 7
  %y = and i8 %b, 15
  %r = mul i8 %x, %y
  ret i8 %r
}

define i8 @mul_both_over(i8 %a, i8 %b) {
  %x = and i8 %a, 15
  %y = and i8 %b, 15
  %r = mul nuw nsw i8 %x, %y
  ret i8 %r
}

define i8 @mul_over(i8 %a, i8 %b) {
  %x = and i8 %a, 15
  %y = and i8 %b, 15
  %r = mul i8 %x, %y
  ret i8 %r
}

define i8 @mul_nuw_only_over(i8 %a, i8 %b) {
  %x = and i8 %a, 15
  %y = and i8 %b, 15
  %r = mul nuw i8 %x, %y
  ret i8 %r
}

; a * b = b * a at 64 bits: the shift-and-add circuits differ, and no CDCL solver proves this in
; seconds (test/e2e-checked.sh uses it for a run that must stop at the time limit)
define i64 @mul_ab64(i64 %a, i64 %b) {
  %r = mul i64 %a, %b
  ret i64 %r
}

define i64 @mul_ba64(i64 %a, i64 %b) {
  %r = mul i64 %b, %a
  ret i64 %r
}
