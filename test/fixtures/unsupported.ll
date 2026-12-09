; Functions pequiv must refuse instead of guessing a meaning.
target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"

define i32 @ok(ptr %0) {
  ret i32 5
}

define i32 @has_loop(ptr %0) {
  br label %2

2:
  %3 = phi i32 [ 0, %1 ], [ %4, %2 ]
  %4 = add i32 %3, 1
  %5 = icmp eq i32 %4, 16
  br i1 %5, label %6, label %2

6:
  ret i32 5
}

define i32 @has_store(ptr %0) {
  store i8 0, ptr %0, align 1
  ret i32 5
}

define i32 @calls_unknown(ptr %0) {
  %2 = call i32 @mystery(ptr %0)
  ret i32 5
}

define i32 @uses_undef(ptr %0) {
  %2 = add i32 undef, 5
  ret i32 5
}

define i32 @uses_poison(ptr %0) {
  %2 = add i32 poison, 5
  ret i32 5
}

define i32 @aligned_load(ptr %0) {
  %2 = load i32, ptr %0, align 4
  ret i32 5
}

define i32 @param_deref(ptr dereferenceable(16) %0) {
  ret i32 5
}

define i32 @variable_gep(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = zext i8 %2 to i64
  %4 = getelementptr i8, ptr %0, i64 %3
  ret i32 5
}

define i32 @has_udiv(ptr %0) {
  %2 = load i32, ptr %0, align 1
  %3 = udiv i32 5, %2
  ret i32 5
}

define i32 @load_range_md(ptr %0) {
  %2 = load i8, ptr %0, align 1, !range !0
  ret i32 5
}

define i32 @has_freeze(ptr %0) {
  %2 = freeze ptr %0
  ret i32 5
}

define i32 @wide_int(ptr %0) {
  %2 = load i128, ptr %0, align 1
  ret i32 5
}

define i32 @two_pointers(ptr %0, ptr %1) {
  ret i32 5
}

define i32 @undefined_value(ptr %0) {
  ret i32 %7
}

define i32 @type_confusion(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = add i32 %2, 1
  ret i32 5
}

define i32 @ends_unreachable(ptr %0) {
  unreachable
}

declare i32 @mystery(ptr)

!0 = !{i8 0, i8 2}

define i32 @quoted_value(ptr %0) {
  %"my value" = load i8, ptr %0, align 1
  ret i32 5
}
