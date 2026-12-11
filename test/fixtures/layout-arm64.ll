target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"

; The arm64 layout clang writes: accepted.
define i32 @ok(ptr %p) {
  ret i32 5
}
