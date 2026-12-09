; Big-endian module: lane order and load byte order differ, so pequiv refuses it.
target datalayout = "E-m:e-i64:64-n32:64-S128"

define i32 @ok(ptr %0) {
  ret i32 5
}
