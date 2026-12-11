target datalayout = "e-i32:64"

; i32 aligned to 8 bytes is padded to 8: refused.
define i32 @ok(ptr %p) {
  ret i32 5
}
