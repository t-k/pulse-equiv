target datalayout = "e-i256:256"

; i128 takes the alignment of i256 (32 bytes) and is padded: refused.
define i32 @ok(ptr %p) {
  ret i32 5
}
