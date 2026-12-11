target datalayout = "e-p:64:64:64:32"

; 32-bit pointer indices: refused.
define i32 @ok(ptr %p) {
  ret i32 5
}
