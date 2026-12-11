target datalayout = "e-i96:256"

; i128 takes the alignment of the widest entry, i96 (32 bytes), and is padded: refused.
define i32 @ok(ptr %p) {
  ret i32 5
}
