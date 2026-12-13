target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"

define void @encode_u32_le(ptr writeonly initializes((0, 4)) %out, i32 %x) memory(argmem: write) {
  store i32 %x, ptr %out, align 1
  ret void
}
