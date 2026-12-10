target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"

; Pointer comparisons on the checked path: within the buffer they compare offsets;
; past it the address could have wrapped, so the comparison is outside the subset.

define i32 @near(ptr %0) {
  %2 = getelementptr inbounds i8, ptr %0, i64 3
  %3 = icmp ult ptr %0, %2
  %4 = zext i1 %3 to i32
  ret i32 %4
}

define i32 @far(ptr %0) {
  %2 = getelementptr i8, ptr %0, i64 100
  %3 = icmp ult ptr %0, %2
  %4 = zext i1 %3 to i32
  ret i32 %4
}

define i32 @one(ptr %0) {
  ret i32 1
}
