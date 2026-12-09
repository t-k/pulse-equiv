; One function per icmp predicate on bytes 0 and 1, plus the operand-swapped twin.
target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"

define i32 @eq_ab(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = getelementptr i8, ptr %0, i64 1
  %4 = load i8, ptr %3, align 1
  %5 = icmp eq i8 %2, %4
  %6 = zext i1 %5 to i32
  ret i32 %6
}

define i32 @ne_ab(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = getelementptr i8, ptr %0, i64 1
  %4 = load i8, ptr %3, align 1
  %5 = icmp ne i8 %2, %4
  %6 = zext i1 %5 to i32
  ret i32 %6
}

define i32 @not_eq_ab(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = getelementptr i8, ptr %0, i64 1
  %4 = load i8, ptr %3, align 1
  %5 = icmp eq i8 %2, %4
  %6 = xor i1 %5, true
  %7 = zext i1 %6 to i32
  ret i32 %7
}

define i32 @ugt_ab(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = getelementptr i8, ptr %0, i64 1
  %4 = load i8, ptr %3, align 1
  %5 = icmp ugt i8 %2, %4
  %6 = zext i1 %5 to i32
  ret i32 %6
}

define i32 @ult_ba(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = getelementptr i8, ptr %0, i64 1
  %4 = load i8, ptr %3, align 1
  %5 = icmp ult i8 %4, %2
  %6 = zext i1 %5 to i32
  ret i32 %6
}

define i32 @uge_ab(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = getelementptr i8, ptr %0, i64 1
  %4 = load i8, ptr %3, align 1
  %5 = icmp uge i8 %2, %4
  %6 = zext i1 %5 to i32
  ret i32 %6
}

define i32 @ule_ba(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = getelementptr i8, ptr %0, i64 1
  %4 = load i8, ptr %3, align 1
  %5 = icmp ule i8 %4, %2
  %6 = zext i1 %5 to i32
  ret i32 %6
}

define i32 @sgt_ab(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = getelementptr i8, ptr %0, i64 1
  %4 = load i8, ptr %3, align 1
  %5 = icmp sgt i8 %2, %4
  %6 = zext i1 %5 to i32
  ret i32 %6
}

define i32 @slt_ba(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = getelementptr i8, ptr %0, i64 1
  %4 = load i8, ptr %3, align 1
  %5 = icmp slt i8 %4, %2
  %6 = zext i1 %5 to i32
  ret i32 %6
}

define i32 @sge_ab(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = getelementptr i8, ptr %0, i64 1
  %4 = load i8, ptr %3, align 1
  %5 = icmp sge i8 %2, %4
  %6 = zext i1 %5 to i32
  ret i32 %6
}

define i32 @sle_ba(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = getelementptr i8, ptr %0, i64 1
  %4 = load i8, ptr %3, align 1
  %5 = icmp sle i8 %4, %2
  %6 = zext i1 %5 to i32
  ret i32 %6
}

define i32 @samesign_ult_ba(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = getelementptr i8, ptr %0, i64 1
  %4 = load i8, ptr %3, align 1
  %5 = icmp samesign ult i8 %4, %2
  %6 = zext i1 %5 to i32
  ret i32 %6
}

define i32 @samesign_ult_masked(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = getelementptr i8, ptr %0, i64 1
  %4 = load i8, ptr %3, align 1
  %5 = and i8 %2, 127
  %6 = and i8 %4, 127
  %7 = icmp samesign ult i8 %6, %5
  %8 = zext i1 %7 to i32
  ret i32 %8
}

define i32 @slt_masked(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = getelementptr i8, ptr %0, i64 1
  %4 = load i8, ptr %3, align 1
  %5 = and i8 %2, 127
  %6 = and i8 %4, 127
  %7 = icmp slt i8 %6, %5
  %8 = zext i1 %7 to i32
  ret i32 %8
}
