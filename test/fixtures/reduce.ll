; llvm.vector.reduce.* on <4 x i8>, each compared with a scalar fold written by hand.
; Every function here is accepted by llvm-as.
target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"

define i32 @red_add(ptr %0) {
  %2 = load <4 x i8>, ptr %0, align 1
  %3 = call i8 @llvm.vector.reduce.add.v4i8(<4 x i8> %2)
  %4 = zext i8 %3 to i32
  ret i32 %4
}

define i32 @chain_add(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = getelementptr inbounds i8, ptr %0, i64 1
  %4 = load i8, ptr %3, align 1
  %5 = getelementptr inbounds i8, ptr %0, i64 2
  %6 = load i8, ptr %5, align 1
  %7 = getelementptr inbounds i8, ptr %0, i64 3
  %8 = load i8, ptr %7, align 1
  %9 = add i8 %2, %4
  %10 = add i8 %9, %6
  %11 = add i8 %10, %8
  %12 = zext i8 %11 to i32
  ret i32 %12
}

define i32 @red_and(ptr %0) {
  %2 = load <4 x i8>, ptr %0, align 1
  %3 = call i8 @llvm.vector.reduce.and.v4i8(<4 x i8> %2)
  %4 = zext i8 %3 to i32
  ret i32 %4
}

define i32 @chain_and(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = getelementptr inbounds i8, ptr %0, i64 1
  %4 = load i8, ptr %3, align 1
  %5 = getelementptr inbounds i8, ptr %0, i64 2
  %6 = load i8, ptr %5, align 1
  %7 = getelementptr inbounds i8, ptr %0, i64 3
  %8 = load i8, ptr %7, align 1
  %9 = and i8 %2, %4
  %10 = and i8 %9, %6
  %11 = and i8 %10, %8
  %12 = zext i8 %11 to i32
  ret i32 %12
}

define i32 @red_or(ptr %0) {
  %2 = load <4 x i8>, ptr %0, align 1
  %3 = call i8 @llvm.vector.reduce.or.v4i8(<4 x i8> %2)
  %4 = zext i8 %3 to i32
  ret i32 %4
}

define i32 @chain_or(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = getelementptr inbounds i8, ptr %0, i64 1
  %4 = load i8, ptr %3, align 1
  %5 = getelementptr inbounds i8, ptr %0, i64 2
  %6 = load i8, ptr %5, align 1
  %7 = getelementptr inbounds i8, ptr %0, i64 3
  %8 = load i8, ptr %7, align 1
  %9 = or i8 %2, %4
  %10 = or i8 %9, %6
  %11 = or i8 %10, %8
  %12 = zext i8 %11 to i32
  ret i32 %12
}

define i32 @red_xor(ptr %0) {
  %2 = load <4 x i8>, ptr %0, align 1
  %3 = call i8 @llvm.vector.reduce.xor.v4i8(<4 x i8> %2)
  %4 = zext i8 %3 to i32
  ret i32 %4
}

define i32 @chain_xor(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = getelementptr inbounds i8, ptr %0, i64 1
  %4 = load i8, ptr %3, align 1
  %5 = getelementptr inbounds i8, ptr %0, i64 2
  %6 = load i8, ptr %5, align 1
  %7 = getelementptr inbounds i8, ptr %0, i64 3
  %8 = load i8, ptr %7, align 1
  %9 = xor i8 %2, %4
  %10 = xor i8 %9, %6
  %11 = xor i8 %10, %8
  %12 = zext i8 %11 to i32
  ret i32 %12
}

define i32 @red_umax(ptr %0) {
  %2 = load <4 x i8>, ptr %0, align 1
  %3 = call i8 @llvm.vector.reduce.umax.v4i8(<4 x i8> %2)
  %4 = zext i8 %3 to i32
  ret i32 %4
}

define i32 @chain_umax(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = getelementptr inbounds i8, ptr %0, i64 1
  %4 = load i8, ptr %3, align 1
  %5 = getelementptr inbounds i8, ptr %0, i64 2
  %6 = load i8, ptr %5, align 1
  %7 = getelementptr inbounds i8, ptr %0, i64 3
  %8 = load i8, ptr %7, align 1
  %9 = icmp ult i8 %2, %4
  %10 = select i1 %9, i8 %4, i8 %2
  %11 = icmp ult i8 %10, %6
  %12 = select i1 %11, i8 %6, i8 %10
  %13 = icmp ult i8 %12, %8
  %14 = select i1 %13, i8 %8, i8 %12
  %15 = zext i8 %14 to i32
  ret i32 %15
}

define i32 @red_umin(ptr %0) {
  %2 = load <4 x i8>, ptr %0, align 1
  %3 = call i8 @llvm.vector.reduce.umin.v4i8(<4 x i8> %2)
  %4 = zext i8 %3 to i32
  ret i32 %4
}

define i32 @chain_umin(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = getelementptr inbounds i8, ptr %0, i64 1
  %4 = load i8, ptr %3, align 1
  %5 = getelementptr inbounds i8, ptr %0, i64 2
  %6 = load i8, ptr %5, align 1
  %7 = getelementptr inbounds i8, ptr %0, i64 3
  %8 = load i8, ptr %7, align 1
  %9 = icmp ult i8 %4, %2
  %10 = select i1 %9, i8 %4, i8 %2
  %11 = icmp ult i8 %6, %10
  %12 = select i1 %11, i8 %6, i8 %10
  %13 = icmp ult i8 %8, %12
  %14 = select i1 %13, i8 %8, i8 %12
  %15 = zext i8 %14 to i32
  ret i32 %15
}

define i32 @red_smax(ptr %0) {
  %2 = load <4 x i8>, ptr %0, align 1
  %3 = call i8 @llvm.vector.reduce.smax.v4i8(<4 x i8> %2)
  %4 = zext i8 %3 to i32
  ret i32 %4
}

define i32 @chain_smax(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = getelementptr inbounds i8, ptr %0, i64 1
  %4 = load i8, ptr %3, align 1
  %5 = getelementptr inbounds i8, ptr %0, i64 2
  %6 = load i8, ptr %5, align 1
  %7 = getelementptr inbounds i8, ptr %0, i64 3
  %8 = load i8, ptr %7, align 1
  %9 = icmp slt i8 %2, %4
  %10 = select i1 %9, i8 %4, i8 %2
  %11 = icmp slt i8 %10, %6
  %12 = select i1 %11, i8 %6, i8 %10
  %13 = icmp slt i8 %12, %8
  %14 = select i1 %13, i8 %8, i8 %12
  %15 = zext i8 %14 to i32
  ret i32 %15
}

define i32 @red_smin(ptr %0) {
  %2 = load <4 x i8>, ptr %0, align 1
  %3 = call i8 @llvm.vector.reduce.smin.v4i8(<4 x i8> %2)
  %4 = zext i8 %3 to i32
  ret i32 %4
}

define i32 @chain_smin(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = getelementptr inbounds i8, ptr %0, i64 1
  %4 = load i8, ptr %3, align 1
  %5 = getelementptr inbounds i8, ptr %0, i64 2
  %6 = load i8, ptr %5, align 1
  %7 = getelementptr inbounds i8, ptr %0, i64 3
  %8 = load i8, ptr %7, align 1
  %9 = icmp slt i8 %4, %2
  %10 = select i1 %9, i8 %4, i8 %2
  %11 = icmp slt i8 %6, %10
  %12 = select i1 %11, i8 %6, i8 %10
  %13 = icmp slt i8 %8, %12
  %14 = select i1 %13, i8 %8, i8 %12
  %15 = zext i8 %14 to i32
  ret i32 %15
}

define i32 @flip_smax(ptr %0) {
  %2 = load <4 x i8>, ptr %0, align 1
  %3 = xor <4 x i8> %2, splat (i8 -128)
  %4 = call i8 @llvm.vector.reduce.umax.v4i8(<4 x i8> %3)
  %5 = xor i8 %4, -128
  %6 = zext i8 %5 to i32
  ret i32 %6
}

define i32 @flip_smin(ptr %0) {
  %2 = load <4 x i8>, ptr %0, align 1
  %3 = xor <4 x i8> %2, splat (i8 -128)
  %4 = call i8 @llvm.vector.reduce.umin.v4i8(<4 x i8> %3)
  %5 = xor i8 %4, -128
  %6 = zext i8 %5 to i32
  ret i32 %6
}

; Lane 2 is shifted by 9 >= 8, so it is poison and so is the reduction.
define i32 @red_umax_poison_lane(ptr %0) {
  %2 = load <4 x i8>, ptr %0, align 1
  %3 = shl <4 x i8> %2, <i8 0, i8 0, i8 9, i8 0>
  %4 = call i8 @llvm.vector.reduce.umax.v4i8(<4 x i8> %3)
  %5 = zext i8 %4 to i32
  ret i32 %5
}

; The poison lane is masked off before the reduction by a select: defined again.
define i32 @red_umax_poison_masked(ptr %0) {
  %2 = load <4 x i8>, ptr %0, align 1
  %3 = shl <4 x i8> %2, <i8 0, i8 0, i8 9, i8 0>
  %4 = select <4 x i1> <i1 true, i1 true, i1 false, i1 true>, <4 x i8> %3, <4 x i8> zeroinitializer
  %5 = call i8 @llvm.vector.reduce.umax.v4i8(<4 x i8> %4)
  %6 = zext i8 %5 to i32
  ret i32 %6
}

; umax over lanes 0, 1, 3 written by hand, for the masked form above.
define i32 @chain_umax_013(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = getelementptr inbounds i8, ptr %0, i64 1
  %4 = load i8, ptr %3, align 1
  %5 = getelementptr inbounds i8, ptr %0, i64 3
  %6 = load i8, ptr %5, align 1
  %7 = icmp ult i8 %2, %4
  %8 = select i1 %7, i8 %4, i8 %2
  %9 = icmp ult i8 %8, %6
  %10 = select i1 %9, i8 %6, i8 %8
  %11 = zext i8 %10 to i32
  ret i32 %11
}

declare i8 @llvm.vector.reduce.add.v4i8(<4 x i8>)
declare i8 @llvm.vector.reduce.and.v4i8(<4 x i8>)
declare i8 @llvm.vector.reduce.or.v4i8(<4 x i8>)
declare i8 @llvm.vector.reduce.xor.v4i8(<4 x i8>)
declare i8 @llvm.vector.reduce.umax.v4i8(<4 x i8>)
declare i8 @llvm.vector.reduce.umin.v4i8(<4 x i8>)
declare i8 @llvm.vector.reduce.smax.v4i8(<4 x i8>)
declare i8 @llvm.vector.reduce.smin.v4i8(<4 x i8>)
