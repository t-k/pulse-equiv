; Hand-written fixtures for pequiv. Every function here is accepted by llvm-as.
target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"

; ---- loads and pointer offsets ----
define i32 @ret_b0(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = zext i8 %2 to i32
  ret i32 %3
}

define i32 @ret_b0_gep(ptr noundef readonly captures(none) %0) local_unnamed_addr {
  %2 = getelementptr inbounds nuw i8, ptr %0, i64 0
  %3 = load i8, ptr %2, align 1, !tbaa !0
  %4 = zext i8 %3 to i32
  ret i32 %4
}

define i32 @ret_b1(ptr %0) {
  %2 = getelementptr inbounds i8, ptr %0, i64 1
  %3 = load i8, ptr %2, align 1
  %4 = zext i8 %3 to i32
  ret i32 %4
}

define i32 @load_tail_ok(ptr %0) {
  %2 = getelementptr inbounds i8, ptr %0, i64 8
  %3 = load i64, ptr %2, align 1
  %4 = trunc i64 %3 to i32
  ret i32 %4
}

define i32 @load_tail_bytes(ptr %0) {
  %2 = getelementptr inbounds i8, ptr %0, i64 8
  %3 = load i32, ptr %2, align 1
  ret i32 %3
}

define i32 @load_past_end(ptr %0) {
  %2 = getelementptr i8, ptr %0, i64 9
  %3 = load i64, ptr %2, align 1
  %4 = trunc i64 %3 to i32
  ret i32 %4
}

define i32 @load_past_end_unreached(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = icmp ult i8 %2, 0
  br i1 %3, label %4, label %8

4:
  %5 = getelementptr i8, ptr %0, i64 16
  %6 = load i8, ptr %5, align 1
  %7 = zext i8 %6 to i32
  br label %8

8:
  %9 = phi i32 [ %7, %4 ], [ 5, %1 ]
  ret i32 %9
}

define i32 @ret_five(ptr %0) {
  ret i32 5
}

; ---- cttz and poison ----
define i32 @cttz_guarded(ptr %0) {
  %2 = load i64, ptr %0, align 1
  %3 = icmp eq i64 %2, 0
  %4 = tail call range(i64 0, 65) i64 @llvm.cttz.i64(i64 range(i64 1, 0) %2, i1 true)
  %5 = trunc nuw nsw i64 %4 to i32
  %6 = select i1 %3, i32 64, i32 %5
  ret i32 %6
}

define i32 @cttz_plain(ptr %0) {
  %2 = load i64, ptr %0, align 1
  %3 = call i64 @llvm.cttz.i64(i64 %2, i1 false)
  %4 = trunc i64 %3 to i32
  ret i32 %4
}

define i32 @cttz_unguarded(ptr %0) {
  %2 = load i64, ptr %0, align 1
  %3 = call i64 @llvm.cttz.i64(i64 %2, i1 true)
  %4 = trunc i64 %3 to i32
  ret i32 %4
}

define i32 @cttz_wrong_zero(ptr %0) {
  %2 = load i64, ptr %0, align 1
  %3 = icmp eq i64 %2, 0
  %4 = call i64 @llvm.cttz.i64(i64 %2, i1 true)
  %5 = trunc i64 %4 to i32
  %6 = select i1 %3, i32 63, i32 %5
  ret i32 %6
}

define i32 @branch_on_poison(ptr %0) {
  %2 = load i64, ptr %0, align 1
  %3 = call i64 @llvm.cttz.i64(i64 %2, i1 true)
  %4 = icmp eq i64 %3, 3
  br i1 %4, label %5, label %6

5:
  ret i32 1

6:
  ret i32 1
}

define i32 @ret_one(ptr %0) {
  ret i32 1
}

define i32 @cttz_result_range_bad(ptr %0) {
  %2 = load i64, ptr %0, align 1
  %3 = call range(i64 0, 64) i64 @llvm.cttz.i64(i64 %2, i1 false)
  %4 = trunc i64 %3 to i32
  ret i32 %4
}

define i32 @cttz_arg_range_bad(ptr %0) {
  %2 = load i64, ptr %0, align 1
  %3 = call i64 @llvm.cttz.i64(i64 range(i64 1, 0) %2, i1 false)
  %4 = trunc i64 %3 to i32
  ret i32 %4
}

; ---- return range attribute ----
define range(i32 0, 17) i32 @ret_range_bad(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = zext i8 %2 to i32
  ret i32 %3
}

define range(i32 0, 17) i32 @ret_range_ok(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = and i8 %2, 15
  %4 = zext i8 %3 to i32
  ret i32 %4
}

define i32 @ret_low_nibble(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = zext i8 %2 to i32
  %4 = and i32 %3, 15
  ret i32 %4
}

; ---- lane order: first negative byte of two ----
define i32 @first_neg2_vec(ptr %0) {
  %2 = load <2 x i8>, ptr %0, align 1
  %3 = icmp slt <2 x i8> %2, zeroinitializer
  %4 = bitcast <2 x i1> %3 to i2
  %5 = call i2 @llvm.cttz.i2(i2 %4, i1 false)
  %6 = zext i2 %5 to i32
  ret i32 %6
}

define i32 @first_neg2_scalar(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = icmp slt i8 %2, 0
  br i1 %3, label %9, label %4

4:
  %5 = getelementptr inbounds nuw i8, ptr %0, i64 1
  %6 = load i8, ptr %5, align 1
  %7 = icmp slt i8 %6, 0
  %8 = select i1 %7, i32 1, i32 2
  br label %9

9:
  %10 = phi i32 [ 0, %1 ], [ %8, %4 ]
  ret i32 %10
}

define i32 @first_neg2_scalar_swapped(ptr %0) {
  %2 = getelementptr inbounds nuw i8, ptr %0, i64 1
  %3 = load i8, ptr %2, align 1
  %4 = icmp slt i8 %3, 0
  br i1 %4, label %5, label %6

5:
  ret i32 1

6:
  %7 = load i8, ptr %0, align 1
  %8 = icmp slt i8 %7, 0
  br i1 %8, label %9, label %10

9:
  ret i32 0

10:
  ret i32 2
}

; ---- bitcast across lane widths (the shape of NEON vshrn) ----
define i32 @narrow_vec(ptr %0) {
  %2 = load <4 x i8>, ptr %0, align 1
  %3 = bitcast <4 x i8> %2 to <2 x i16>
  %4 = lshr <2 x i16> %3, splat (i16 4)
  %5 = trunc <2 x i16> %4 to <2 x i8>
  %6 = bitcast <2 x i8> %5 to i16
  %7 = zext i16 %6 to i32
  ret i32 %7
}

define i32 @narrow_scalar(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = getelementptr i8, ptr %0, i64 1
  %4 = load i8, ptr %3, align 1
  %5 = getelementptr i8, ptr %0, i64 2
  %6 = load i8, ptr %5, align 1
  %7 = getelementptr i8, ptr %0, i64 3
  %8 = load i8, ptr %7, align 1
  %9 = lshr i8 %2, 4
  %10 = shl i8 %4, 4
  %11 = or disjoint i8 %9, %10
  %12 = lshr i8 %6, 4
  %13 = shl i8 %8, 4
  %14 = or i8 %12, %13
  %15 = zext i8 %11 to i32
  %16 = zext i8 %14 to i32
  %17 = shl nuw nsw i32 %16, 8
  %18 = or disjoint i32 %15, %17
  ret i32 %18
}

define i32 @narrow_scalar_swapped(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = getelementptr i8, ptr %0, i64 1
  %4 = load i8, ptr %3, align 1
  %5 = getelementptr i8, ptr %0, i64 2
  %6 = load i8, ptr %5, align 1
  %7 = getelementptr i8, ptr %0, i64 3
  %8 = load i8, ptr %7, align 1
  %9 = lshr i8 %4, 4
  %10 = shl i8 %2, 4
  %11 = or i8 %9, %10
  %12 = lshr i8 %6, 4
  %13 = shl i8 %8, 4
  %14 = or i8 %12, %13
  %15 = zext i8 %11 to i32
  %16 = zext i8 %14 to i32
  %17 = shl i32 %16, 8
  %18 = or i32 %15, %17
  ret i32 %18
}

; ---- explicit vector constant, sext of a mask, vector select ----
define i32 @vec_const_weights(ptr %0) {
  %2 = load <4 x i8>, ptr %0, align 1
  %3 = and <4 x i8> %2, <i8 1, i8 2, i8 4, i8 8>
  %4 = icmp ne <4 x i8> %3, zeroinitializer
  %5 = bitcast <4 x i1> %4 to i4
  %6 = zext i4 %5 to i32
  ret i32 %6
}

define i32 @vec_const_weights_scalar(ptr %0) {
  %2 = load i32, ptr %0, align 1
  %3 = and i32 %2, 1
  %4 = lshr i32 %2, 8
  %5 = and i32 %4, 2
  %6 = lshr i32 %2, 16
  %7 = and i32 %6, 4
  %8 = lshr i32 %2, 24
  %9 = and i32 %8, 8
  %10 = or i32 %3, %5
  %11 = or i32 %10, %7
  %12 = or i32 %11, %9
  ret i32 %12
}

define i32 @vec_select_max(ptr %0) {
  %2 = load <2 x i8>, ptr %0, align 1
  %3 = getelementptr i8, ptr %0, i64 2
  %4 = load <2 x i8>, ptr %3, align 1
  %5 = icmp ugt <2 x i8> %2, %4
  %6 = select <2 x i1> %5, <2 x i8> %2, <2 x i8> %4
  %7 = bitcast <2 x i8> %6 to i16
  %8 = zext i16 %7 to i32
  ret i32 %8
}

define i32 @vec_select_max_sext(ptr %0) {
  %2 = load <2 x i8>, ptr %0, align 1
  %3 = getelementptr i8, ptr %0, i64 2
  %4 = load <2 x i8>, ptr %3, align 1
  %5 = icmp ugt <2 x i8> %2, %4
  %6 = sext <2 x i1> %5 to <2 x i8>
  %7 = and <2 x i8> %2, %6
  %8 = xor <2 x i8> %6, splat (i8 -1)
  %9 = and <2 x i8> %4, %8
  %10 = or <2 x i8> %7, %9
  %11 = bitcast <2 x i8> %10 to i16
  %12 = zext i16 %11 to i32
  ret i32 %12
}

define i32 @vec_select_min(ptr %0) {
  %2 = load <2 x i8>, ptr %0, align 1
  %3 = getelementptr i8, ptr %0, i64 2
  %4 = load <2 x i8>, ptr %3, align 1
  %5 = icmp ult <2 x i8> %2, %4
  %6 = select <2 x i1> %5, <2 x i8> %2, <2 x i8> %4
  %7 = bitcast <2 x i8> %6 to i16
  %8 = zext i16 %7 to i32
  ret i32 %8
}

; ---- casts ----
define i32 @sext_b0(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = sext i8 %2 to i32
  ret i32 %3
}

define i32 @zext_nneg_b0(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = zext nneg i8 %2 to i32
  ret i32 %3
}

define i32 @zext_nneg_masked(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = and i8 %2, 127
  %4 = zext nneg i8 %3 to i32
  ret i32 %4
}

define i32 @zext_masked(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = zext i8 %2 to i32
  %4 = and i32 %3, 127
  ret i32 %4
}

define i32 @trunc_nuw_raw(ptr %0) {
  %2 = load i64, ptr %0, align 1
  %3 = trunc nuw i64 %2 to i32
  ret i32 %3
}

define i32 @trunc_nsw_raw(ptr %0) {
  %2 = load i64, ptr %0, align 1
  %3 = trunc nsw i64 %2 to i32
  ret i32 %3
}

define i32 @trunc_nuw_masked(ptr %0) {
  %2 = load i64, ptr %0, align 1
  %3 = and i64 %2, 4294967295
  %4 = trunc nuw i64 %3 to i32
  ret i32 %4
}

define i32 @trunc_plain(ptr %0) {
  %2 = load i64, ptr %0, align 1
  %3 = trunc i64 %2 to i32
  ret i32 %3
}

; ---- integer argument shared by both sides ----
define i32 @pick_select(ptr %0, i1 zeroext %1) {
  %3 = load i8, ptr %0, align 1
  %4 = getelementptr i8, ptr %0, i64 1
  %5 = load i8, ptr %4, align 1
  %6 = select i1 %1, i8 %3, i8 %5
  %7 = zext i8 %6 to i32
  ret i32 %7
}

define i32 @pick_branch(ptr %0, i1 zeroext %1) {
  br i1 %1, label %3, label %5

3:
  %4 = load i8, ptr %0, align 1
  br label %8

5:
  %6 = getelementptr i8, ptr %0, i64 1
  %7 = load i8, ptr %6, align 1
  br label %8

8:
  %9 = phi i8 [ %4, %3 ], [ %7, %5 ]
  %10 = zext i8 %9 to i32
  ret i32 %10
}

define i32 @pick_branch_inverted(ptr %0, i1 zeroext %1) {
  br i1 %1, label %5, label %3

3:
  %4 = load i8, ptr %0, align 1
  br label %8

5:
  %6 = getelementptr i8, ptr %0, i64 1
  %7 = load i8, ptr %6, align 1
  br label %8

8:
  %9 = phi i8 [ %4, %3 ], [ %7, %5 ]
  %10 = zext i8 %9 to i32
  ret i32 %10
}

; ---- different return type ----
define i64 @ret_i64(ptr %0) {
  ret i64 5
}

declare i64 @llvm.cttz.i64(i64, i1 immarg)
declare i2 @llvm.cttz.i2(i2, i1 immarg)

!0 = !{!1, !1, i64 0}
!1 = !{!"omnipotent char", !2, i64 0}
!2 = !{!"Simple C/C++ TBAA"}

; ---- switch and freeze ----
define i32 @classify_switch(ptr %0) {
  %2 = load i8, ptr %0, align 1
  switch i8 %2, label %5 [
    i8 0, label %3
    i8 47, label %3
    i8 92, label %4
  ]

3:
  ret i32 1

4:
  ret i32 2

5:
  ret i32 0
}

define i32 @classify_chain(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = icmp eq i8 %2, 0
  %4 = icmp eq i8 %2, 47
  %5 = or i1 %3, %4
  %6 = icmp eq i8 %2, 92
  %7 = select i1 %6, i32 2, i32 0
  %8 = select i1 %5, i32 1, i32 %7
  ret i32 %8
}

define i32 @classify_chain_wrong_case(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = icmp eq i8 %2, 0
  %4 = icmp eq i8 %2, 46
  %5 = or i1 %3, %4
  %6 = icmp eq i8 %2, 92
  %7 = select i1 %6, i32 2, i32 0
  %8 = select i1 %5, i32 1, i32 %7
  ret i32 %8
}

define i32 @switch_default_shared(ptr %0) {
  %2 = load i8, ptr %0, align 1
  switch i8 %2, label %other [
    i8 7, label %other
    i8 9, label %nine
  ]

other:
  %r = phi i32 [ 0, %1 ], [ 0, %1 ]
  ret i32 %r

nine:
  ret i32 1
}

define i32 @is_nine(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = icmp eq i8 %2, 9
  %4 = zext i1 %3 to i32
  ret i32 %4
}

define i32 @switch_on_poison(ptr %0) {
  %2 = load i64, ptr %0, align 1
  %3 = call i64 @llvm.cttz.i64(i64 %2, i1 true)
  switch i64 %3, label %4 [
    i64 1, label %5
  ]

4:
  ret i32 1

5:
  ret i32 1
}

define i32 @freeze_defined(ptr %0) {
  %2 = load i64, ptr %0, align 1
  %3 = freeze i64 %2
  %4 = call i64 @llvm.cttz.i64(i64 %3, i1 false)
  %5 = trunc i64 %4 to i32
  ret i32 %5
}

define i32 @freeze_poison(ptr %0) {
  %2 = load i64, ptr %0, align 1
  %3 = call i64 @llvm.cttz.i64(i64 %2, i1 true)
  %4 = freeze i64 %3
  %5 = trunc i64 %4 to i32
  ret i32 %5
}

define i32 @freeze_poison_masked(ptr %0) {
  %2 = load i64, ptr %0, align 1
  %3 = call i64 @llvm.cttz.i64(i64 %2, i1 true)
  %4 = freeze i64 %3
  %5 = trunc i64 %4 to i32
  %6 = and i32 %5, 0
  ret i32 %6
}

define i32 @ret_zero(ptr %0) {
  ret i32 0
}

; ---- limits that must still be accepted ----
define i32 @max_lanes(ptr %0) {
  %2 = load <64 x i8>, ptr %0, align 1
  %3 = icmp slt <64 x i8> %2, zeroinitializer
  %4 = bitcast <64 x i1> %3 to i64
  %5 = call i64 @llvm.cttz.i64(i64 %4, i1 false)
  %6 = trunc i64 %5 to i32
  ret i32 %6
}

define i32 @max_const(ptr %0) {
  %2 = load i64, ptr %0, align 1
  %3 = add i64 %2, 18446744073709551615
  %4 = add i64 %3, 1
  %5 = trunc i64 %4 to i32
  ret i32 %5
}

define i32 @far_gep_unread(ptr %0) {
  %2 = getelementptr i8, ptr %0, i64 4096
  ret i32 5
}

define i32 @last_byte(ptr %0) {
  %2 = getelementptr i8, ptr %0, i64 4095
  %3 = load i8, ptr %2, align 1
  %4 = zext i8 %3 to i32
  ret i32 %4
}

define i32 @switch_single_case(ptr %0) {
  %2 = load i8, ptr %0, align 1
  switch i8 %2, label %other [
    i8 9, label %nine
  ]

other:
  ret i32 0

nine:
  ret i32 1
}
