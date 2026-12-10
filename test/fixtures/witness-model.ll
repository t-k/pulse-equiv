; Two functions that differ only when received + chunk_len wraps (a resumable-upload step and its
; 128-bit specification, with a selector argument). CaDiCaL 3 leaves variables out of the model it
; prints unless --modelalllits is given; here the offset bits were missing, so the witness read
; them as 0 and the replay failed (Unknown instead of NotEqual). test/e2e-checked.sh.
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx14.0.0"

define noundef i64 @step_wrapping(i64 noundef %0, i64 noundef %1, i64 noundef %2, i64 noundef %3, i32 noundef %4) local_unnamed_addr {
  %6 = icmp eq i64 %1, %0
  %7 = add i64 %2, %0
  %8 = icmp ugt i64 %7, %3
  %9 = select i1 %8, i64 %0, i64 %7
  %10 = select i1 %8, i64 2, i64 0
  %11 = select i1 %6, i64 %9, i64 %0
  %12 = select i1 %6, i64 %10, i64 1
  %13 = and i32 %4, 1
  %14 = icmp eq i32 %13, 0
  %15 = select i1 %14, i64 %12, i64 %11
  ret i64 %15
}

define i64 @step_spec(i64 noundef %0, i64 noundef %1, i64 noundef %2, i64 noundef %3, i32 noundef %4) local_unnamed_addr {
  %6 = icmp eq i64 %1, %0
  br i1 %6, label %7, label %15

7:                                                ; preds = %5
  %8 = zext i64 %1 to i128
  %9 = zext i64 %2 to i128
  %10 = add nuw nsw i128 %9, %8
  %11 = zext i64 %3 to i128
  %12 = icmp samesign ugt i128 %10, %11
  %13 = select i1 %12, i64 0, i64 %2
  %14 = select i1 %12, i64 2, i64 0
  br label %15

15:                                               ; preds = %7, %5
  %16 = phi i64 [ 1, %5 ], [ %14, %7 ]
  %17 = phi i64 [ 0, %5 ], [ %13, %7 ]
  %18 = add i64 %17, %0
  %19 = and i32 %4, 1
  %20 = icmp eq i32 %19, 0
  %21 = select i1 %20, i64 %16, i64 %18
  ret i64 %21
}
