; NEON TBL (PEquiv.Sem.tbl_lanes). The buffer holds the tables, then the index; results are
; returned as one wide integer (lane 0 lowest).
target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"

; Two tables, looked up at once.
define i128 @tbl2(ptr %p) {
  %t0 = load <16 x i8>, ptr %p, align 1
  %q1 = getelementptr inbounds i8, ptr %p, i64 16
  %t1 = load <16 x i8>, ptr %q1, align 1
  %q2 = getelementptr inbounds i8, ptr %p, i64 32
  %i = load <16 x i8>, ptr %q2, align 1
  %r = call <16 x i8> @llvm.aarch64.neon.tbl2.v16i8(<16 x i8> %t0, <16 x i8> %t1, <16 x i8> %i)
  %w = bitcast <16 x i8> %r to i128
  ret i128 %w
}

; The same, one table at a time: an index of the second table is 16 too large for it, and an
; index of the first wraps past 240 when 16 is taken off, so each lookup gives 0 where the other
; one hits.
define i128 @tbl2_split(ptr %p) {
  %t0 = load <16 x i8>, ptr %p, align 1
  %q1 = getelementptr inbounds i8, ptr %p, i64 16
  %t1 = load <16 x i8>, ptr %q1, align 1
  %q2 = getelementptr inbounds i8, ptr %p, i64 32
  %i = load <16 x i8>, ptr %q2, align 1
  %a = call <16 x i8> @llvm.aarch64.neon.tbl1.v16i8(<16 x i8> %t0, <16 x i8> %i)
  %j = sub <16 x i8> %i, splat (i8 16)
  %b = call <16 x i8> @llvm.aarch64.neon.tbl1.v16i8(<16 x i8> %t1, <16 x i8> %j)
  %r = or <16 x i8> %a, %b
  %w = bitcast <16 x i8> %r to i128
  ret i128 %w
}

; Off by one: the second table is read one byte too early.
define i128 @tbl2_split_off(ptr %p) {
  %t0 = load <16 x i8>, ptr %p, align 1
  %q1 = getelementptr inbounds i8, ptr %p, i64 16
  %t1 = load <16 x i8>, ptr %q1, align 1
  %q2 = getelementptr inbounds i8, ptr %p, i64 32
  %i = load <16 x i8>, ptr %q2, align 1
  %a = call <16 x i8> @llvm.aarch64.neon.tbl1.v16i8(<16 x i8> %t0, <16 x i8> %i)
  %j = sub <16 x i8> %i, splat (i8 15)
  %b = call <16 x i8> @llvm.aarch64.neon.tbl1.v16i8(<16 x i8> %t1, <16 x i8> %j)
  %r = or <16 x i8> %a, %b
  %w = bitcast <16 x i8> %r to i128
  ret i128 %w
}

; Eight index lanes into one table.
define i64 @tbl1_d(ptr %p) {
  %t = load <16 x i8>, ptr %p, align 1
  %q = getelementptr inbounds i8, ptr %p, i64 16
  %i = load <8 x i8>, ptr %q, align 1
  %r = call <8 x i8> @llvm.aarch64.neon.tbl1.v8i8(<16 x i8> %t, <8 x i8> %i)
  %w = bitcast <8 x i8> %r to i64
  ret i64 %w
}

; A poison table (a shift by the lane width) poisons the result, even where no lane reads it.
define i64 @tbl1_d_poison_table(ptr %p) {
  %q = getelementptr inbounds i8, ptr %p, i64 16
  %i = load <8 x i8>, ptr %q, align 1
  %m = and <8 x i8> %i, splat (i8 128)
  %t = load <16 x i8>, ptr %p, align 1
  %bad = shl <16 x i8> %t, splat (i8 8)
  %r = call <8 x i8> @llvm.aarch64.neon.tbl1.v8i8(<16 x i8> %bad, <8 x i8> %m)
  %w = bitcast <8 x i8> %r to i64
  ret i64 %w
}

; Index lanes of 128 and more select 0.
define i64 @tbl1_d_high(ptr %p) {
  %q = getelementptr inbounds i8, ptr %p, i64 16
  %i = load <8 x i8>, ptr %q, align 1
  %m = or <8 x i8> %i, splat (i8 128)
  %t = load <16 x i8>, ptr %p, align 1
  %r = call <8 x i8> @llvm.aarch64.neon.tbl1.v8i8(<16 x i8> %t, <8 x i8> %m)
  %w = bitcast <8 x i8> %r to i64
  ret i64 %w
}

define i64 @zero64(ptr %p) {
  ret i64 0
}

; Not the instruction: a TBX (which keeps the destination lane past the end) and a result type
; that no TBL has.
define i64 @tbx1_d(ptr %p) {
  %t = load <16 x i8>, ptr %p, align 1
  %q = getelementptr inbounds i8, ptr %p, i64 16
  %i = load <8 x i8>, ptr %q, align 1
  %r = call <8 x i8> @llvm.aarch64.neon.tbx1.v8i8(<8 x i8> %i, <16 x i8> %t, <8 x i8> %i)
  %w = bitcast <8 x i8> %r to i64
  ret i64 %w
}

define i32 @tbl1_v4(ptr %p) {
  %t = load <16 x i8>, ptr %p, align 1
  %q = getelementptr inbounds i8, ptr %p, i64 16
  %i = load <4 x i8>, ptr %q, align 1
  %r = call <4 x i8> @llvm.aarch64.neon.tbl1.v4i8(<16 x i8> %t, <4 x i8> %i)
  %w = bitcast <4 x i8> %r to i32
  ret i32 %w
}

define i64 @tbl5_d(ptr %p) {
  %t = load <16 x i8>, ptr %p, align 1
  %q = getelementptr inbounds i8, ptr %p, i64 16
  %i = load <8 x i8>, ptr %q, align 1
  %r = call <8 x i8> @llvm.aarch64.neon.tbl5.v8i8(<16 x i8> %t, <16 x i8> %t, <16 x i8> %t, <16 x i8> %t, <16 x i8> %t, <8 x i8> %i)
  %w = bitcast <8 x i8> %r to i64
  ret i64 %w
}

declare <16 x i8> @llvm.aarch64.neon.tbl1.v16i8(<16 x i8>, <16 x i8>)
declare <8 x i8> @llvm.aarch64.neon.tbl1.v8i8(<16 x i8>, <8 x i8>)
declare <16 x i8> @llvm.aarch64.neon.tbl2.v16i8(<16 x i8>, <16 x i8>, <16 x i8>)
declare <8 x i8> @llvm.aarch64.neon.tbx1.v8i8(<8 x i8>, <16 x i8>, <8 x i8>)
declare <4 x i8> @llvm.aarch64.neon.tbl1.v4i8(<16 x i8>, <4 x i8>)
declare <8 x i8> @llvm.aarch64.neon.tbl5.v8i8(<16 x i8>, <16 x i8>, <16 x i8>, <16 x i8>, <16 x i8>, <8 x i8>)
