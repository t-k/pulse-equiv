; The CRC instructions (PEquiv.Sem.crc_scalar). Each wrapper calls one instruction as clang
; writes it; test/e2e-checked.sh compares them with each other and with bit loops.
target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"

define i32 @arm_crc32b(i32 %0, i32 %1) {
  %3 = call i32 @llvm.aarch64.crc32b(i32 %0, i32 %1)
  ret i32 %3
}

define i32 @arm_crc32h(i32 %0, i32 %1) {
  %3 = call i32 @llvm.aarch64.crc32h(i32 %0, i32 %1)
  ret i32 %3
}

define i32 @arm_crc32w(i32 %0, i32 %1) {
  %3 = call i32 @llvm.aarch64.crc32w(i32 %0, i32 %1)
  ret i32 %3
}

define i32 @arm_crc32x(i32 %0, i64 %1) {
  %3 = call i32 @llvm.aarch64.crc32x(i32 %0, i64 %1)
  ret i32 %3
}

define i32 @arm_crc32cb(i32 %0, i32 %1) {
  %3 = call i32 @llvm.aarch64.crc32cb(i32 %0, i32 %1)
  ret i32 %3
}

define i32 @arm_crc32ch(i32 %0, i32 %1) {
  %3 = call i32 @llvm.aarch64.crc32ch(i32 %0, i32 %1)
  ret i32 %3
}

define i32 @arm_crc32cw(i32 %0, i32 %1) {
  %3 = call i32 @llvm.aarch64.crc32cw(i32 %0, i32 %1)
  ret i32 %3
}

define i32 @arm_crc32cx(i32 %0, i64 %1) {
  %3 = call i32 @llvm.aarch64.crc32cx(i32 %0, i64 %1)
  ret i32 %3
}

define i32 @x86_32_8(i32 %0, i8 %1) {
  %3 = call i32 @llvm.x86.sse42.crc32.32.8(i32 %0, i8 %1)
  ret i32 %3
}

define i32 @x86_32_16(i32 %0, i16 %1) {
  %3 = call i32 @llvm.x86.sse42.crc32.32.16(i32 %0, i16 %1)
  ret i32 %3
}

define i32 @x86_32_32(i32 %0, i32 %1) {
  %3 = call i32 @llvm.x86.sse42.crc32.32.32(i32 %0, i32 %1)
  ret i32 %3
}

define i64 @x86_64_64(i64 %0, i64 %1) {
  %3 = call i64 @llvm.x86.sse42.crc32.64.64(i64 %0, i64 %1)
  ret i64 %3
}

; The ARM byte form takes its byte zero-extended in an i32, as clang passes it.
define i32 @arm_cb_byte(i32 %0, i8 %1) {
  %3 = zext i8 %1 to i32
  %4 = call i32 @llvm.aarch64.crc32cb(i32 %0, i32 %3)
  ret i32 %4
}

define i32 @x86_byte(i32 %0, i8 %1) {
  %3 = call i32 @llvm.x86.sse42.crc32.32.8(i32 %0, i8 %1)
  ret i32 %3
}

; Only the low byte counts: the upper bits of the i32 are ignored.
define i32 @arm_cb_dirty(i32 %0, i8 %1) {
  %3 = zext i8 %1 to i32
  %4 = or i32 %3, 256
  %5 = call i32 @llvm.aarch64.crc32cb(i32 %0, i32 %4)
  ret i32 %5
}

; The x86 64-bit form uses the low 32 bits of its accumulator and returns them zero-extended.
define i64 @x86_q_wide(i64 %0, i64 %1) {
  %3 = call i64 @llvm.x86.sse42.crc32.64.64(i64 %0, i64 %1)
  ret i64 %3
}

define i64 @arm_cx_wide(i64 %0, i64 %1) {
  %3 = trunc i64 %0 to i32
  %4 = call i32 @llvm.aarch64.crc32cx(i32 %3, i64 %1)
  %5 = zext i32 %4 to i64
  ret i64 %5
}

; Two bytes one at a time are the 16-bit form.
define i32 @arm_cb_twice(i32 %0, i16 %1) {
  %3 = zext i16 %1 to i32
  %4 = and i32 %3, 255
  %5 = call i32 @llvm.aarch64.crc32cb(i32 %0, i32 %4)
  %6 = lshr i32 %3, 8
  %7 = call i32 @llvm.aarch64.crc32cb(i32 %5, i32 %6)
  ret i32 %7
}

define i32 @arm_ch(i32 %0, i16 %1) {
  %3 = zext i16 %1 to i32
  %4 = call i32 @llvm.aarch64.crc32ch(i32 %0, i32 %3)
  ret i32 %4
}

; One CRC32C byte step written out: c ^= b; 8 times c = (c >> 1) ^ (poly & -(c & 1)).
define i32 @sw_cb(i32 %0, i8 %1) {
  %3 = zext i8 %1 to i32
  %4 = xor i32 %0, %3

  %5 = and i32 %4, 1
  %6 = sub i32 0, %5
  %7 = and i32 %6, 2197175160
  %8 = lshr i32 %4, 1
  %9 = xor i32 %8, %7
  %10 = and i32 %9, 1
  %11 = sub i32 0, %10
  %12 = and i32 %11, 2197175160
  %13 = lshr i32 %9, 1
  %14 = xor i32 %13, %12
  %15 = and i32 %14, 1
  %16 = sub i32 0, %15
  %17 = and i32 %16, 2197175160
  %18 = lshr i32 %14, 1
  %19 = xor i32 %18, %17
  %20 = and i32 %19, 1
  %21 = sub i32 0, %20
  %22 = and i32 %21, 2197175160
  %23 = lshr i32 %19, 1
  %24 = xor i32 %23, %22
  %25 = and i32 %24, 1
  %26 = sub i32 0, %25
  %27 = and i32 %26, 2197175160
  %28 = lshr i32 %24, 1
  %29 = xor i32 %28, %27
  %30 = and i32 %29, 1
  %31 = sub i32 0, %30
  %32 = and i32 %31, 2197175160
  %33 = lshr i32 %29, 1
  %34 = xor i32 %33, %32
  %35 = and i32 %34, 1
  %36 = sub i32 0, %35
  %37 = and i32 %36, 2197175160
  %38 = lshr i32 %34, 1
  %39 = xor i32 %38, %37
  %40 = and i32 %39, 1
  %41 = sub i32 0, %40
  %42 = and i32 %41, 2197175160
  %43 = lshr i32 %39, 1
  %44 = xor i32 %43, %42
  ret i32 %44
}

; The buffer form of the SMT path (one pointer parameter), which refuses the CRC instructions.
define i32 @buf_cb(ptr %0) {
  %2 = load i32, ptr %0, align 1
  %3 = getelementptr inbounds i8, ptr %0, i64 4
  %4 = load i8, ptr %3, align 1
  %5 = zext i8 %4 to i32
  %6 = call i32 @llvm.aarch64.crc32cb(i32 %2, i32 %5)
  ret i32 %6
}

define i64 @buf_q(ptr %0) {
  %2 = load i64, ptr %0, align 1
  %3 = getelementptr inbounds i8, ptr %0, i64 8
  %4 = load i64, ptr %3, align 1
  %5 = call i64 @llvm.x86.sse42.crc32.64.64(i64 %2, i64 %4)
  ret i64 %5
}
