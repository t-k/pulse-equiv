; Functions pequiv must refuse instead of guessing a meaning.
target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"

define i32 @ok(ptr %0) {
  ret i32 5
}

define i32 @has_loop(ptr %0) {
  br label %2

2:
  %3 = phi i32 [ 0, %1 ], [ %4, %2 ]
  %4 = add i32 %3, 1
  %5 = icmp eq i32 %4, 16
  br i1 %5, label %6, label %2

6:
  ret i32 5
}

define i32 @has_store(ptr %0) {
  store i8 0, ptr %0, align 1
  ret i32 5
}

define i32 @calls_unknown(ptr %0) {
  %2 = call i32 @mystery(ptr %0)
  ret i32 5
}

define i32 @uses_undef(ptr %0) {
  %2 = add i32 undef, 5
  ret i32 5
}

define i32 @uses_poison(ptr %0) {
  %2 = add i32 poison, 5
  ret i32 5
}

define i32 @aligned_load(ptr %0) {
  %2 = load i32, ptr %0, align 32
  ret i32 5
}

define i32 @param_deref(ptr dereferenceable(16) %0) {
  ret i32 5
}

define i32 @variable_gep(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = zext i8 %2 to i64
  %4 = getelementptr i8, ptr %0, i64 %3
  ret i32 5
}

; the result is not used, but a zero divisor is undefined behaviour all the same
define i32 @has_udiv(ptr %0) {
  %2 = load i32, ptr %0, align 1
  %3 = udiv i32 5, %2
  ret i32 5
}

define i32 @div_vec(ptr %0) {
  %2 = load <2 x i32>, ptr %0, align 1
  %3 = udiv <2 x i32> %2, <i32 3, i32 5>
  %4 = extractelement <2 x i32> %3, i64 0
  ret i32 %4
}

define i32 @urem_exact(ptr %0) {
  %2 = load i32, ptr %0, align 1
  %3 = urem exact i32 %2, 4
  ret i32 %3
}

define i32 @load_range_md(ptr %0) {
  %2 = load i8, ptr %0, align 1, !range !0
  ret i32 5
}

define i32 @has_freeze(ptr %0) {
  %2 = freeze ptr %0
  ret i32 5
}

define i32 @wide_int(ptr %0) {
  %2 = load i256, ptr %0, align 1
  ret i32 5
}

define i32 @two_pointers(ptr %0, ptr %1) {
  ret i32 5
}

define i32 @undefined_value(ptr %0) {
  ret i32 %7
}

define i32 @type_confusion(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = add i32 %2, 1
  ret i32 5
}

define i32 @ends_unreachable(ptr %0) {
  unreachable
}

declare i32 @mystery(ptr)

!0 = !{i8 0, i8 2}

define i32 @quoted_value(ptr %0) {
  %"my value" = load i8, ptr %0, align 1
  ret i32 5
}

; ---- malformed or out-of-limit input (not all of these are valid LLVM IR) ----
define i32 @empty_block(ptr %0) {
  br label %a

a:

b:
  ret i32 5
}

define i32 @code_after_terminator(ptr %0) {
  ret i32 5
  %2 = load i8, ptr %0, align 1
}

define i32 @missing_terminator(ptr %0) {
  %2 = load i8, ptr %0, align 1
}

define i32 @duplicate_label(ptr %0) {
  br label %a

a:
  br label %b

b:
  ret i32 5

a:
  ret i32 6
}

define i32 @duplicate_value(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %2 = load i8, ptr %0, align 1
  ret i32 5
}

define i32 @duplicate_case(ptr %0) {
  %2 = load i8, ptr %0, align 1
  switch i8 %2, label %a [
    i8 1, label %a
    i8 2, label %b
    i8 2, label %a
  ]

a:
  ret i32 5

b:
  ret i32 6
}

define i32 @int_129(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = zext i8 %2 to i129
  ret i32 5
}

define i32 @lanes_65(ptr %0) {
  %2 = load <65 x i8>, ptr %0, align 1
  ret i32 5
}

define i32 @lanes_0(ptr %0) {
  %2 = load <0 x i8>, ptr %0, align 1
  ret i32 5
}

define i32 @const_too_big(ptr %0) {
  %2 = load i64, ptr %0, align 1
  %3 = add i64 %2, 18446744073709551616
  ret i32 5
}

define i32 @phi_from_stranger(ptr %0) {
  br label %a

a:
  br label %b

b:
  %x = phi i32 [ 5, %1 ]
  ret i32 %x
}

define i32 @pointer_as_int(ptr %0) {
  %2 = add i32 %0, 1
  ret i32 5
}

define i32 @vector_as_int(ptr %0) {
  %2 = load <2 x i8>, ptr %0, align 1
  %3 = zext i16 %2 to i32
  ret i32 5
}

define i32 @zext_same_width(ptr %0) {
  %2 = load i32, ptr %0, align 1
  %3 = zext i32 %2 to i32
  ret i32 5
}

define i32 @trunc_same_width(ptr %0) {
  %2 = load i32, ptr %0, align 1
  %3 = trunc i32 %2 to i32
  ret i32 5
}

define i32 @gep_too_far(ptr %0) {
  %2 = getelementptr i8, ptr %0, i64 4097
  ret i32 5
}

define i32 @trailing_garbage(ptr %0) {
  %2 = load i8, ptr %0, align 1 extra
  ret i32 5
}

; Vector reductions the semantics does not model, and malformed ones.
define i32 @reduce_mul(ptr %0) {
  %2 = load <4 x i8>, ptr %0, align 1
  %3 = call i8 @llvm.vector.reduce.mul.v4i8(<4 x i8> %2)
  %4 = zext i8 %3 to i32
  ret i32 %4
}

define i32 @reduce_wrong_suffix(ptr %0) {
  %2 = load <4 x i8>, ptr %0, align 1
  %3 = call i8 @llvm.vector.reduce.umax.v8i8(<4 x i8> %2)
  %4 = zext i8 %3 to i32
  ret i32 %4
}

define i32 @reduce_ranged(ptr %0) {
  %2 = load <4 x i8>, ptr %0, align 1
  %3 = call range(i8 0, 10) i8 @llvm.vector.reduce.umax.v4i8(<4 x i8> %2)
  %4 = zext i8 %3 to i32
  ret i32 %4
}

define i32 @reduce_wider_result(ptr %0) {
  %2 = load <4 x i8>, ptr %0, align 1
  %3 = call i16 @llvm.vector.reduce.umax.v4i8(<4 x i8> %2)
  %4 = zext i16 %3 to i32
  ret i32 %4
}

; A variable GEP index is only modelled by the checked path.
define i32 @gep_variable(ptr %0, i64 %1) {
  %3 = getelementptr inbounds nuw i8, ptr %0, i64 %1
  %4 = load i8, ptr %3, align 1
  %5 = zext i8 %4 to i32
  ret i32 %5
}

; nuw without inbounds depends on the buffer's address.
define i32 @gep_nuw_only(ptr %0) {
  %2 = getelementptr nuw i8, ptr %0, i64 1
  %3 = load i8, ptr %2, align 1
  %4 = zext i8 %3 to i32
  ret i32 %4
}

; A fastcc internal function is analysed like any other body.
define internal fastcc i32 @fast_five(ptr %0) unnamed_addr {
  ret i32 5
}

define i32 @five_captures_address(ptr noundef readonly captures(address) %0) {
  ret i32 5
}

; captures(address_is_null): the body may compare the pointer with null and nothing more
; (clang writes it for a function that checks its buffer for NULL).
define i32 @five_captures_null(ptr noundef readonly captures(address_is_null) %0) {
  ret i32 5
}

define i32 @five_captures_provenance(ptr captures(provenance) %0) {
  ret i32 5
}

; Pointer comparisons and pointer phis are in the checked path only.
define i32 @ptr_icmp(ptr %0) {
  %2 = getelementptr inbounds i8, ptr %0, i64 1
  %3 = icmp ult ptr %0, %2
  %4 = zext i1 %3 to i32
  ret i32 %4
}

define i32 @ptr_icmp_signed(ptr %0) {
  %2 = getelementptr inbounds i8, ptr %0, i64 1
  %3 = icmp slt ptr %0, %2
  %4 = zext i1 %3 to i32
  ret i32 %4
}

define i32 @ptr_icmp_samesign(ptr %0) {
  %2 = getelementptr inbounds i8, ptr %0, i64 1
  %3 = icmp samesign ult ptr %0, %2
  %4 = zext i1 %3 to i32
  ret i32 %4
}

define i32 @ptr_phi(ptr %0) {
  %2 = getelementptr inbounds i8, ptr %0, i64 1
  br label %3

3:
  %4 = phi ptr [ %2, %1 ]
  %5 = load i8, ptr %4, align 1
  %6 = zext i8 %5 to i32
  ret i32 %6
}

define i32 @bswap_i8(ptr %0) {
  %2 = load i8, ptr %0, align 1
  %3 = call i8 @llvm.bswap.i8(i8 %2)
  %4 = zext i8 %3 to i32
  ret i32 %4
}

; A range attribute is taken on scalar call results only.
define i32 @ctpop_range(ptr %0) {
  %2 = load <4 x i32>, ptr %0, align 1
  %3 = call range(i32 0, 33) <4 x i32> @llvm.ctpop.v4i32(<4 x i32> %2)
  %4 = extractelement <4 x i32> %3, i64 0
  ret i32 %4
}

define i32 @fshl_vector(ptr %0) {
  %2 = load <4 x i32>, ptr %0, align 1
  %3 = call <4 x i32> @llvm.fshl.v4i32(<4 x i32> %2, <4 x i32> %2, <4 x i32> splat (i32 3))
  %4 = extractelement <4 x i32> %3, i64 0
  ret i32 %4
}

define i32 @ucmp_i1(ptr %0) {
  %2 = load i32, ptr %0, align 1
  %3 = call i1 @llvm.ucmp.i1.i32(i32 %2, i32 7)
  %4 = zext i1 %3 to i32
  ret i32 %4
}

define i32 @ucmp_wrong_suffix(ptr %0) {
  %2 = load i32, ptr %0, align 1
  %3 = call i32 @llvm.ucmp.i32.i64(i32 %2, i32 7)
  ret i32 %3
}

define i32 @fshl_arg_type(ptr %0) {
  %2 = load i32, ptr %0, align 1
  %3 = zext i32 %2 to i64
  %4 = call i32 @llvm.fshl.i32(i32 %2, i64 %3, i32 3)
  ret i32 %4
}

; CRC instructions with the wrong data type, and with the wrong result type.
define i32 @crc_bad_data(i32 %0, i8 %1) {
  %3 = call i32 @llvm.aarch64.crc32cb(i32 %0, i8 %1)
  ret i32 %3
}

define i64 @crc_bad_result(i64 %0, i64 %1) {
  %3 = call i64 @llvm.aarch64.crc32cx(i64 %0, i64 %1)
  ret i64 %3
}

declare <4 x i32> @llvm.ctpop.v4i32(<4 x i32>)
