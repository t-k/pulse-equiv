#!/usr/bin/env bash
# Build one function pair from a row of verification/pict/binop_pairs.tsv.
#
#   gen-binop-case.sh OP SHAPE FLAG RHS CFG REL OUT_A OUT_B
#
# Writes the two modules (function @f in each) and prints the expected verdict, which
# follows from the row alone:
#   - a poison-generating flag, or a shift by an unconstrained input, can be violated and the
#     result reaches the return value, so the verdict is UndefinedA;
#   - otherwise "same" pairs are OracleEqual and "mutated" pairs (B flips bit 0 of the result)
#     are NotEqual.
set -euo pipefail
op=$1 shape=$2 flag=$3 rhs=$4 cfg=$5 rel=$6 out_a=$7 out_b=$8

case "$shape" in
  i8) ty=i8; const=3 ;;
  i32) ty=i32; const=3 ;;
  i64) ty=i64; const=3 ;;
  i128) ty=i128; const=3 ;;
  v16i8) ty='<16 x i8>'; const='splat (i8 3)'; lanes=16 ;;
  v8i16) ty='<8 x i16>'; const='splat (i16 3)'; lanes=8 ;;
  *) echo "unknown shape $shape" >&2; exit 2 ;;
esac
flag_text=""
[ "$flag" = none ] || flag_text="$flag "
# The intrinsics are calls: umax_sat-style names map to llvm.<op> with the dot restored,
# and the type suffix is the shape (i8, v16i8, ...).
intrinsic=""
case "$op" in
  umax|umin|smax|smin|uadd_sat|usub_sat|sadd_sat|ssub_sat) intrinsic="llvm.${op/_/.}.$shape" ;;
esac
apply() { # DST OPERAND
  if [ -n "$intrinsic" ]; then
    echo "  $1 = call $ty @$intrinsic($ty %x, $ty $2)"
  else
    echo "  $1 = $op $flag_text$ty %x, $2"
  fi
}

emit() { # $1 = mutated|same
  echo 'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"'
  echo
  echo 'define i32 @f(ptr %0) {'
  echo "  %x = load $ty, ptr %0, align 1"
  if [ "$rhs" = input ]; then
    echo '  %yp = getelementptr i8, ptr %0, i64 16'
    echo "  %y = load $ty, ptr %yp, align 1"
    operand='%y'
  else
    operand=$const
  fi
  if [ "$cfg" = diamond ]; then
    echo '  %cp = getelementptr i8, ptr %0, i64 15'
    echo '  %cb = load i8, ptr %cp, align 1'
    echo '  %c = icmp slt i8 %cb, 0'
    echo '  br i1 %c, label %then, label %join'
    echo
    echo 'then:'
    apply %r "$operand"
    echo '  br label %join'
    echo
    echo 'join:'
    echo "  %m = phi $ty [ %r, %then ], [ %x, %1 ]"
  else
    apply %m "$operand"
  fi
  case "$shape" in
    i8) echo '  %o = zext i8 %m to i32' ;;
    i32) echo '  %o = or i32 %m, 0' ;;
    i64) echo '  %o = trunc i64 %m to i32' ;;
    i128) echo '  %o = trunc i128 %m to i32' ;;
    *)
      echo "  %nz = icmp ne $ty %m, zeroinitializer"
      echo "  %bits = bitcast <$lanes x i1> %nz to i$lanes"
      echo "  %o = zext i$lanes %bits to i32" ;;
  esac
  if [ "$1" = mutated ]; then
    echo '  %flipped = xor i32 %o, 1'
    echo '  ret i32 %flipped'
  else
    echo '  ret i32 %o'
  fi
  echo '}'
  if [ -n "$intrinsic" ]; then
    echo
    echo "declare $ty @$intrinsic($ty, $ty)"
  fi
}

emit same > "$out_a"
emit "$rel" > "$out_b"

is_shift=0
case "$op" in shl|lshr|ashr) is_shift=1 ;; esac
if [ "$flag" != none ] || { [ "$is_shift" = 1 ] && [ "$rhs" = input ]; }; then
  echo UndefinedA
elif [ "$rel" = same ]; then
  echo OracleEqual
else
  echo NotEqual
fi
