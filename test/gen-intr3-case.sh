#!/usr/bin/env bash
# Build one function pair from a row of verification/pict/intr3.tsv.
#
#   gen-intr3-case.sh OP SHAPE ARG CFG REL OUT_A OUT_B
#
# Writes the two modules (function @f in each, reading a 48-byte buffer: x at 0, y at 16,
# z at 32) and prints the expected verdict, which follows from the row alone:
#   - llvm.abs with is_int_min_poison on a read value can be poison and the result reaches
#     the return value, so the verdict is UndefinedA;
#   - otherwise "same" pairs are OracleEqual and "mutated" pairs (B flips bit 0 of the
#     result) are NotEqual.
set -euo pipefail
op=$1 shape=$2 arg=$3 cfg=$4 rel=$5 out_a=$6 out_b=$7

lanes=1
case "$shape" in
  i8|i16|i32|i64|i128) ty=$shape; elt=$shape; const=13 ;;
  v8i16) ty='<8 x i16>'; elt=i16; lanes=8; const='splat (i16 13)' ;;
  v4i32) ty='<4 x i32>'; elt=i32; lanes=4; const='splat (i32 13)' ;;
  *) echo "unknown shape $shape" >&2; exit 2 ;;
esac
suffix=$shape
# ucmp/scmp results: i2 is the smallest LLVM accepts; the others vary the width.
case "$shape" in
  i8) res=i8 ;; i16) res=i2 ;; i32) res=i32 ;; i64) res=i32 ;; *) res=i8 ;;
esac

decl=""
apply() { # DST: compute DST (of type ty) from %x, %y, %z
  local d=$1
  case "$op" in
    bswap|ctpop)
      decl="declare $ty @llvm.$op.$suffix($ty)"
      if [ "$arg" = const ]; then
        echo "  ${d}c = call $ty @llvm.$op.$suffix($ty $const)"
        echo "  $d = xor $ty ${d}c, %x"
      else
        echo "  $d = call $ty @llvm.$op.$suffix($ty %x)"
      fi ;;
    abs_false|abs_true)
      local flag=${op#abs_}
      decl="declare $ty @llvm.abs.$suffix($ty, i1)"
      if [ "$arg" = const ]; then
        echo "  ${d}c = call $ty @llvm.abs.$suffix($ty $const, i1 $flag)"
        echo "  $d = xor $ty ${d}c, %x"
      else
        echo "  $d = call $ty @llvm.abs.$suffix($ty %x, i1 $flag)"
      fi ;;
    fshl|fshr)
      decl="declare $ty @llvm.$op.$suffix($ty, $ty, $ty)"
      case "$arg" in
        input) echo "  $d = call $ty @llvm.$op.$suffix($ty %x, $ty %y, $ty %z)" ;;
        const) echo "  $d = call $ty @llvm.$op.$suffix($ty %x, $ty %y, $ty $const)" ;;
        rot) echo "  $d = call $ty @llvm.$op.$suffix($ty %x, $ty %x, $ty %y)" ;;
      esac ;;
    ucmp|scmp)
      decl="declare $res @llvm.$op.$res.$suffix($ty, $ty)"
      local second='%y'
      [ "$arg" = const ] && second=$const
      echo "  ${d}c = call $res @llvm.$op.$res.$suffix($ty %x, $ty $second)"
      if [ "$res" = "$ty" ]; then
        echo "  $d = xor $ty ${d}c, %x"
      else
        echo "  ${d}w = sext $res ${d}c to $ty"
        echo "  $d = xor $ty ${d}w, %x"
      fi ;;
    *) echo "unknown op $op" >&2; exit 2 ;;
  esac
}

emit() { # $1 = mutated|same
  echo 'target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"'
  echo
  echo 'define i32 @f(ptr %0) {'
  echo "  %x = load $ty, ptr %0, align 1"
  echo '  %yp = getelementptr i8, ptr %0, i64 16'
  echo "  %y = load $ty, ptr %yp, align 1"
  echo '  %zp = getelementptr i8, ptr %0, i64 32'
  echo "  %z = load $ty, ptr %zp, align 1"
  if [ "$cfg" = diamond ]; then
    echo '  %cp = getelementptr i8, ptr %0, i64 47'
    echo '  %cb = load i8, ptr %cp, align 1'
    echo '  %c = icmp slt i8 %cb, 0'
    echo '  br i1 %c, label %then, label %join'
    echo
    echo 'then:'
    apply %r
    echo '  br label %join'
    echo
    echo 'join:'
    echo "  %m = phi $ty [ %r, %then ], [ %x, %1 ]"
  else
    apply %m
  fi
  case "$shape" in
    i8|i16) echo "  %o = zext $ty %m to i32" ;;
    i32) echo '  %o = or i32 %m, 0' ;;
    i64|i128) echo "  %o = trunc $ty %m to i32" ;;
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
  echo
  echo "$decl"
}

emit same > "$out_a"
emit "$rel" > "$out_b"

if [ "$op" = abs_true ] && [ "$arg" = input ]; then
  echo UndefinedA
elif [ "$rel" = same ]; then
  echo OracleEqual
else
  echo NotEqual
fi
