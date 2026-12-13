target datalayout = "e-m:o-i64:64-i128:128-n32:64-S128"

define i1 @f64_lt(ptr %_p, double %a, double %b) {
  %c = fcmp olt double %a, %b
  %x = bitcast double %a to i64
  %z = fcmp oeq double %b, 0x8000000000000000
  %r = or i1 %c, %z
  ret i1 %r
}
