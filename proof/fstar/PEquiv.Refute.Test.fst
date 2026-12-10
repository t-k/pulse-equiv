(* The refuter on concrete inputs, checked by the normaliser. Undefined behaviour on a side, or two
   different values, refute the pair; a side that is outside the subset (Stuck) refutes nothing,
   since the semantics says nothing about it there. *)
module PEquiv.Refute.Test

open PEquiv.IR
open PEquiv.Sem
open PEquiv.Sem.Test
module R = PEquiv.Refute

let ult = f_pcmp false false Ult no_flags
let uge = f_pcmp false false Uge no_flags
let ult_samesign = f_pcmp false false Ult same_sign

(* Both sides return 1. *)
let _ = assert_norm (R.refutes 4 ult ult 1 gep_mem (at_idx 1) [] [] == false)
(* 1 against 0. *)
let _ = assert_norm (R.refutes 4 ult uge 1 gep_mem (at_idx 1) [] [] == true)
(* Both sides load one past the end: undefined, so the pair is not equivalent. *)
let _ = assert_norm (R.refutes 4 (f_gepv true true) (f_gepv true true) 1 gep_mem (at_idx 2) [] [] == true)
(* The same function compares a pointer two past the end: Stuck on both sides. *)
let _ = assert_norm (R.refutes 4 ult ult 1 gep_mem (at_idx 5) [] [] == false)
let _ = assert_norm (R.stuck_on 4 ult ult 1 gep_mem (at_idx 5) [] [] == true)
(* A returns 1; B's samesign comparison of pointers is outside the subset. *)
let _ = assert_norm (R.refutes 4 ult ult_samesign 1 gep_mem (at_idx 1) [] [] == false)
let _ = assert_norm (R.stuck_on 4 ult ult_samesign 1 gep_mem (at_idx 1) [] [] == true)
let _ = assert_norm (R.stuck_on 4 ult_samesign ult 1 gep_mem (at_idx 1) [] [] == true)
(* Undefined behaviour is not Stuck. *)
let _ = assert_norm (R.stuck_on 4 (f_gepv true true) (f_gepv true true) 1 gep_mem (at_idx 2) [] [] == false)
let _ = assert_norm (R.stuck_on 4 ult uge 1 gep_mem (at_idx 1) [] [] == false)
