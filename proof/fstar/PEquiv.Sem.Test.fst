(* Concrete evaluations that pin the semantics down. Each one is computed by
   the F* normaliser, so a change in PEquiv.Sem that alters a result fails here. *)
module PEquiv.Sem.Test

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Sem

let nsw : flags = { no_flags with nsw = true }
let nuw : flags = { no_flags with nuw = true }
let exact : flags = { no_flags with exact = true }
let disjoint : flags = { no_flags with disjoint = true }
let nneg : flags = { no_flags with nneg = true }
let samesign : flags = { no_flags with samesign = true }

(* ---- scalar operations ---- *)
let _ = assert_norm (bin_scalar Add no_flags 8 255 1 == Some 0)
let _ = assert_norm (bin_scalar Add nuw 8 255 1 == None)
let _ = assert_norm (bin_scalar Add nuw 8 254 1 == Some 255)
let _ = assert_norm (bin_scalar Add nsw 8 127 1 == None)
let _ = assert_norm (bin_scalar Add nsw 8 255 1 == Some 0)
let _ = assert_norm (bin_scalar Sub no_flags 8 0 1 == Some 255)
let _ = assert_norm (bin_scalar Sub nuw 8 0 1 == None)
let _ = assert_norm (bin_scalar Sub nsw 8 128 1 == None)
let _ = assert_norm (bin_scalar Mul no_flags 8 16 17 == Some 16)
let _ = assert_norm (bin_scalar Mul nuw 8 16 16 == None)
let _ = assert_norm (bin_scalar Mul nsw 8 255 255 == Some 1)
let _ = assert_norm (bin_scalar Mul nsw 8 64 2 == None)
let _ = assert_norm (bin_scalar And no_flags 8 204 170 == Some 136)
let _ = assert_norm (bin_scalar Or no_flags 8 204 170 == Some 238)
let _ = assert_norm (bin_scalar Or disjoint 8 204 170 == None)
let _ = assert_norm (bin_scalar Or disjoint 8 240 15 == Some 255)
let _ = assert_norm (bin_scalar Xor no_flags 8 204 170 == Some 102)
let _ = assert_norm (bin_scalar Shl no_flags 8 129 1 == Some 2)
let _ = assert_norm (bin_scalar Shl no_flags 8 1 8 == None)
let _ = assert_norm (bin_scalar Shl no_flags 8 1 7 == Some 128)
let _ = assert_norm (bin_scalar Shl nuw 8 129 1 == None)
let _ = assert_norm (bin_scalar Shl nsw 8 64 1 == None)
let _ = assert_norm (bin_scalar Shl nsw 8 255 1 == Some 254)
let _ = assert_norm (bin_scalar LShr no_flags 8 128 7 == Some 1)
let _ = assert_norm (bin_scalar LShr no_flags 8 128 8 == None)
let _ = assert_norm (bin_scalar LShr exact 8 3 1 == None)
let _ = assert_norm (bin_scalar LShr exact 8 4 1 == Some 2)
let _ = assert_norm (bin_scalar AShr no_flags 8 128 7 == Some 255)
let _ = assert_norm (bin_scalar AShr no_flags 8 255 1 == Some 255)
let _ = assert_norm (bin_scalar AShr no_flags 8 64 1 == Some 32)
let _ = assert_norm (bin_scalar AShr exact 8 129 1 == None)

let _ = assert_norm (cmp_scalar Ugt no_flags 8 255 1 == Some 1)
let _ = assert_norm (cmp_scalar Sgt no_flags 8 255 1 == Some 0)
let _ = assert_norm (cmp_scalar Slt no_flags 8 128 127 == Some 1)
let _ = assert_norm (cmp_scalar Sle no_flags 8 5 5 == Some 1)
let _ = assert_norm (cmp_scalar Uge no_flags 8 5 6 == Some 0)
let _ = assert_norm (cmp_scalar Ult samesign 8 255 1 == None)
let _ = assert_norm (cmp_scalar Ult samesign 8 1 2 == Some 1)

let _ = assert_norm (cast_scalar ZExt no_flags 8 32 255 == Some 255)
let _ = assert_norm (cast_scalar ZExt nneg 8 32 255 == None)
let _ = assert_norm (cast_scalar SExt no_flags 8 16 255 == Some 65535)
let _ = assert_norm (cast_scalar SExt no_flags 8 16 127 == Some 127)
let _ = assert_norm (cast_scalar Trunc no_flags 16 8 513 == Some 1)
let _ = assert_norm (cast_scalar Trunc nuw 16 8 513 == None)
let _ = assert_norm (cast_scalar Trunc nsw 16 8 65535 == Some 255)
let _ = assert_norm (cast_scalar Trunc nsw 16 8 128 == None)

let _ = assert_norm (cttz_scalar 16 false None None 0 == Some 16)
let _ = assert_norm (cttz_scalar 16 true None None 0 == None)
let _ = assert_norm (cttz_scalar 16 true None None 40 == Some 3)

let _ = assert_norm (cttz_scalar 16 false None (Some (0, 17)) 0 == Some 16)
let _ = assert_norm (cttz_scalar 16 false None (Some (0, 16)) 0 == None)
let _ = assert_norm (cttz_scalar 16 false (Some (1, 0)) None 0 == None)
let _ = assert_norm (cttz_scalar 16 false (Some (1, 0)) None 8 == Some 3)
(* A wrapping interval: [250, 5) at width 8 holds 250..255 and 0..4. *)
let _ = assert_norm (in_range 8 (Some (250, 5)) 252 && in_range 8 (Some (250, 5)) 4)
let _ = assert_norm (not (in_range 8 (Some (250, 5)) 5) && not (in_range 8 (Some (250, 5)) 249))

(* ---- programs ---- *)
let orc0 : oracle = fun _ -> 0
let orc7 : oracle = fun _ -> 7
let ptr0 : list value = [VPtr (Some 0)]

(* i32 f(ptr p) { return zext(load i8, p + 1) + 1; } *)
let f_load : func = {
  ret_range = None;
  params = [TPtr];
  blocks = [{
    phis = [];
    body = [IGep 1 true (OReg 0) 1;
            ILoad 2 (TInt 8) (OReg 1);
            ICast 3 ZExt no_flags (TInt 8) (OReg 2) (TInt 32);
            IBin 4 Add no_flags (TInt 32) (OReg 3) (OInt 1)];
    term = TRet (TInt 32) (OReg 4) }] }

let _ = assert_norm (run f_load [5; 7] orc0 1 ptr0 == Ret (VInt (Some 8)))
(* Reading past the end of the buffer is undefined behaviour. *)
let _ = assert_norm (run f_load [5] orc0 1 ptr0 == UB)
let _ = assert_norm (run f_load [5; 7] orc0 0 ptr0 == Timeout)

(* Variable-index GEP: load the byte at p + 2 + idx, idx read as a signed i64. *)
let f_gepv (inb nuw:bool) : func = {
  ret_range = None;
  params = [TPtr; TInt 64];
  blocks = [{
    phis = [];
    body = [IGep 2 true (OReg 0) 2;
            IGepV 3 inb nuw (OReg 2) (TInt 64) (OReg 1);
            ILoad 4 (TInt 8) (OReg 3);
            ICast 5 ZExt no_flags (TInt 8) (OReg 4) (TInt 32)];
    term = TRet (TInt 32) (OReg 5) }] }

let at_idx (i:nat) : list value = [VPtr (Some 0); VInt (Some i)]
let minus1 : nat = pow2 64 - 1
let gep_mem : memory = [5; 7; 9; 11]

let _ = assert_norm (run (f_gepv true true) gep_mem orc0 1 (at_idx 1) == Ret (VInt (Some 11)))
(* One past the end is a valid inbounds pointer, but loading from it is UB. *)
let _ = assert_norm (run (f_gepv true true) gep_mem orc0 1 (at_idx 2) == UB)
(* Two past the end: the inbounds GEP is poison, and so the load is UB. *)
let _ = assert_norm (run (f_gepv true true) gep_mem orc0 1 (at_idx 3) == UB)
(* A negative index: fine with inbounds alone, poison with nuw. *)
let _ = assert_norm (run (f_gepv true false) gep_mem orc0 1 (at_idx minus1) == Ret (VInt (Some 7)))
let _ = assert_norm (run (f_gepv true true) gep_mem orc0 1 (at_idx minus1) == UB)
(* Before the start of the buffer: poison even without inbounds. *)
let _ = assert_norm (run (f_gepv false false) gep_mem orc0 1 (at_idx (pow2 64 - 3)) == UB)
(* Without inbounds a pointer may pass the end, and come back. *)
let f_gep_back : func = {
  ret_range = None;
  params = [TPtr; TInt 64];
  blocks = [{
    phis = [];
    body = [IGepV 2 false false (OReg 0) (TInt 64) (OReg 1);
            IGep 3 false (OReg 2) 0;
            IGepV 4 false false (OReg 3) (TInt 64) (OInt (pow2 64 - 10));
            ILoad 5 (TInt 8) (OReg 4);
            ICast 6 ZExt no_flags (TInt 8) (OReg 5) (TInt 32)];
    term = TRet (TInt 32) (OReg 6) }] }

let _ = assert_norm (run f_gep_back gep_mem orc0 1 (at_idx 11) == Ret (VInt (Some 7)))
(* The same with inbounds on the way out is poison. *)
let _ = assert_norm (run (f_gepv true false) gep_mem orc0 1 (at_idx 10) == UB)

(* Multi-byte loads are little-endian; a vector bitcast keeps lane 0 low. *)
let f_wide : func = {
  ret_range = None;
  params = [TPtr];
  blocks = [{
    phis = [];
    body = [ILoad 1 (TVec 2 8) (OReg 0);
            IBitcast 2 (TVec 2 8) (OReg 1) (TInt 16);
            ILoad 3 (TInt 16) (OReg 0);
            IBin 4 Xor no_flags (TInt 16) (OReg 2) (OReg 3);
            IBin 5 Add no_flags (TInt 16) (OReg 4) (OReg 2)];
    term = TRet (TInt 16) (OReg 5) }] }

let _ = assert_norm (run f_wide [1; 2] orc0 1 ptr0 == Ret (VInt (Some 513)))

(* movemask-style: compare lanes, pack the i1 lanes, count trailing zeros. *)
let f_mask : func = {
  ret_range = None;
  params = [TPtr];
  blocks = [{
    phis = [];
    body = [ILoad 1 (TVec 4 8) (OReg 0);
            ICmp 2 Eq no_flags (TVec 4 8) (OReg 1) (OInt 10);
            IBitcast 3 (TVec 4 1) (OReg 2) (TInt 4);
            ICttz 4 (TInt 4) (OReg 3) true None None];
    term = TRet (TInt 4) (OReg 4) }] }

let _ = assert_norm (run f_mask [1; 2; 10; 10] orc0 1 ptr0 == Ret (VInt (Some 2)))
(* No match: cttz of zero with the poison flag returns poison, not UB. *)
let _ = assert_norm (run f_mask [1; 2; 3; 4] orc0 1 ptr0 == Ret (VInt None))

(* llvm.vector.reduce.*: lanes [5; 200; 3; 7]; 200 is -56 as a signed byte. *)
let f_red (op:redop) : func = {
  ret_range = None;
  params = [TPtr];
  blocks = [{
    phis = [];
    body = [ILoad 1 (TVec 4 8) (OReg 0);
            IReduce 2 op (TVec 4 8) (OReg 1)];
    term = TRet (TInt 8) (OReg 2) }] }

let red_mem : memory = [5; 200; 3; 7]
let _ = assert_norm (run (f_red RUMax) red_mem orc0 1 ptr0 == Ret (VInt (Some 200)))
let _ = assert_norm (run (f_red RUMin) red_mem orc0 1 ptr0 == Ret (VInt (Some 3)))
let _ = assert_norm (run (f_red RSMax) red_mem orc0 1 ptr0 == Ret (VInt (Some 7)))
let _ = assert_norm (run (f_red RSMin) red_mem orc0 1 ptr0 == Ret (VInt (Some 200)))
let _ = assert_norm (run (f_red RAdd) red_mem orc0 1 ptr0 == Ret (VInt (Some 215)))
let _ = assert_norm (run (f_red RAnd) red_mem orc0 1 ptr0 == Ret (VInt (Some 0)))
let _ = assert_norm (run (f_red ROr) red_mem orc0 1 ptr0 == Ret (VInt (Some 207)))
let _ = assert_norm (run (f_red RXor) red_mem orc0 1 ptr0 == Ret (VInt (Some 201)))
(* The sum wraps at the lane width. *)
let _ = assert_norm (run (f_red RAdd) [255; 1; 0; 2] orc0 1 ptr0 == Ret (VInt (Some 2)))

(* One poison lane (a shift by 9 >= 8) poisons the whole reduction. *)
let f_red_poison : func = {
  ret_range = None;
  params = [TPtr];
  blocks = [{
    phis = [];
    body = [ILoad 1 (TVec 4 8) (OReg 0);
            IBin 2 Shl no_flags (TVec 4 8) (OReg 1) (OVec [0; 0; 9; 0]);
            IReduce 3 RUMax (TVec 4 8) (OReg 2)];
    term = TRet (TInt 8) (OReg 3) }] }

let _ = assert_norm (run f_red_poison red_mem orc0 1 ptr0 == Ret (VInt None))

(* A reduction over a scalar is not in the subset. *)
let f_red_scalar : func = {
  ret_range = None;
  params = [TPtr];
  blocks = [{
    phis = [];
    body = [ILoad 1 (TInt 8) (OReg 0);
            IReduce 2 RUMax (TInt 8) (OReg 1)];
    term = TRet (TInt 8) (OReg 2) }] }

let _ = assert_norm (run f_red_scalar red_mem orc0 1 ptr0 == Stuck)

(* A loop: sum the first three bytes. Block 1 is the loop header. *)
let f_loop : func = {
  ret_range = None;
  params = [TPtr];
  blocks = [
    { phis = []; body = []; term = TBr 1 };
    { phis = [{ phi_dst = 1; phi_ty = TInt 8; phi_in = [(0, OInt 0); (1, OReg 5)] };
              { phi_dst = 2; phi_ty = TPtr; phi_in = [(0, OReg 0); (1, OReg 6)] };
              { phi_dst = 3; phi_ty = TInt 8; phi_in = [(0, OInt 0); (1, OReg 7)] }];
      body = [ILoad 4 (TInt 8) (OReg 2);
              IBin 5 Add no_flags (TInt 8) (OReg 1) (OReg 4);
              IGep 6 true (OReg 2) 1;
              IBin 7 Add no_flags (TInt 8) (OReg 3) (OInt 1);
              ICmp 8 Eq no_flags (TInt 8) (OReg 7) (OInt 3)];
      term = TCondBr (OReg 8) 2 1 };
    { phis = []; body = []; term = TRet (TInt 8) (OReg 5) }] }

let _ = assert_norm (run f_loop [10; 20; 30] orc0 5 ptr0 == Ret (VInt (Some 60)))
let _ = assert_norm (run f_loop [10; 20; 30] orc0 4 ptr0 == Timeout)
let _ = assert_norm (run f_loop [10; 20] orc0 5 ptr0 == UB)

(* Phis read the values from before the block: this swaps, it does not copy. *)
let f_swap : func = {
  ret_range = None;
  params = [TInt 8; TInt 8];
  blocks = [
    { phis = []; body = []; term = TBr 1 };
    { phis = [{ phi_dst = 2; phi_ty = TInt 8; phi_in = [(0, OReg 0); (1, OReg 3)] };
              { phi_dst = 3; phi_ty = TInt 8; phi_in = [(0, OReg 1); (1, OReg 2)] };
              { phi_dst = 4; phi_ty = TInt 1; phi_in = [(0, OInt 0); (1, OInt 1)] }];
      body = [];
      term = TCondBr (OReg 4) 2 1 };
    { phis = []; body = [IBin 5 Sub no_flags (TInt 8) (OReg 2) (OReg 3)]; term = TRet (TInt 8) (OReg 5) }] }

let _ = assert_norm (run f_swap [] orc0 5 [VInt (Some 9); VInt (Some 2)] == Ret (VInt (Some 249)))

(* Poison: unobserved it is harmless, branched on it is UB, frozen it is arbitrary. *)
let f_poison (t:terminator) : func = {
  ret_range = None;
  params = [TInt 8];
  blocks = [
    { phis = [];
      body = [IBin 1 Add nuw (TInt 8) (OReg 0) (OInt 1);
              ICmp 2 Eq no_flags (TInt 8) (OReg 1) (OInt 0);
              ISelect 3 (TInt 1) (OInt 1) (TInt 8) (OInt 42) (OReg 1);
              IFreeze 4 (TInt 8) (OReg 1)];
      term = t };
    { phis = []; body = []; term = TRet (TInt 8) (OInt 1) }] }

let a255 : list value = [VInt (Some 255)]
let _ = assert_norm (run (f_poison (TRet (TInt 8) (OReg 1))) [] orc0 2 a255 == Ret (VInt None))
let _ = assert_norm (run (f_poison (TRet (TInt 8) (OReg 3))) [] orc0 2 a255 == Ret (VInt (Some 42)))
let _ = assert_norm (run (f_poison (TCondBr (OReg 2) 1 1)) [] orc0 2 a255 == UB)
let _ = assert_norm (run (f_poison (TSwitch 8 (OReg 1) 1 [(0, 1)])) [] orc0 2 a255 == UB)
let _ = assert_norm (run (f_poison (TRet (TInt 8) (OReg 4))) [] orc7 2 a255 == Ret (VInt (Some 7)))
let _ = assert_norm (run (f_poison (TRet (TInt 8) (OReg 4))) [] orc7 2 [VInt (Some 3)] == Ret (VInt (Some 4)))
let _ = assert_norm (run (f_poison (TSwitch 8 (OReg 0) 0 [(3, 1)])) [] orc0 2 [VInt (Some 3)] == Ret (VInt (Some 1)))

(* Ill-typed programs are Stuck, which is not a defined result. *)
let _ = assert_norm (run (f_poison (TRet (TInt 8) (OReg 9))) [] orc0 2 a255 == Stuck)
let _ = assert_norm (run (f_poison (TRet (TVec 2 8) (OReg 0))) [] orc0 2 a255 == Stuck)
let _ = assert_norm (run (f_poison (TBr 7)) [] orc0 2 a255 == Stuck)

(* A return value outside the function's declared range is poison. *)
let f_ranged : func = { f_load with ret_range = Some (0, 8) }
let _ = assert_norm (run f_ranged [5; 6] orc0 1 ptr0 == Ret (VInt (Some 7)))
let _ = assert_norm (run f_ranged [5; 7] orc0 1 ptr0 == Ret (VInt None))
