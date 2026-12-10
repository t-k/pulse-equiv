(* Concrete evaluations of local objects (alloca, store, llvm.lifetime): what a store writes, what a
   load of uninitialized or dead bytes gives, which accesses are undefined, and the bounds of a
   getelementptr from a slot pointer. Each one is computed by the F* normaliser. *)
module PEquiv.Sem.TestSlot

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Sem

let orc0 : oracle = fun _ -> 0
let i8 : ty = TInt 8
let i32 : ty = TInt 32
let i64 : ty = TInt 64
let cell : nat = 100

(* One block that returns register r of type t. *)
let fn (params:list ty) (body:list instr) (t:ty) (r:nat) : func = {
  ret_range = None;
  params = params;
  blocks = [{ phis = []; body = body; term = TRet t (OReg r) }] }

let int (x:nat) : value = VInt (Some x)

(* ---- a store then a load ---- *)

(* x stored as an i64 at offset off of a 32-byte object (align 2^lg), then t loaded from offset at. *)
let f_rw (off lg:nat) (t:ty) (at:nat) : func =
  fn [i64] [IAlloca 1 cell 32 true;
            ISlotGep 2 cell true false (OReg 1) i64 (OInt off);
            IStore cell i64 (OReg 0) (OReg 2) lg;
            ISlotGep 3 cell true false (OReg 1) i64 (OInt at);
            ISlotLoad 4 cell t (OReg 3) 0] t 4

let x0 : nat = 0x0807060504030201

let _ = assert_norm (run (f_rw 0 3 i64 0) [] orc0 1 [int x0] == Ret (int x0))
let _ = assert_norm (run (f_rw 24 3 i64 24) [] orc0 1 [int x0] == Ret (int x0))
(* Little-endian: byte 1 of the stored value. *)
let _ = assert_norm (run (f_rw 0 3 i8 1) [] orc0 1 [int x0] == Ret (int 2))
let _ = assert_norm (run (f_rw 8 3 i32 12) [] orc0 1 [int x0] == Ret (int 0x08070605))
(* A load that takes one byte outside what was written: that byte is uninitialized, so poison. *)
let _ = assert_norm (run (f_rw 8 3 i64 9) [] orc0 1 [int x0] == Ret (VInt None))
let _ = assert_norm (run (f_rw 8 3 i64 0) [] orc0 1 [int x0] == Ret (VInt None))
(* A store past the end, partly past the end, or misaligned is undefined. *)
let _ = assert_norm (run (f_rw 32 0 i8 0) [] orc0 1 [int x0] == UB)
let _ = assert_norm (run (f_rw 25 0 i8 0) [] orc0 1 [int x0] == UB)
let _ = assert_norm (run (f_rw 4 3 i8 4) [] orc0 1 [int x0] == UB)
let _ = assert_norm (run (f_rw 4 2 i8 4) [] orc0 1 [int x0] == Ret (int 1))
(* A load past the end is undefined. *)
let _ = assert_norm (run (f_rw 24 3 i64 25) [] orc0 1 [int x0] == UB)
(* A poison value stores poison bytes. *)
let _ = assert_norm (run (f_rw 0 3 i8 0) [] orc0 1 [VInt None] == Ret (VInt None))

(* Two i32 stores read back as one i64, and a <2 x i32> store read back as an i64. *)
let f_two : func =
  fn [i32; i32] [IAlloca 2 cell 8 true;
                 IStore cell i32 (OReg 0) (OReg 2) 2;
                 ISlotGep 3 cell true true (OReg 2) i64 (OInt 4);
                 IStore cell i32 (OReg 1) (OReg 3) 2;
                 ISlotLoad 4 cell i64 (OReg 2) 3] i64 4

let _ = assert_norm (run f_two [] orc0 1 [int 0x11223344; int 0x55667788] == Ret (int 0x5566778811223344))
let _ = assert_norm (run f_two [] orc0 1 [int 1; VInt None] == Ret (VInt None))

let f_vec : func =
  fn [i64] [IAlloca 1 cell 8 true;
            IStore cell (TVec 2 32) (OVec [3; 5]) (OReg 1) 3;
            ISlotLoad 2 cell i64 (OReg 1) 3] i64 2

let _ = assert_norm (run f_vec [] orc0 1 [int 0] == Ret (int 0x0000000500000003))

(* A vector with a poison lane: only that lane's bytes are poison. *)
let f_vec_poison (r:nat) : func =
  fn [i32] [IAlloca 1 cell 8 true;
            IStore cell (TVec 2 32) (OReg 0) (OReg 1) 3;
            ISlotLoad 2 cell i32 (OReg 1) 2;
            ISlotGep 3 cell true false (OReg 1) i64 (OInt 4);
            ISlotLoad 4 cell i32 (OReg 3) 2] i32 r

let _ = assert_norm (run (f_vec_poison 2) [] orc0 1 [VVec [Some 7; None]] == Ret (int 7))
let _ = assert_norm (run (f_vec_poison 4) [] orc0 1 [VVec [Some 7; None]] == Ret (VInt None))

(* ---- lifetime ---- *)

(* An object marked by llvm.lifetime.start: a store before the start is undefined, after it is
   defined; after llvm.lifetime.end a load gives poison and a store is undefined. *)
let f_life (store_before start end_before_load store_after_end:bool) : func =
  fn [i8] ([IAlloca 1 cell 4 false] @
           (if store_before then [IStore cell i8 (OReg 0) (OReg 1) 0] else []) @
           (if start then [ILife cell true] else []) @
           [IStore cell i8 (OReg 0) (OReg 1) 0] @
           (if end_before_load then [ILife cell false] else []) @
           (if store_after_end then [IStore cell i8 (OReg 0) (OReg 1) 0] else []) @
           [ISlotLoad 2 cell i8 (OReg 1) 0]) i8 2

let _ = assert_norm (run (f_life false true false false) [] orc0 1 [int 9] == Ret (int 9))
let _ = assert_norm (run (f_life false false false false) [] orc0 1 [int 9] == UB)
let _ = assert_norm (run (f_life true true false false) [] orc0 1 [int 9] == UB)
let _ = assert_norm (run (f_life false true true false) [] orc0 1 [int 9] == Ret (VInt None))
let _ = assert_norm (run (f_life false true true true) [] orc0 1 [int 9] == UB)

(* A start after an end gives life again, with uninitialized bytes. *)
let f_restart : func =
  fn [i8] [IAlloca 1 cell 4 true;
           IStore cell i8 (OReg 0) (OReg 1) 0;
           ILife cell false;
           ILife cell true;
           ISlotLoad 2 cell i8 (OReg 1) 0] i8 2

let _ = assert_norm (run f_restart [] orc0 1 [int 9] == Ret (VInt None))

(* An object with no lifetime marks is alive from the alloca, its bytes uninitialized. *)
let f_uninit : func =
  fn [i8] [IAlloca 1 cell 4 true; ISlotLoad 2 cell i8 (OReg 1) 0] i8 2

let _ = assert_norm (run f_uninit [] orc0 1 [int 9] == Ret (VInt None))

(* ---- getelementptr from a slot pointer ---- *)

(* A store through p + off (variable, read as signed i8) into an 8-byte object. *)
let f_gep (inbounds nuw:bool) : func =
  fn [i8; i8] [IAlloca 2 cell 8 true;
               ISlotGep 3 cell true false (OReg 2) i64 (OInt 4);
               ISlotGep 4 cell inbounds nuw (OReg 3) i8 (OReg 0);
               IStore cell i8 (OReg 1) (OReg 4) 0;
               ISlotLoad 5 cell i8 (OReg 4) 0] i8 5

let _ = assert_norm (run (f_gep true false) [] orc0 1 [int 3; int 9] == Ret (int 9))
let _ = assert_norm (run (f_gep true false) [] orc0 1 [int 252; int 9] == Ret (int 9))  (* -4: offset 0 *)
let _ = assert_norm (run (f_gep true true) [] orc0 1 [int 252; int 9] == UB)              (* nuw: negative *)
let _ = assert_norm (run (f_gep true false) [] orc0 1 [int 251; int 9] == UB)             (* -5: before the object *)
let _ = assert_norm (run (f_gep false false) [] orc0 1 [int 251; int 9] == UB)
(* One past the end is a valid pointer, but nothing can be stored there. *)
let _ = assert_norm (run (f_gep true false) [] orc0 1 [int 4; int 9] == UB)
let _ = assert_norm (run (f_gep true false) [] orc0 1 [VInt None; int 9] == UB)

(* inbounds past one-past-the-end gives poison; the pointer is returned as an integer here only to
   see it (the translator never lets a slot pointer reach a ret). *)
let f_gep_val (off:nat) : func =
  fn [] [IAlloca 0 cell 8 false; ISlotGep 1 cell true false (OReg 0) i64 (OInt off)] i64 1

let _ = assert_norm (run (f_gep_val 8) [] orc0 1 [] == Ret (int 8))
let _ = assert_norm (run (f_gep_val 9) [] orc0 1 [] == Ret (VInt None))

(* ---- outside the subset ---- *)

(* A slot instruction on a register that holds no object, or a slot pointer that is not an i64. *)
let _ = assert_norm (run (fn [i64] [ISlotLoad 1 cell i8 (OReg 0) 0] i8 1) [] orc0 1 [int 0] == Stuck)
let _ = assert_norm (run (fn [TPtr] [IAlloca 1 cell 4 true; ISlotLoad 2 cell i8 (OReg 0) 0] i8 2) [] orc0 1 [VPtr (Some 0)] == Stuck)
let _ = assert_norm (run (fn [i64] [IAlloca 1 cell 4 true; IStore cell TPtr (OReg 0) (OReg 1) 0] i8 1) [] orc0 1 [int 0] == Stuck)
let _ = assert_norm (run (fn [i64] [IAlloca 1 cell 4 true; ISlotLoad 2 cell (TInt 12) (OReg 1) 0] i8 1) [] orc0 1 [int 0] == Stuck)
let _ = assert_norm (run (fn [i64] [IAlloca 1 cell 4 true; IStore cell (TInt 12) (OReg 0) (OReg 1) 0] i8 1) [] orc0 1 [int 0] == Stuck)

(* ---- fireemu's femu_re2_bitset256_set, then femu_re2_bitset256_test ---- *)

(* The words w0 .. w3 copied into a local [4 x i64], bit b set, bit q read; the shape clang gives
   impl_set in test/specs/fireemu-re2-class-impl.c. *)
let f_re2_set : func =
  let word (dst src:nat) = [ICast dst ZExt no_flags i8 (OReg src) i64;
                            IBin (dst + 1) LShr no_flags i64 (OReg dst) (OInt 6);
                            IBin (dst + 2) Shl no_flags i64 (OReg (dst + 1)) (OInt 3);
                            ISlotGep (dst + 3) cell true true (OReg 6) i64 (OReg (dst + 2));
                            ISlotLoad (dst + 4) cell i64 (OReg (dst + 3)) 3;
                            IBin (dst + 5) And no_flags i64 (OReg dst) (OInt 63);
                            IBin (dst + 6) Shl no_flags i64 (OInt 1) (OReg (dst + 5))] in
  fn [i64; i64; i64; i64; i8; i8]
    ([IAlloca 6 cell 32 false;
      ILife cell true;
      IStore cell i64 (OReg 0) (OReg 6) 3;
      ISlotGep 7 cell true true (OReg 6) i64 (OInt 8);
      IStore cell i64 (OReg 1) (OReg 7) 3;
      ISlotGep 8 cell true true (OReg 6) i64 (OInt 16);
      IStore cell i64 (OReg 2) (OReg 8) 3;
      ISlotGep 9 cell true true (OReg 6) i64 (OInt 24);
      IStore cell i64 (OReg 3) (OReg 9) 3] @
     word 10 4 @
     [IBin 17 Or no_flags i64 (OReg 14) (OReg 16);
      IStore cell i64 (OReg 17) (OReg 13) 3] @
     word 20 5 @
     [IBin 27 And no_flags i64 (OReg 24) (OReg 26);
      ICmp 28 Ne no_flags i64 (OReg 27) (OInt 0);
      ILife cell false]) (TInt 1) 28

let re2 (w0 w1 w2 w3 b q:nat) : outcome =
  run f_re2_set [] orc0 1 [int w0; int w1; int w2; int w3; int b; int q]

let _ = assert_norm (re2 0 0 0 0 70 70 == Ret (int 1))
let _ = assert_norm (re2 0 0 0 0 70 71 == Ret (int 0))
let _ = assert_norm (re2 0 128 0 0 3 71 == Ret (int 1))
let _ = assert_norm (re2 0 0 0 0 200 200 == Ret (int 1))
let _ = assert_norm (re2 0 0 0 0 255 191 == Ret (int 0))
let _ = assert_norm (re2 0 0 0 0x8000000000000000 0 255 == Ret (int 1))
