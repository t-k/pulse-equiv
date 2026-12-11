(* The symbolic slot instructions on concrete pointers, by evaluation. PEquiv.Sym.Slot proves that
   a result it keeps is right and that loads and stores always give one; these checks tell which:
   an access inside the object and aligned keeps the path, one that is certainly outside, misaligned,
   through a poison pointer or (for a store) into a dead object drops it, and an ill-typed one is
   refused. *)
module PEquiv.Sym.Slot.Test

open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Sym.Scalar
open PEquiv.Sym.Value
open PEquiv.Sym.Instr
open PEquiv.Sym.Slot
module S = PEquiv.Sem

let cell : nat = 9
let ptr (off:nat) (poison:bool) : svalue = SInt ({ bits = const_bits 64 off; poison = LConst poison })

(* An 8-byte object, alive or dead; register 0 is a slot pointer, registers 1, 2 and 3 an i64, an
   i32 and an i12. *)
let env (alive:bool) (off:nat) (poison:bool) : senv =
  [(0, ptr off poison); (1, SInt (sconst 64 77)); (2, SInt (sconst 32 5)); (3, SInt (sconst 12 5));
   (cell, sfresh alive 8)]

let value_reg (t:ty) : nat = match t with | TInt 64 -> 1 | TInt 32 -> 2 | _ -> 3

(* Kept: a result whose condition is not the constant false (that would never yield a leaf). *)
let kept (r:option sres) : bool = match r with | Some (SOk _ _ _ g) -> g <> LConst false | _ -> false
let dropped (r:option sres) : bool = match r with | Some SDrop -> true | _ -> false
let refused (r:option sres) : bool = None? r

let load (alive:bool) (off:nat) (poison:bool) (t:ty) (lg:nat) =
  sslot empty (env alive off poison) 0 (ISlotLoad 2 cell t (OReg 0) lg)
let store (alive:bool) (off:nat) (poison:bool) (t:ty) (lg:nat) =
  sslot empty (env alive off poison) 0 (IStore cell t (OReg (value_reg t)) (OReg 0) lg)

(* Loads: the whole object, a byte, misaligned, past the end, poison pointer. A dead object can be
   read (its bytes are poison). *)
let _ = assert_norm (kept (load true 0 false (TInt 64) 3))
let _ = assert_norm (kept (load true 7 false (TInt 8) 0))
let _ = assert_norm (kept (load false 0 false (TInt 64) 3))
let _ = assert_norm (dropped (load true 4 false (TInt 32) 3))
let _ = assert_norm (dropped (load true 1 false (TInt 64) 0))
let _ = assert_norm (dropped (load true 0 false (TInt 128) 0))
let _ = assert_norm (dropped (load true 0 true (TInt 8) 0))
let _ = assert_norm (refused (load true 0 false TPtr 0))
let _ = assert_norm (refused (load true 0 false (TInt 12) 0))

(* Stores: the same cases, and a dead object. *)
let _ = assert_norm (kept (store true 0 false (TInt 64) 3))
let _ = assert_norm (kept (store true 4 false (TInt 32) 2))
let _ = assert_norm (dropped (store false 0 false (TInt 64) 3))
let _ = assert_norm (dropped (store true 4 false (TInt 64) 0))
let _ = assert_norm (dropped (store true 7 false (TInt 32) 0))
let _ = assert_norm (dropped (store true 2 false (TInt 32) 2))
let _ = assert_norm (dropped (store true 0 true (TInt 64) 0))
let _ = assert_norm (refused (store true 0 false (TInt 12) 0))

(* No object under the cell register, or a pointer that is not an i64. *)
let _ = assert_norm (refused (sslot empty [(0, ptr 0 false)] 0 (ISlotLoad 2 cell (TInt 8) (OReg 0) 0)))
let _ = assert_norm (refused (sslot empty [(0, SPtr ({ bits = const_bits 64 0; poison = LConst false })); (cell, sfresh true 8)] 0
                                (ISlotLoad 2 cell (TInt 8) (OReg 0) 0)))

(* alloca, lifetime and getelementptr always keep the path when well-typed. *)
let _ = assert_norm (kept (sslot empty [] 0 (IAlloca 0 cell 8 false)))
let _ = assert_norm (kept (sslot empty (env false 0 false) 0 (ILife cell true)))
let _ = assert_norm (refused (sslot empty [] 0 (ILife cell true)))
let _ = assert_norm (kept (sslot empty (env true 0 false) 0 (ISlotGep 3 cell true true (OReg 0) (TInt 64) (OInt 8))))
let _ = assert_norm (refused (sslot empty (env true 0 false) 0 (ISlotGep 3 cell true true (OReg 0) (TInt 128) (OInt 8))))

(* What a store leaves, on constants: the bytes of the i32 5 at offset 0, the rest still poison. *)
let after_store : option (list S.sval) =
  match store true 0 false (TInt 32) 2 with
  | Some (SOk c' ((_, SVec (_ :: bytes)) :: _) _ _) -> Some (scs_val (fun _ -> false) c' bytes)
  | _ -> None

let _ = assert_norm (after_store == Some [Some 5; Some 0; Some 0; Some 0; None; None; None; None])
