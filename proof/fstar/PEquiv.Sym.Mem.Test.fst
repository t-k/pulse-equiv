(* The symbolic load on concrete pointers, by evaluation. PEquiv.Sym.Mem proves that a result it
   keeps is right and that it always gives one; these checks tell which: a load that is in the
   window and aligned keeps the path, one that is certainly outside the window or misaligned
   drops it. *)
module PEquiv.Sym.Mem.Test

open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Circuit.Word
open PEquiv.Sym.Scalar
open PEquiv.Sym.Value
open PEquiv.Sym.Instr
open PEquiv.Sym.Mem
open PEquiv.Inputs

(* Two input bytes, seen whole. *)
let mem2 = init_mem 2 empty 0
let view2 : view = { org = zeros 64; size = const_bits 64 2; win = snd mem2 }
let at (off:nat) : senv = [(0, SPtr ({ bits = const_bits 64 off; poison = LConst false }))]

let kept (r:option sres) : bool = match r with | Some (SOk _ _ _ _) -> true | _ -> false
let dropped (r:option sres) : bool = match r with | Some SDrop -> true | _ -> false

let load2 (off:nat) (t:ty) (lg:nat) = sload view2 (fst mem2) (at off) 0 1 t (OReg 0) lg

(* The whole window. *)
let _ = assert_norm (kept (load2 0 (TInt 16) 0))
let _ = assert_norm (kept (load2 0 (TInt 16) 1))
let _ = assert_norm (kept (load2 0 (TVec 2 8) 1))
(* The second byte, without and with a promise it cannot keep. *)
let _ = assert_norm (kept (load2 1 (TInt 8) 0))
let _ = assert_norm (dropped (load2 1 (TInt 8) 1))
(* Past the window. *)
let _ = assert_norm (dropped (load2 1 (TInt 16) 0))
let _ = assert_norm (dropped (load2 0 (TInt 24) 0))
(* Any alignment up to 64 is taken. *)
let _ = assert_norm (kept (load2 0 (TInt 8) 64))
