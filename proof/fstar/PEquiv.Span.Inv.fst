(* Cut points and their invariants.

   A cut point names a block of each function. Both runs are related there by
   an invariant: a straight-line program over the buffer size and the live
   registers of both sides that computes a truth value, a rank (a 64-bit
   unsigned number that every return to a cut point must decrease) and the
   offset where the window of bytes read until the next cut point starts.

   The program runs in PEquiv.Sem, so its meaning does not depend on this
   checker; the symbolic evaluation below is proved to agree with it exactly. *)
module PEquiv.Span.Inv

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Circuit.Word
open PEquiv.Sym.Scalar
open PEquiv.Sym.Value
open PEquiv.Sym.Instr
open PEquiv.Sym.Mem
open PEquiv.Sym.Run
open PEquiv.Span.Live
module S = PEquiv.Sem
module L = PEquiv.Sem.Lemmas
module SH = PEquiv.Sem.Shift

type cut = {
  blk_a : nat;
  blk_b : nat;
  live_a : list (nat & ty);
  live_b : list (nat & ty);
  width : nat;            (* bytes of the window *)
  inv : list instr;
  inv_reg : nat;          (* i1: the invariant *)
  rank_reg : nat;         (* i64: the rank *)
  org_reg : nat;          (* i64: the window's first byte *)
}

let zero_orc : S.oracle = fun _ -> 0

(* Register 0 is the buffer size, then the live registers of A, then B's. *)
let inv_env (n:nat) (va vb:list S.value) : S.env = S.bind_args 0 (S.VInt (Some n) :: va @ vb)

let inv_vals (m:S.memory) (ct:cut) (n:nat) (va vb:list S.value) (r p:nat) : prop =
  match S.exec_body m zero_orc (inv_env n va vb) 0 ct.inv with
  | S.Ok (ie, _) ->
    assoc ct.inv_reg ie == Some (S.VInt (Some 1)) /\
    assoc ct.rank_reg ie == Some (S.VInt (Some r)) /\
    assoc ct.org_reg ie == Some (S.VInt (Some p))
  | _ -> False

(* Both runs still hold their arguments: the buffer at offset 0 in register 0
   and its length in register 1. Nothing else can say so, since the invariant
   program has no way to look at a pointer's offset. *)
let args_hold (e:S.env) (n:nat) : prop =
  assoc 0 e == Some (S.VPtr (Some 0)) /\ assoc 1 e == Some (S.VInt (Some n))

(* The invariant of cut ct holds between the two states, with rank r and
   window origin p. *)
let inv_holds (m:S.memory) (ct:cut) (n:nat) (ea eb:S.env) (r p:nat) : prop =
  args_hold ea n /\ args_hold eb n /\
  (match lookup_live ea ct.live_a, lookup_live eb ct.live_b with
   | Some va, Some vb -> inv_vals m ct n va vb r p
   | _ -> False)

(* ---- symbolic evaluation ---- *)

let rec sbind (i:nat) (vs:list svalue) : Tot senv (decreases vs) =
  match vs with
  | [] -> []
  | v :: tl -> (i, v) :: sbind (i + 1) tl

let rec sbind_ok (asg:assignment) (c:circuit) (i:nat) (vs:list svalue)
  : Lemma (requires svals_ok c vs)
          (ensures senv_ok c (sbind i vs) /\ senv_val asg c (sbind i vs) == S.bind_args i (svals asg c vs))
          (decreases vs) =
  match vs with
  | [] -> ()
  | _ :: tl -> sbind_ok asg c (i + 1) tl

let rec svals_append (asg:assignment) (c:circuit) (a b:list svalue)
  : Lemma (svals_ok c (a @ b) == (svals_ok c a && svals_ok c b) /\
           svals asg c (a @ b) == svals asg c a @ svals asg c b) (decreases a) =
  match a with
  | [] -> ()
  | _ :: tl -> svals_append asg c tl b

let empty_view (nb:list lit) : view = { org = zeros 64; size = nb; win = [] }

let size_sc (nb:list lit) : svalue = SInt ({ bits = nb; poison = LConst false })

(* The literal is true exactly when the invariant holds; the rank and the
   origin are then the two scalars. *)
let sinv (fvk:nat -> nat -> nat) (c:circuit) (ct:cut) (nb:list lit) (va vb:list svalue)
  : option (circuit & lit & sscalar & sscalar) =
  if not (SH.no_freeze ct.inv) then None
  else
    match sbody fvk (empty_view nb) c (sbind 0 (size_sc nb :: va @ vb)) 0 (LConst true) ct.inv with
    | Some (SOk c1 ie _ (LConst true)) ->
      (match assoc ct.inv_reg ie, assoc ct.rank_reg ie, assoc ct.org_reg ie with
       | Some (SInt iv), Some (SInt rv), Some (SInt ov) ->
         (match iv.bits with
          | [b] ->
            if length rv.bits = 64 && length ov.bits = 64 then
              let (c2, l1) = mk_and c1 b (lnot iv.poison) in
              let (c3, l2) = mk_and c2 (lnot rv.poison) (lnot ov.poison) in
              let (c4, l) = mk_and c3 l1 l2 in
              Some (c4, l, rv, ov)
            else None
          | _ -> None)
       | _ -> None)
    | _ -> None

#push-options "--z3rlimit 200 --fuel 2 --ifuel 2"
let sinv_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (fvk:nat -> nat -> nat)
            (c:circuit) (ct:cut) (nb:list lit) (va vb:list svalue)
  : Lemma (requires wfs c nb /\ length nb == 64 /\ bval asg c nb == length m /\
                    svals_ok c va /\ svals_ok c vb /\ orc_agrees asg fvk orc)
          (ensures (match sinv fvk c ct nb va vb with
                    | None -> True
                    | Some (c', l, rv, ov) ->
                      let n = length m in
                      let cva = svals asg c va in
                      let cvb = svals asg c vb in
                      ext c c' /\ wf c' l /\ sc_wf c' 64 rv /\ sc_wf c' 64 ov /\
                      (lval asg c' l ==> inv_vals m ct n cva cvb (bval asg c' rv.bits) (bval asg c' ov.bits)) /\
                      (forall (r p:nat). inv_vals m ct n cva cvb r p ==>
                         lval asg c' l /\ bval asg c' rv.bits == r /\ bval asg c' ov.bits == p))) =
  if not (SH.no_freeze ct.inv) then ()
  else begin
    let n = length m in
    let vs = size_sc nb :: va @ vb in
    svals_append asg c va vb;
    sbind_ok asg c 0 vs;
    zeros_ok asg c 64;
    assert (view_ok c (empty_view nb) /\ view_rel asg c (empty_view nb) m);
    sbody_ok asg m orc fvk (empty_view nb) c (sbind 0 vs) 0 (LConst true) ct.inv;
    SH.exec_body_orc m orc zero_orc (S.bind_args 0 (svals asg c vs)) 0 ct.inv;
    assert (svals asg c vs == S.VInt (Some n) :: svals asg c va @ svals asg c vb);
    match sbody fvk (empty_view nb) c (sbind 0 vs) 0 (LConst true) ct.inv with
    | Some (SOk c1 ie _ (LConst true)) ->
      senv_assoc asg c1 ie ct.inv_reg;
      senv_assoc asg c1 ie ct.rank_reg;
      senv_assoc asg c1 ie ct.org_reg;
      (match assoc ct.inv_reg ie, assoc ct.rank_reg ie, assoc ct.org_reg ie with
       | Some (SInt iv), Some (SInt rv), Some (SInt ov) ->
         (match iv.bits with
          | [b] ->
            if length rv.bits = 64 && length ov.bits = 64 then begin
              lnot_ok asg c1 iv.poison;
              mk_and_ok asg c1 b (lnot iv.poison);
              let (c2, l1) = mk_and c1 b (lnot iv.poison) in
              ext_wf c1 c2 rv.poison; ext_lval asg c1 c2 rv.poison;
              ext_wf c1 c2 ov.poison; ext_lval asg c1 c2 ov.poison;
              mk_and_ok asg c2 (lnot rv.poison) (lnot ov.poison);
              let (c3, l2) = mk_and c2 (lnot rv.poison) (lnot ov.poison) in
              ext_trans c1 c2 c3;
              ext_wf c2 c3 l1; ext_lval asg c2 c3 l1;
              mk_and_ok asg c3 l1 l2;
              let (c4, _) = mk_and c3 l1 l2 in
              ext_trans c1 c3 c4; ext_trans c c1 c4;
              ext_sc asg c1 c4 64 rv; ext_sc asg c1 c4 64 ov;
              assert (bval asg c1 iv.bits == b2n (lval asg c1 b))
            end
          | _ -> ())
       | _ -> ())
    | _ -> ()
  end
#pop-options
