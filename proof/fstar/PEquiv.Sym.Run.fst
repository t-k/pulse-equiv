(* Symbolic execution of the phis and the body of one block, proved against
   PEquiv.Sem, and the helpers for terminators. The executor that chains
   blocks is PEquiv.Sym.Front. *)
module PEquiv.Sym.Run

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Sym.Scalar
open PEquiv.Sym.Ops
open PEquiv.Sym.Value
open PEquiv.Sym.Instr
open PEquiv.Sym.Mem
module S = PEquiv.Sem

(* ---- phis and bodies ---- *)

let rec sphis (old:senv) (pred:option nat) (ps:list phi) (acc:senv) : Tot (option senv) (decreases ps) =
  match ps with
  | [] -> Some acc
  | p :: tl ->
    (match pred with
     | None -> None
     | Some from ->
       match assoc from p.phi_in with
       | None -> None
       | Some o ->
         match seval_operand old p.phi_ty o with
         | None -> None
         | Some v -> sphis old pred tl ((p.phi_dst, v) :: acc))

let rec sphis_ok (asg:assignment) (c:circuit) (old:senv) (pred:option nat) (ps:list phi) (acc:senv)
  : Lemma (requires senv_ok c old /\ senv_ok c acc)
          (ensures (match sphis old pred ps acc with
                    | None -> True
                    | Some e' ->
                      senv_ok c e' /\
                      S.exec_phis (senv_val asg c old) pred ps (senv_val asg c acc) ==
                      S.Ok (senv_val asg c e')))
          (decreases ps) =
  match ps with
  | [] -> ()
  | p :: tl ->
    (match pred with
     | None -> ()
     | Some from ->
       match assoc from p.phi_in with
       | None -> ()
       | Some o ->
         seval_operand_ok asg c old p.phi_ty o;
         match seval_operand old p.phi_ty o with
         | None -> ()
         | Some v -> sphis_ok asg c old pred tl ((p.phi_dst, v) :: acc))

(* The body of a block, under the guard g of the path that reaches it. The
   result's guard is g and every condition the body added. *)
let rec sbody (fvk:nat -> nat -> nat) (v:view) (c:circuit) (e:senv) (k:nat) (g:lit) (is:list instr)
  : Tot (option sres) (decreases is) =
  match is with
  | [] -> Some (SOk c e k g)
  | i :: tl ->
    match sstep fvk v c e k i with
    | None -> None
    | Some SDrop -> Some SDrop
    | Some (SOk c1 e1 k1 g1) ->
      let (c2, g2) = mk_and c1 g g1 in
      match g2 with
      | LConst false -> Some SDrop
      | _ -> sbody fvk v c2 e1 k1 g2 tl

(* What the symbolic runs assume about the assignment and the concrete world. *)
let world (asg:assignment) (m:S.memory) (orc:S.oracle) (fvk:nat -> nat -> nat) (v:view)
          (c:circuit) (e:senv) : prop =
  senv_ok c e /\ view_ok c v /\ view_rel asg c v m /\ orc_agrees asg fvk orc

#push-options "--z3rlimit 80"
let rec sbody_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (fvk:nat -> nat -> nat) (v:view)
                 (c:circuit) (e:senv) (k:nat) (g:lit) (is:list instr)
  : Lemma (requires world asg m orc fvk v c e /\ wf c g)
          (ensures (match sbody fvk v c e k g is with
                    | None -> True
                    | Some SDrop -> True
                    | Some (SOk c' e' k' g') ->
                      ext c c' /\ world asg m orc fvk v c' e' /\ wf c' g' /\
                      (lval asg c' g' ==>
                         lval asg c g /\
                         S.exec_body m orc (senv_val asg c e) k is == S.Ok (senv_val asg c' e', k'))))
          (decreases is) =
  match is with
  | [] -> ()
  | i :: tl ->
    sstep_ok asg m orc fvk v c e k i;
    match sstep fvk v c e k i with
    | None -> ()
    | Some SDrop -> ()
    | Some (SOk c1 e1 k1 g1) ->
      ext_view asg c c1 v m;
      ext_wf c c1 g; ext_lval asg c c1 g;
      mk_and_ok asg c1 g g1;
      let (c2, g2) = mk_and c1 g g1 in
      ext_view asg c1 c2 v m;
      ext_senv asg c1 c2 e1;
      ext_trans c c1 c2;
      match g2 with
      | LConst false -> ()
      | _ ->
        sbody_ok asg m orc fvk v c2 e1 k1 g2 tl;
        match sbody fvk v c2 e1 k1 g2 tl with
        | Some (SOk c' _ _ _) -> ext_trans c c2 c'
        | _ -> ()
#pop-options

let rec cases_ok (w:pos) (cases:list (nat & nat)) : bool =
  match cases with
  | [] -> true
  | (v, _) :: tl -> v < pow2 w && cases_ok w tl

let switch_target (x:nat) (default:nat) (cases:list (nat & nat)) : nat =
  match assoc x cases with
  | Some l -> l
  | None -> default
