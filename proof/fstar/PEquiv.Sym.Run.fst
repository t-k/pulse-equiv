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

let rec sbody (fvk:nat -> nat -> nat) (n:nat) (sm:smem) (c:circuit) (e:senv) (k:nat) (is:list instr)
  : Tot (option sres) (decreases is) =
  match is with
  | [] -> Some (SOk c e k)
  | i :: tl ->
    match sstep fvk n sm c e k i with
    | None -> None
    | Some SUBad -> Some SUBad
    | Some (SOk c1 e1 k1) -> sbody fvk n sm c1 e1 k1 tl

(* What the symbolic runs assume about the assignment and the concrete world. *)
let world (asg:assignment) (m:S.memory) (orc:S.oracle) (fvk:nat -> nat -> nat) (n:nat) (sm:smem)
          (c:circuit) (e:senv) : prop =
  senv_ok c e /\ smem_ok c sm /\ smem_val asg c sm == m /\ length sm == n /\ orc_agrees asg fvk orc

let rec sbody_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (fvk:nat -> nat -> nat) (n:nat) (sm:smem)
                 (c:circuit) (e:senv) (k:nat) (is:list instr)
  : Lemma (requires world asg m orc fvk n sm c e)
          (ensures (match sbody fvk n sm c e k is with
                    | None -> True
                    | Some SUBad -> S.exec_body m orc (senv_val asg c e) k is == S.Bad S.EUB
                    | Some (SOk c' e' k') ->
                      ext c c' /\ world asg m orc fvk n sm c' e' /\
                      S.exec_body m orc (senv_val asg c e) k is == S.Ok (senv_val asg c' e', k')))
          (decreases is) =
  match is with
  | [] -> ()
  | i :: tl ->
    sstep_ok asg m orc fvk n sm c e k i;
    match sstep fvk n sm c e k i with
    | None -> ()
    | Some SUBad -> ()
    | Some (SOk c1 e1 k1) ->
      ext_smem asg c c1 sm;
      sbody_ok asg m orc fvk n sm c1 e1 k1 tl;
      match sbody fvk n sm c1 e1 k1 tl with
      | Some (SOk c' _ _) -> ext_trans c c1 c'
      | _ -> ()


let rec cases_ok (w:pos) (cases:list (nat & nat)) : bool =
  match cases with
  | [] -> true
  | (v, _) :: tl -> v < pow2 w && cases_ok w tl

let switch_target (x:nat) (default:nat) (cases:list (nat & nat)) : nat =
  match assoc x cases with
  | Some l -> l
  | None -> default
