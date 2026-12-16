(* R1 Directional Refinement specification for PulseEquiv / pulse-opt.
   Separates immediate UB (`UB`) from returning a poison scalar (`Ret (VInt None)`),
   following Alive2's refinement relation on deterministic terminating outcomes:
   - LHS = UB              ==> RHS may be any non-Stuck/non-Timeout outcome (Ret _ or UB)
   - LHS = Ret (VInt None) ==> RHS may be Ret (VInt _) (concrete or poison), NEVER UB
   - LHS = Ret (VInt (Some v)) ==> RHS MUST be Ret (VInt (Some v))
   - Stuck / Timeout on either side is NEVER refined (fail-closed). *)
module PEquiv.Refine

open PEquiv.IR
module S = PEquiv.Sem
module E = PEquiv.Equiv

let rec lanes_refine (la lb:list (option nat)) : bool =
  match la, lb with
  | [], [] -> true
  | None :: ta, _ :: tb -> lanes_refine ta tb
  | Some a :: ta, Some b :: tb -> a = b && lanes_refine ta tb
  | _, _ -> false

let val_refines (va vb:S.value) : bool =
  match va, vb with
  | S.VInt None, S.VInt _ -> true
  | S.VInt (Some a), S.VInt (Some b) -> a = b
  | S.VVec la, S.VVec lb -> lanes_refine la lb
  | _, _ -> false

let rec lanes_refine_refl (l:list (option nat))
  : Lemma (ensures lanes_refine l l = true) =
  match l with
  | [] -> ()
  | _ :: tl -> lanes_refine_refl tl

let rec lanes_refine_trans (l1 l2 l3:list (option nat))
  : Lemma (requires lanes_refine l1 l2 = true /\ lanes_refine l2 l3 = true)
          (ensures lanes_refine l1 l3 = true) =
  match l1, l2, l3 with
  | [], [], [] -> ()
  | _ :: t1, _ :: t2, _ :: t3 -> lanes_refine_trans t1 t2 t3
  | _, _, _ -> ()

let outcome_refines (oa ob:S.outcome) : bool =
  match oa, ob with
  | S.Stuck, _ | S.Timeout, _ | _, S.Stuck | _, S.Timeout -> false
  | S.UB, S.UB -> true
  | S.UB, S.Ret _ -> true
  | S.Ret va, S.Ret vb -> val_refines va vb
  | S.Ret _, S.UB -> false

(* Reflexivity on non-stuck/non-timeout integer or vector outcomes. *)
let outcome_refines_refl (o:S.outcome)
  : Lemma (requires S.UB? o \/ (S.Ret? o /\ (S.VInt? (S.Ret?._0 o) \/ S.VVec? (S.Ret?._0 o))))
          (ensures outcome_refines o o = true) =
  match o with
  | S.Ret (S.VVec l) -> lanes_refine_refl l
  | _ -> ()

(* Transitivity of R1 outcome refinement. *)
let outcome_refines_trans (o1 o2 o3:S.outcome)
  : Lemma (requires outcome_refines o1 o2 = true /\ outcome_refines o2 o3 = true)
          (ensures outcome_refines o1 o3 = true) =
  match o1, o2, o3 with
  | S.Ret (S.VVec l1), S.Ret (S.VVec l2), S.Ret (S.VVec l3) -> lanes_refine_trans l1 l2 l3
  | _, _, _ -> ()

(* Regression R01: dropping poison (poison -> concrete v) is a valid refinement. *)
let r01_poison_to_concrete (v:nat)
  : Lemma (outcome_refines (S.Ret (S.VInt None)) (S.Ret (S.VInt (Some v))) = true) = ()

(* Regression R02: introducing poison (concrete v -> poison) is rejected. *)
let r02_concrete_to_poison_rejected (v:nat)
  : Lemma (outcome_refines (S.Ret (S.VInt (Some v))) (S.Ret (S.VInt None)) = false) = ()

(* Regression R06: turning poison return into immediate UB is strictly rejected. *)
let r06_poison_to_ub_rejected ()
  : Lemma (outcome_refines (S.Ret (S.VInt None)) S.UB = false) = ()

(* Regression R10: partial-poison vector refines defined lanes while allowing undefined lanes to specialize. *)
let r10_partial_poison_vector (v0 v1:nat)
  : Lemma (outcome_refines (S.Ret (S.VVec [Some v0; None])) (S.Ret (S.VVec [Some v0; Some v1])) = true) = ()

(* Regression R12: Timeout (fuel exhaustion) is never treated as UB. *)
let r12_timeout_never_refines (ob:S.outcome)
  : Lemma (outcome_refines S.Timeout ob = false /\ outcome_refines ob S.Timeout = false) = ()

(* Strong bilateral equivalence (R0) implies R1 directional refinement on every defined scalar/vector outcome. *)
let bilateral_outcome_implies_r1 (oa ob:S.outcome)
  : Lemma (requires E.defined oa /\ oa == ob /\ S.Ret? oa /\ (S.VInt? (S.Ret?._0 oa) \/ S.VVec? (S.Ret?._0 oa)))
          (ensures outcome_refines oa ob = true) =
  outcome_refines_refl oa
