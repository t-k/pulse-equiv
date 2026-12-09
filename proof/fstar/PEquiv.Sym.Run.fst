(* Symbolic execution of a whole function, proved against PEquiv.Sem.run_from.

   The result is a tree: leaves are a returned value, undefined behaviour or
   fuel exhaustion; inner nodes branch on a literal. A branch whose condition
   folded to a constant is followed on one side only, which is what unrolls a
   loop with a concrete trip count. *)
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

type stree =
  | TRetS : sscalar -> stree
  | TUB : stree
  | TTimeout : stree
  | TIte : lit -> stree -> stree -> stree

let rec tree_ok (c:circuit) (t:stree) : bool =
  match t with
  | TRetS x -> sc_ok c x
  | TUB | TTimeout -> true
  | TIte l a b -> wf c l && tree_ok c a && tree_ok c b

let rec tree_val (asg:assignment) (c:circuit) (t:stree) : S.outcome =
  match t with
  | TRetS x -> S.Ret (S.VInt (sc_val asg c x))
  | TUB -> S.UB
  | TTimeout -> S.Timeout
  | TIte l a b -> if lval asg c l then tree_val asg c a else tree_val asg c b

let rec ext_tree (asg:assignment) (c c':circuit) (t:stree)
  : Lemma (requires ext c c' /\ tree_ok c t)
          (ensures tree_ok c' t /\ tree_val asg c' t == tree_val asg c t) =
  match t with
  | TRetS x -> ext_sc_ok asg c c' x
  | TUB | TTimeout -> ()
  | TIte l a b -> ext_wf c c' l; ext_lval asg c c' l; ext_tree asg c c' a; ext_tree asg c c' b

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

(* ---- trees with constant folding ---- *)

(* poison ? UB : t *)
let guard (p:lit) (t:stree) : stree =
  match p with
  | LConst false -> t
  | LConst true -> TUB
  | _ -> TIte p TUB t

let rec cases_ok (w:pos) (cases:list (nat & nat)) : bool =
  match cases with
  | [] -> true
  | (v, _) :: tl -> v < pow2 w && cases_ok w tl

let ret_leaf (r:range) (c:circuit) (x:sscalar) : circuit & stree =
  let (c1, viol) = range_viol r c x.bits in
  let (c2, y) = finish c1 x.poison viol x.bits in
  (c2, TRetS y)

let ret_leaf_ok (asg:assignment) (r:range) (w:pos) (c:circuit) (x:sscalar)
  : Lemma (requires sc_wf c w x)
          (ensures (let (c', t) = ret_leaf r c x in
                    ext c c' /\ tree_ok c' t /\
                    tree_val asg c' t ==
                    (match sc_val asg c x with
                     | Some v -> if S.in_range w r v then S.Ret (S.VInt (Some v)) else S.Ret (S.VInt None)
                     | None -> S.Ret (S.VInt None)))) =
  let (c1, viol) = range_viol r c x.bits in
  range_viol_ok asg r w c x.bits;
  ext_sc asg c c1 w x;
  finish_ok asg c1 w x.poison viol x.bits;
  let (c2, _) = finish c1 x.poison viol x.bits in
  ext_trans c c1 c2

(* ---- the run ---- *)

let rec srun (fvk:nat -> nat -> nat) (n:nat) (sm:smem) (f:func) (fuel:nat)
             (pred:option nat) (cur:nat) (c:circuit) (e:senv) (k:nat)
  : Tot (option (circuit & stree)) (decreases %[fuel; 0; 0]) =
  if fuel = 0 then Some (c, TTimeout)
  else
    match nth f.blocks cur with
    | None -> None
    | Some b ->
      match sphis e pred b.phis e with
      | None -> None
      | Some e1 ->
        match sbody fvk n sm c e1 k b.body with
        | None -> None
        | Some SUBad -> Some (c, TUB)
        | Some (SOk c2 e2 k2) ->
          match b.term with
          | TRet t o ->
            (match t, seval_operand e2 t o with
             | TInt _, Some (SInt x) -> Some (ret_leaf f.ret_range c2 x)
             | _ -> None)
          | TBr target -> srun fvk n sm f (fuel - 1) (Some cur) target c2 e2 k2
          | TCondBr cnd l1 l2 ->
            (match seval_operand e2 (TInt 1) cnd with
             | Some (SInt x) ->
               (match x.bits with
                | [s] ->
                  (match s with
                   | LConst taken ->
                     (match srun fvk n sm f (fuel - 1) (Some cur) (if taken then l1 else l2) c2 e2 k2 with
                      | None -> None
                      | Some (c3, t) -> Some (c3, guard x.poison t))
                   | _ ->
                     match srun fvk n sm f (fuel - 1) (Some cur) l1 c2 e2 k2 with
                     | None -> None
                     | Some (c3, t1) ->
                       match srun fvk n sm f (fuel - 1) (Some cur) l2 c3 e2 k2 with
                       | None -> None
                       | Some (c4, t2) -> Some (c4, guard x.poison (TIte s t1 t2)))
                | _ -> None)
             | _ -> None)
          | TSwitch w cnd default cases ->
            (match seval_operand e2 (TInt w) cnd with
             | Some (SInt x) ->
               if not (cases_ok w cases) then None
               else (match scases fvk n sm f (fuel - 1) cur c2 e2 k2 x.bits default cases with
                     | None -> None
                     | Some (c3, t) -> Some (c3, guard x.poison t))
             | _ -> None)

and scases (fvk:nat -> nat -> nat) (n:nat) (sm:smem) (f:func) (fuel:nat)
           (cur:nat) (c:circuit) (e:senv) (k:nat) (xs:list lit) (default:nat) (cases:list (nat & nat))
  : Tot (option (circuit & stree)) (decreases %[fuel; 1; length cases]) =
  match cases with
  | [] -> srun fvk n sm f fuel (Some cur) default c e k
  | (v, target) :: rest ->
    let (c1, hit) = eq_bits c xs (const_bits (length xs) v) in
    match hit with
    | LConst true -> srun fvk n sm f fuel (Some cur) target c1 e k
    | LConst false -> scases fvk n sm f fuel cur c1 e k xs default rest
    | _ ->
      match srun fvk n sm f fuel (Some cur) target c1 e k with
      | None -> None
      | Some (c2, t1) ->
        match scases fvk n sm f fuel cur c2 e k xs default rest with
        | None -> None
        | Some (c3, t2) -> Some (c3, TIte hit t1 t2)

let run_spec (asg:assignment) (c:circuit) (r:option (circuit & stree)) (o:S.outcome) : prop =
  match r with
  | None -> True
  | Some (c', t) -> ext c c' /\ tree_ok c' t /\ tree_val asg c' t == o

let switch_target (x:nat) (default:nat) (cases:list (nat & nat)) : nat =
  match assoc x cases with
  | Some l -> l
  | None -> default

#push-options "--z3rlimit 150 --fuel 2 --ifuel 2"
let rec srun_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (fvk:nat -> nat -> nat) (n:nat) (sm:smem)
                (f:func) (fuel:nat) (pred:option nat) (cur:nat) (c:circuit) (e:senv) (k:nat)
  : Lemma (requires world asg m orc fvk n sm c e)
          (ensures run_spec asg c (srun fvk n sm f fuel pred cur c e k)
                            (S.run_from f m orc fuel pred cur (senv_val asg c e) k))
          (decreases %[fuel; 0; 0]) =
  if fuel = 0 then ()
  else
    match nth f.blocks cur with
    | None -> ()
    | Some b ->
      sphis_ok asg c e pred b.phis e;
      match sphis e pred b.phis e with
      | None -> ()
      | Some e1 ->
        sbody_ok asg m orc fvk n sm c e1 k b.body;
        match sbody fvk n sm c e1 k b.body with
        | None -> ()
        | Some SUBad -> ()
        | Some (SOk c2 e2 k2) ->
          match b.term with
          | TRet t o ->
            seval_operand_ok asg c2 e2 t o;
            (match t, seval_operand e2 t o with
             | TInt w, Some (SInt x) ->
               ret_leaf_ok asg f.ret_range w c2 x;
               let (c3, _) = ret_leaf f.ret_range c2 x in
               ext_trans c c2 c3
             | _ -> ())
          | TBr target ->
            srun_ok asg m orc fvk n sm f (fuel - 1) (Some cur) target c2 e2 k2;
            (match srun fvk n sm f (fuel - 1) (Some cur) target c2 e2 k2 with
             | None -> ()
             | Some (c3, _) -> ext_trans c c2 c3)
          | TCondBr cnd l1 l2 ->
            seval_operand_ok asg c2 e2 (TInt 1) cnd;
            (match seval_operand e2 (TInt 1) cnd with
             | Some (SInt x) ->
               (match x.bits with
                | [s] ->
                  (match s with
                   | LConst taken ->
                     let l = if taken then l1 else l2 in
                     srun_ok asg m orc fvk n sm f (fuel - 1) (Some cur) l c2 e2 k2;
                     (match srun fvk n sm f (fuel - 1) (Some cur) l c2 e2 k2 with
                      | None -> ()
                      | Some (c3, _) ->
                        ext_trans c c2 c3;
                        ext_sc_ok asg c2 c3 x)
                   | _ ->
                     srun_ok asg m orc fvk n sm f (fuel - 1) (Some cur) l1 c2 e2 k2;
                     match srun fvk n sm f (fuel - 1) (Some cur) l1 c2 e2 k2 with
                     | None -> ()
                     | Some (c3, t1) ->
                       ext_senv asg c2 c3 e2; ext_smem asg c2 c3 sm;
                       srun_ok asg m orc fvk n sm f (fuel - 1) (Some cur) l2 c3 e2 k2;
                       match srun fvk n sm f (fuel - 1) (Some cur) l2 c3 e2 k2 with
                       | None -> ()
                       | Some (c4, _) ->
                         ext_trans c2 c3 c4; ext_trans c c2 c4;
                         ext_tree asg c3 c4 t1;
                         ext_sc_ok asg c2 c4 x)
                | _ -> ())
             | _ -> ())
          | TSwitch w cnd default cases ->
            seval_operand_ok asg c2 e2 (TInt w) cnd;
            (match seval_operand e2 (TInt w) cnd with
             | Some (SInt x) ->
               if not (cases_ok w cases) then ()
               else begin
                 scases_ok asg m orc fvk n sm f (fuel - 1) cur c2 e2 k2 w x.bits default cases;
                 match scases fvk n sm f (fuel - 1) cur c2 e2 k2 x.bits default cases with
                 | None -> ()
                 | Some (c3, _) ->
                   ext_trans c c2 c3;
                   ext_sc_ok asg c2 c3 x
               end
             | _ -> ())

and scases_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (fvk:nat -> nat -> nat) (n:nat) (sm:smem)
              (f:func) (fuel:nat) (cur:nat) (c:circuit) (e:senv) (k:nat)
              (w:pos) (xs:list lit) (default:nat) (cases:list (nat & nat))
  : Lemma (requires world asg m orc fvk n sm c e /\ wfs c xs /\ length xs == w /\ cases_ok w cases)
          (ensures run_spec asg c (scases fvk n sm f fuel cur c e k xs default cases)
                            (S.run_from f m orc fuel (Some cur)
                               (switch_target (bval asg c xs) default cases) (senv_val asg c e) k))
          (decreases %[fuel; 1; length cases]) =
  match cases with
  | [] -> srun_ok asg m orc fvk n sm f fuel (Some cur) default c e k
  | (v, target) :: rest ->
    const_bits_ok asg c w v;
    FStar.Math.Lemmas.small_mod v (pow2 w);
    let (c1, hit) = eq_bits c xs (const_bits w v) in
    eq_bits_ok asg c xs (const_bits w v);
    ext_senv asg c c1 e; ext_smem asg c c1 sm;
    ext_wfs c c1 xs; ext_bval asg c c1 xs;
    match hit with
    | LConst true ->
      srun_ok asg m orc fvk n sm f fuel (Some cur) target c1 e k;
      (match srun fvk n sm f fuel (Some cur) target c1 e k with
       | None -> ()
       | Some (c2, _) -> ext_trans c c1 c2)
    | LConst false ->
      scases_ok asg m orc fvk n sm f fuel cur c1 e k w xs default rest;
      (match scases fvk n sm f fuel cur c1 e k xs default rest with
       | None -> ()
       | Some (c2, _) -> ext_trans c c1 c2)
    | _ ->
      srun_ok asg m orc fvk n sm f fuel (Some cur) target c1 e k;
      match srun fvk n sm f fuel (Some cur) target c1 e k with
      | None -> ()
      | Some (c2, t1) ->
        ext_senv asg c1 c2 e; ext_smem asg c1 c2 sm;
        ext_wfs c1 c2 xs; ext_bval asg c1 c2 xs;
        scases_ok asg m orc fvk n sm f fuel cur c2 e k w xs default rest;
        match scases fvk n sm f fuel cur c2 e k xs default rest with
        | None -> ()
        | Some (c3, _) ->
          ext_trans c1 c2 c3; ext_trans c c1 c3;
          ext_tree asg c2 c3 t1;
          ext_wf c1 c3 hit; ext_lval asg c1 c3 hit
#pop-options
