(* A checker for LRAT proofs restricted to reverse unit propagation steps.
   If it accepts, the formula has no model. The solver, the proof file and its
   parser are all outside the trusted base: only this checker is. *)
module PEquiv.Lrat

open FStar.List.Tot
open PEquiv.Cnf

(* ---- a map from clause ids to clauses ---- *)

type trie =
  | Leaf : trie
  | Node : option clause -> trie -> trie -> trie

let rec find (t:trie) (k:nat) : Tot (option clause) (decreases k) =
  match t with
  | Leaf -> None
  | Node v l r -> if k = 0 then v else find (if k % 2 = 0 then l else r) (k / 2)

let rec insert (t:trie) (k:nat) (cl:clause) : Tot trie (decreases k) =
  let (v, l, r) = (match t with | Leaf -> (None, Leaf, Leaf) | Node v l r -> (v, l, r)) in
  if k = 0 then Node (Some cl) l r
  else if k % 2 = 0 then Node v (insert l (k / 2) cl) r
  else Node v l (insert r (k / 2) cl)

let rec find_insert (t:trie) (k:nat) (cl:clause) (k':nat)
  : Lemma (ensures find (insert t k cl) k' == (if k = k' then Some cl else find t k'))
          (decreases k) =
  let (v, l, r) = (match t with | Leaf -> (None, Leaf, Leaf) | Node v l r -> (v, l, r)) in
  if k = 0 || k' = 0 then ()
  else if k % 2 = 0 then (if k' % 2 = 0 then find_insert l (k / 2) cl (k' / 2))
  else (if k' % 2 <> 0 then find_insert r (k / 2) cl (k' / 2))

(* ---- reverse unit propagation ---- *)

type step = { id : nat; lits : clause; hints : list nat }

let rec mem_int (x:int) (xs:list int) : bool =
  match xs with
  | [] -> false
  | y :: tl -> x = y || mem_int x tl

(* The literals of d that the partial assignment alpha does not falsify. *)
let rec reduce (alpha:list int) (d:clause) : clause =
  match d with
  | [] -> []
  | l :: tl -> if l <> 0 && mem_int (- l) alpha then reduce alpha tl else l :: reduce alpha tl

let rec negs (cl:clause) : list int =
  match cl with
  | [] -> []
  | l :: tl -> if l = 0 then negs tl else (- l) :: negs tl

let rec propagate (db:trie) (alpha:list int) (hints:list nat) : Tot bool (decreases hints) =
  match hints with
  | [] -> false
  | h :: tl ->
    match find db h with
    | None -> false
    | Some d ->
      match reduce alpha d with
      | [] -> true
      | [u] -> propagate db (u :: alpha) tl
      | _ -> false

let rec agree (t:model) (alpha:list int) : bool =
  match alpha with
  | [] -> true
  | l :: tl -> ilit_val t l && agree t tl

let db_ok (t:model) (db:trie) : prop =
  forall (h:nat). (match find db h with | Some d -> clause_sat t d == true | None -> True)

let rec agree_mem (t:model) (alpha:list int) (l:int)
  : Lemma (requires agree t alpha /\ mem_int l alpha) (ensures ilit_val t l) =
  match alpha with
  | x :: tl -> if x = l then () else agree_mem t tl l

let rec reduce_sat (t:model) (alpha:list int) (d:clause)
  : Lemma (requires agree t alpha /\ clause_sat t d) (ensures clause_sat t (reduce alpha d)) =
  match d with
  | [] -> ()
  | l :: tl ->
    if l <> 0 && mem_int (- l) alpha
    then (agree_mem t alpha (- l); reduce_sat t alpha tl)
    else if ilit_val t l then () else reduce_sat t alpha tl

let rec propagate_sound (t:model) (db:trie) (alpha:list int) (hints:list nat)
  : Lemma (requires db_ok t db /\ agree t alpha)
          (ensures propagate db alpha hints == false)
          (decreases hints) =
  match hints with
  | [] -> ()
  | h :: tl ->
    match find db h with
    | None -> ()
    | Some d ->
      reduce_sat t alpha d;
      match reduce alpha d with
      | [u] -> propagate_sound t db (u :: alpha) tl
      | _ -> ()

let rec negs_agree (t:model) (cl:clause)
  : Lemma (requires clause_sat t cl == false) (ensures agree t (negs cl)) =
  match cl with
  | [] -> ()
  | _ :: tl -> negs_agree t tl

(* A clause that passes the check holds in every model of the database. *)
let rup_sound (t:model) (db:trie) (cl:clause) (hints:list nat)
  : Lemma (requires db_ok t db /\ propagate db (negs cl) hints)
          (ensures clause_sat t cl) =
  if clause_sat t cl then ()
  else (negs_agree t cl; propagate_sound t db (negs cl) hints)

(* ---- the whole proof ---- *)

let rec run_steps (db:trie) (steps:list step) : Tot bool (decreases steps) =
  match steps with
  | [] -> false
  | s :: tl ->
    if propagate db (negs s.lits) s.hints
    then (match s.lits with
          | [] -> true
          | _ -> run_steps (insert db s.id s.lits) tl)
    else false

let rec load (db:trie) (f:cnf) (i:nat) : Tot trie (decreases f) =
  match f with
  | [] -> db
  | cl :: tl -> load (insert db i cl) tl (i + 1)

let lrat_check (f:cnf) (steps:list step) : bool = run_steps (load Leaf f 1) steps

let insert_ok (t:model) (db:trie) (k:nat) (cl:clause)
  : Lemma (requires db_ok t db /\ clause_sat t cl) (ensures db_ok t (insert db k cl)) =
  Classical.forall_intro (find_insert db k cl)

let rec load_ok (t:model) (db:trie) (f:cnf) (i:nat)
  : Lemma (requires db_ok t db /\ cnf_sat t f) (ensures db_ok t (load db f i)) (decreases f) =
  match f with
  | [] -> ()
  | cl :: tl -> insert_ok t db i cl; load_ok t (insert db i cl) tl (i + 1)

let rec run_steps_sound (t:model) (db:trie) (steps:list step)
  : Lemma (requires db_ok t db) (ensures run_steps db steps == false) (decreases steps) =
  match steps with
  | [] -> ()
  | s :: tl ->
    if propagate db (negs s.lits) s.hints
    then begin
      rup_sound t db s.lits s.hints;
      match s.lits with
      | [] -> ()
      | _ -> insert_ok t db s.id s.lits; run_steps_sound t (insert db s.id s.lits) tl
    end

let lrat_point (f:cnf) (steps:list step) (t:model)
  : Lemma (requires lrat_check f steps) (ensures cnf_sat t f == false) =
  if cnf_sat t f then begin
    load_ok t Leaf f 1;
    run_steps_sound t (load Leaf f 1) steps
  end

let lrat_sound (f:cnf) (steps:list step)
  : Lemma (requires lrat_check f steps) (ensures cnf_unsat f) =
  Classical.forall_intro (Classical.move_requires (lrat_point f steps))
