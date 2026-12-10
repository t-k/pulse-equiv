(* A checker for LRAT proofs restricted to reverse unit propagation steps.
   If it accepts, the formula has no model. The solver, the proof file and its
   parser are all outside the trusted base: only this checker is. *)
module PEquiv.Lrat

open FStar.List.Tot
open PEquiv.Cnf

(* ---- a map from clause ids to clauses ---- *)

(* A key k > 0 goes to child k % 4 with key k / 4; key 0 is the node itself.
   The tests are written with < rather than = and the digit as k - 4 * (k / 4),
   because the extracted code then uses Zarith's inlined small-integer paths
   instead of polymorphic equality and a second division. *)
let pick (#a:Type) (d:nat) (c0 c1 c2 c3:a) : a =
  if d < 1 then c0 else if d < 2 then c1 else if d < 3 then c2 else c3

type trie =
  | Leaf : trie
  | Node : option clause -> trie -> trie -> trie -> trie -> trie

let rec find (t:trie) (k:nat) : Tot (option clause) (decreases k) =
  match t with
  | Leaf -> None
  | Node v c0 c1 c2 c3 ->
    if k < 1 then v
    else let q = k / 4 in find (pick (k - 4 * q) c0 c1 c2 c3) q

let rec insert (t:trie) (k:nat) (cl:clause) : Tot trie (decreases k) =
  let (v, c0, c1, c2, c3) =
    (match t with | Leaf -> (None, Leaf, Leaf, Leaf, Leaf) | Node v c0 c1 c2 c3 -> (v, c0, c1, c2, c3)) in
  if k < 1 then Node (Some cl) c0 c1 c2 c3
  else
    let q = k / 4 in
    let d = k - 4 * q in
    if d < 1 then Node v (insert c0 q cl) c1 c2 c3
    else if d < 2 then Node v c0 (insert c1 q cl) c2 c3
    else if d < 3 then Node v c0 c1 (insert c2 q cl) c3
    else Node v c0 c1 c2 (insert c3 q cl)

let rec find_insert (t:trie) (k:nat) (cl:clause) (k':nat)
  : Lemma (ensures find (insert t k cl) k' == (if k = k' then Some cl else find t k'))
          (decreases k) =
  let (v, c0, c1, c2, c3) =
    (match t with | Leaf -> (None, Leaf, Leaf, Leaf, Leaf) | Node v c0 c1 c2 c3 -> (v, c0, c1, c2, c3)) in
  if k < 1 || k' < 1 then ()
  else begin
    let q = k / 4 in
    let q' = k' / 4 in
    let d = k - 4 * q in
    let d' = k' - 4 * q' in
    if d = d' then begin
      find_insert (pick d c0 c1 c2 c3) q cl q';
      assert (k = k' <==> q = q')
    end
  end

type step = { id : nat; lits : clause; hints : list nat }

(* ---- a set of literals: the partial assignment of one step ---- *)

type lset =
  | SLeaf : lset
  | SNode : bool -> lset -> lset -> lset -> lset -> lset

let rec smem (s:lset) (k:nat) : Tot bool (decreases k) =
  match s with
  | SLeaf -> false
  | SNode b c0 c1 c2 c3 ->
    if k < 1 then b
    else let q = k / 4 in smem (pick (k - 4 * q) c0 c1 c2 c3) q

let rec sadd (s:lset) (k:nat) : Tot lset (decreases k) =
  let (b, c0, c1, c2, c3) =
    (match s with | SLeaf -> (false, SLeaf, SLeaf, SLeaf, SLeaf) | SNode b c0 c1 c2 c3 -> (b, c0, c1, c2, c3)) in
  if k < 1 then SNode true c0 c1 c2 c3
  else
    let q = k / 4 in
    let d = k - 4 * q in
    if d < 1 then SNode b (sadd c0 q) c1 c2 c3
    else if d < 2 then SNode b c0 (sadd c1 q) c2 c3
    else if d < 3 then SNode b c0 c1 (sadd c2 q) c3
    else SNode b c0 c1 c2 (sadd c3 q)

let rec smem_sadd (s:lset) (k k':nat)
  : Lemma (ensures smem (sadd s k) k' == (k = k' || smem s k')) (decreases k) =
  let (b, c0, c1, c2, c3) =
    (match s with | SLeaf -> (false, SLeaf, SLeaf, SLeaf, SLeaf) | SNode b c0 c1 c2 c3 -> (b, c0, c1, c2, c3)) in
  if k < 1 || k' < 1 then ()
  else begin
    let q = k / 4 in
    let q' = k' / 4 in
    let d = k - 4 * q in
    let d' = k' - 4 * q' in
    if d = d' then begin
      smem_sadd (pick d c0 c1 c2 c3) q q';
      assert (k = k' <==> q = q')
    end
  end

let code (l:int) : nat = if l >= 0 then 2 * l else 2 * (- l) + 1

let lmem (l:int) (s:lset) : bool = smem s (code l)
let ladd (l:int) (s:lset) : lset = sadd s (code l)

let lmem_ladd (s:lset) (u l:int)
  : Lemma (lmem l (ladd u s) == (l = u || lmem l s)) =
  smem_sadd s (code u) (code l)

(* ---- reverse unit propagation ---- *)

(* The literals of d that the partial assignment alpha does not falsify. *)
let rec reduce (alpha:lset) (d:clause) : clause =
  match d with
  | [] -> []
  | l :: tl -> if (l < 0 || l > 0) && lmem (- l) alpha then reduce alpha tl else l :: reduce alpha tl

let rec negs (cl:clause) (acc:lset) : lset =
  match cl with
  | [] -> acc
  | l :: tl -> if l = 0 then negs tl acc else negs tl (ladd (- l) acc)

let rec propagate (db:trie) (alpha:lset) (hints:list nat) : Tot bool (decreases hints) =
  match hints with
  | [] -> false
  | h :: tl ->
    match find db h with
    | None -> false
    | Some d ->
      match reduce alpha d with
      | [] -> true
      | [u] -> propagate db (ladd u alpha) tl
      | _ -> false

let agree (t:model) (alpha:lset) : prop =
  forall (l:int). lmem l alpha ==> ilit_val t l

let db_ok (t:model) (db:trie) : prop =
  forall (h:nat). (match find db h with | Some d -> clause_sat t d == true | None -> True)

let agree_add (t:model) (alpha:lset) (u:int)
  : Lemma (requires agree t alpha /\ ilit_val t u) (ensures agree t (ladd u alpha)) =
  Classical.forall_intro (lmem_ladd alpha u)

let rec reduce_sat (t:model) (alpha:lset) (d:clause)
  : Lemma (requires agree t alpha /\ clause_sat t d) (ensures clause_sat t (reduce alpha d)) =
  match d with
  | [] -> ()
  | l :: tl ->
    if (l < 0 || l > 0) && lmem (- l) alpha
    then reduce_sat t alpha tl
    else if ilit_val t l then () else reduce_sat t alpha tl

let rec propagate_sound (t:model) (db:trie) (alpha:lset) (hints:list nat)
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
      | [u] -> agree_add t alpha u; propagate_sound t db (ladd u alpha) tl
      | _ -> ()

let rec negs_agree (t:model) (cl:clause) (acc:lset)
  : Lemma (requires clause_sat t cl == false /\ agree t acc) (ensures agree t (negs cl acc)) =
  match cl with
  | [] -> ()
  | l :: tl -> if l = 0 then negs_agree t tl acc else (agree_add t acc (- l); negs_agree t tl (ladd (- l) acc))

(* A clause that passes the check holds in every model of the database. *)
let rup_sound (t:model) (db:trie) (cl:clause) (hints:list nat)
  : Lemma (requires db_ok t db /\ propagate db (negs cl SLeaf) hints)
          (ensures clause_sat t cl) =
  if clause_sat t cl then ()
  else (negs_agree t cl SLeaf; propagate_sound t db (negs cl SLeaf) hints)

(* ---- the whole proof ---- *)

let rec run_steps (db:trie) (steps:list step) : Tot bool (decreases steps) =
  match steps with
  | [] -> false
  | s :: tl ->
    if propagate db (negs s.lits SLeaf) s.hints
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
    if propagate db (negs s.lits SLeaf) s.hints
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
