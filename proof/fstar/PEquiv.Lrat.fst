(* A checker for LRAT proofs restricted to reverse unit propagation steps.
   If it accepts, the formula has no model. The solver, the proof file and its
   parser are all outside the trusted base: only this checker is.

   All integers use Prims.int/nat (which extract to Zarith Z.t: unboxed 63-bit
   tagged ints on 64-bit OCaml). The clause database is an 8-way trie, the
   partial assignment splits positive and negative literals into two 8-way
   tries keyed by variable id (halving the key range and avoiding literal
   encoding), and RUP classification is zero-allocation tail-recursive. *)
module PEquiv.Lrat

open FStar.List.Tot
open PEquiv.Cnf

(* ---- 8-way trie mapping clause ids to clauses ---- *)

let pick8 (#a:Type) (d:nat) (c0 c1 c2 c3 c4 c5 c6 c7:a) : a =
  if d < 4 then
    if d < 2 then (if d < 1 then c0 else c1)
    else (if d < 3 then c2 else c3)
  else
    if d < 6 then (if d < 5 then c4 else c5)
    else (if d < 7 then c6 else c7)

type trie =
  | Leaf : trie
  | Node : option clause ->
           trie -> trie -> trie -> trie ->
           trie -> trie -> trie -> trie -> trie

let rec find (t:trie) (k:nat) : Tot (option clause) (decreases k) =
  match t with
  | Leaf -> None
  | Node v c0 c1 c2 c3 c4 c5 c6 c7 ->
    if k < 1 then v
    else
      let q = k / 8 in
      find (pick8 (k - 8 * q) c0 c1 c2 c3 c4 c5 c6 c7) q

let set8 (v:option clause) (d:nat) (x:trie) (c0 c1 c2 c3 c4 c5 c6 c7:trie) : trie =
  if d < 4 then
    if d < 2 then
      if d < 1 then Node v x c1 c2 c3 c4 c5 c6 c7
      else Node v c0 x c2 c3 c4 c5 c6 c7
    else
      if d < 3 then Node v c0 c1 x c3 c4 c5 c6 c7
      else Node v c0 c1 c2 x c4 c5 c6 c7
  else
    if d < 6 then
      if d < 5 then Node v c0 c1 c2 c3 x c5 c6 c7
      else Node v c0 c1 c2 c3 c4 x c6 c7
    else
      if d < 7 then Node v c0 c1 c2 c3 c4 c5 x c7
      else Node v c0 c1 c2 c3 c4 c5 c6 x

let rec insert (t:trie) (k:nat) (cl:clause) : Tot trie (decreases k) =
  let (v, c0, c1, c2, c3, c4, c5, c6, c7) =
    match t with
    | Leaf -> (None, Leaf, Leaf, Leaf, Leaf, Leaf, Leaf, Leaf, Leaf)
    | Node v c0 c1 c2 c3 c4 c5 c6 c7 -> (v, c0, c1, c2, c3, c4, c5, c6, c7) in
  if k < 1 then Node (Some cl) c0 c1 c2 c3 c4 c5 c6 c7
  else
    let q = k / 8 in
    let d = k - 8 * q in
    let ch = insert (pick8 d c0 c1 c2 c3 c4 c5 c6 c7) q cl in
    set8 v d ch c0 c1 c2 c3 c4 c5 c6 c7

#push-options "--z3rlimit 20 --fuel 2 --ifuel 1"
let find_set8 (v:option clause) (d:nat{d < 8}) (x:trie) (c0 c1 c2 c3 c4 c5 c6 c7:trie) (k':nat)
  : Lemma (find (set8 v d x c0 c1 c2 c3 c4 c5 c6 c7) k' ==
           (if k' < 1 then v
            else
              let q' = k' / 8 in
              let d' = k' - 8 * q' in
              find (if d = d' then x else pick8 d' c0 c1 c2 c3 c4 c5 c6 c7) q')) =
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 -> ()

let rec find_insert (t:trie) (k:nat) (cl:clause) (k':nat)
  : Lemma (ensures find (insert t k cl) k' == (if k = k' then Some cl else find t k'))
          (decreases k) =
  let (v, c0, c1, c2, c3, c4, c5, c6, c7) =
    match t with
    | Leaf -> (None, Leaf, Leaf, Leaf, Leaf, Leaf, Leaf, Leaf, Leaf)
    | Node v c0 c1 c2 c3 c4 c5 c6 c7 -> (v, c0, c1, c2, c3, c4, c5, c6, c7) in
  if k < 1 || k' < 1 then ()
  else begin
    let q = k / 8 in
    let q' = k' / 8 in
    let d = k - 8 * q in
    let d' = k' - 8 * q' in
    let ch = insert (pick8 d c0 c1 c2 c3 c4 c5 c6 c7) q cl in
    find_set8 v d ch c0 c1 c2 c3 c4 c5 c6 c7 k';
    if d = d' then begin
      find_insert (pick8 d c0 c1 c2 c3 c4 c5 c6 c7) q cl q';
      assert (k = k' <==> q = q')
    end
  end
#pop-options

type step = { id : nat; lits : clause; hints : list nat }

(* ---- 8-way trie for variable sets, split into positive and negative sets ---- *)

type bset =
  | SLeaf : bset
  | SNode : bool ->
            bset -> bset -> bset -> bset ->
            bset -> bset -> bset -> bset -> bset

let rec bmem (s:bset) (k:nat) : Tot bool (decreases k) =
  match s with
  | SLeaf -> false
  | SNode b c0 c1 c2 c3 c4 c5 c6 c7 ->
    if k < 1 then b
    else
      let q = k / 8 in
      bmem (pick8 (k - 8 * q) c0 c1 c2 c3 c4 c5 c6 c7) q

let bset8 (b:bool) (d:nat) (x:bset) (c0 c1 c2 c3 c4 c5 c6 c7:bset) : bset =
  if d < 4 then
    if d < 2 then
      if d < 1 then SNode b x c1 c2 c3 c4 c5 c6 c7
      else SNode b c0 x c2 c3 c4 c5 c6 c7
    else
      if d < 3 then SNode b c0 c1 x c3 c4 c5 c6 c7
      else SNode b c0 c1 c2 x c4 c5 c6 c7
  else
    if d < 6 then
      if d < 5 then SNode b c0 c1 c2 c3 x c5 c6 c7
      else SNode b c0 c1 c2 c3 c4 x c6 c7
    else
      if d < 7 then SNode b c0 c1 c2 c3 c4 c5 x c7
      else SNode b c0 c1 c2 c3 c4 c5 c6 x

let rec badd (s:bset) (k:nat) : Tot bset (decreases k) =
  let (b, c0, c1, c2, c3, c4, c5, c6, c7) =
    match s with
    | SLeaf -> (false, SLeaf, SLeaf, SLeaf, SLeaf, SLeaf, SLeaf, SLeaf, SLeaf)
    | SNode b c0 c1 c2 c3 c4 c5 c6 c7 -> (b, c0, c1, c2, c3, c4, c5, c6, c7) in
  if k < 1 then
    if b then s else SNode true c0 c1 c2 c3 c4 c5 c6 c7
  else
    let q = k / 8 in
    let d = k - 8 * q in
    let ch = badd (pick8 d c0 c1 c2 c3 c4 c5 c6 c7) q in
    bset8 b d ch c0 c1 c2 c3 c4 c5 c6 c7

#push-options "--z3rlimit 20 --fuel 2 --ifuel 1"
let bmem_bset8 (b:bool) (d:nat{d < 8}) (x:bset) (c0 c1 c2 c3 c4 c5 c6 c7:bset) (k':nat)
  : Lemma (bmem (bset8 b d x c0 c1 c2 c3 c4 c5 c6 c7) k' ==
           (if k' < 1 then b
            else
              let q' = k' / 8 in
              let d' = k' - 8 * q' in
              bmem (if d = d' then x else pick8 d' c0 c1 c2 c3 c4 c5 c6 c7) q')) =
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 -> ()

let rec bmem_badd (s:bset) (k k':nat)
  : Lemma (ensures bmem (badd s k) k' == (k = k' || bmem s k')) (decreases k) =
  let (b, c0, c1, c2, c3, c4, c5, c6, c7) =
    match s with
    | SLeaf -> (false, SLeaf, SLeaf, SLeaf, SLeaf, SLeaf, SLeaf, SLeaf, SLeaf)
    | SNode b c0 c1 c2 c3 c4 c5 c6 c7 -> (b, c0, c1, c2, c3, c4, c5, c6, c7) in
  if k < 1 || k' < 1 then ()
  else begin
    let q = k / 8 in
    let q' = k' / 8 in
    let d = k - 8 * q in
    let d' = k' - 8 * q' in
    let ch = badd (pick8 d c0 c1 c2 c3 c4 c5 c6 c7) q in
    bmem_bset8 b d ch c0 c1 c2 c3 c4 c5 c6 c7 k';
    if d = d' then begin
      bmem_badd (pick8 d c0 c1 c2 c3 c4 c5 c6 c7) q q';
      assert (k = k' <==> q = q')
    end
  end
#pop-options

(* Partial assignment: pos holds variables assigned true, neg holds variables assigned false. *)
type lset = { pos : bset; neg : bset }

let empty_lset : lset = { pos = SLeaf; neg = SLeaf }

let lmem (l:int) (s:lset) : bool =
  if l > 0 then bmem s.pos l
  else if l < 0 then bmem s.neg (- l)
  else false

let lfalsified (l:int) (s:lset) : bool =
  if l > 0 then bmem s.neg l
  else if l < 0 then bmem s.pos (- l)
  else false

let ladd (l:int) (s:lset) : lset =
  if l > 0 then { s with pos = badd s.pos l }
  else if l < 0 then { s with neg = badd s.neg (- l) }
  else s

let lmem_ladd (s:lset) (u l:int)
  : Lemma (requires u <> 0)
          (ensures lmem l (ladd u s) == (l = u || lmem l s)) =
  if u > 0 then (if l > 0 then bmem_badd s.pos u l else ())
  else (if l < 0 then bmem_badd s.neg (- u) (- l) else ())

let lfalsified_eq (l:int) (s:lset)
  : Lemma (lfalsified l s == (l <> 0 && lmem (- l) s)) = ()

(* ---- zero-allocation reverse unit propagation ---- *)

type rup_res =
  | RConflict : rup_res
  | RUnit : int -> rup_res
  | RRest : rup_res

let rec all_false (alpha:lset) (d:clause) : Tot bool (decreases d) =
  match d with
  | [] -> true
  | l :: tl -> lfalsified l alpha && all_false alpha tl

let rec classify (alpha:lset) (d:clause) : Tot rup_res (decreases d) =
  match d with
  | [] -> RConflict
  | l :: tl ->
    if lfalsified l alpha then classify alpha tl
    else if all_false alpha tl then RUnit l
    else RRest

let rec negs (cl:clause) (acc:lset) : Tot lset (decreases cl) =
  match cl with
  | [] -> acc
  | l :: tl ->
    if l > 0 then negs tl { acc with neg = badd acc.neg l }
    else if l < 0 then negs tl { acc with pos = badd acc.pos (- l) }
    else negs tl acc

let rec propagate (db:trie) (alpha:lset) (hints:list nat) : Tot bool (decreases hints) =
  match hints with
  | [] -> false
  | h :: tl ->
    match find db h with
    | None -> false
    | Some d ->
      match classify alpha d with
      | RConflict -> true
      | RUnit u -> if u = 0 then false else propagate db (ladd u alpha) tl
      | RRest -> false

(* ---- soundness ---- *)

let agree (t:model) (alpha:lset) : prop =
  forall (l:int). lmem l alpha ==> ilit_val t l

let db_ok (t:model) (db:trie) : prop =
  forall (h:nat). (match find db h with | Some d -> clause_sat t d == true | None -> True)

let agree_add (t:model) (alpha:lset) (u:int)
  : Lemma (requires agree t alpha /\ u <> 0 /\ ilit_val t u) (ensures agree t (ladd u alpha)) =
  Classical.forall_intro (lmem_ladd alpha u)

let rec all_false_sat (t:model) (alpha:lset) (d:clause)
  : Lemma (requires agree t alpha /\ all_false alpha d)
          (ensures clause_sat t d == false)
          (decreases d) =
  match d with
  | [] -> ()
  | l :: tl ->
    lfalsified_eq l alpha;
    all_false_sat t alpha tl

let rec classify_sat (t:model) (alpha:lset) (d:clause)
  : Lemma (requires agree t alpha /\ clause_sat t d)
          (ensures (match classify alpha d with
                    | RConflict -> False
                    | RUnit u -> ilit_val t u
                    | RRest -> True))
          (decreases d) =
  match d with
  | [] -> ()
  | l :: tl ->
    lfalsified_eq l alpha;
    if lfalsified l alpha then classify_sat t alpha tl
    else if all_false alpha tl then all_false_sat t alpha tl
    else ()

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
      classify_sat t alpha d;
      match classify alpha d with
      | RUnit u -> if u = 0 then () else (agree_add t alpha u; propagate_sound t db (ladd u alpha) tl)
      | _ -> ()

let rec negs_agree (t:model) (cl:clause) (acc:lset)
  : Lemma (requires clause_sat t cl == false /\ agree t acc) (ensures agree t (negs cl acc))
          (decreases cl) =
  match cl with
  | [] -> ()
  | l :: tl ->
    if l > 0 then (agree_add t acc (- l); negs_agree t tl (ladd (- l) acc))
    else if l < 0 then (agree_add t acc (- l); negs_agree t tl (ladd (- l) acc))
    else negs_agree t tl acc

(* A clause that passes the check holds in every model of the database. *)
let rup_sound (t:model) (db:trie) (cl:clause) (hints:list nat)
  : Lemma (requires db_ok t db /\ propagate db (negs cl empty_lset) hints)
          (ensures clause_sat t cl) =
  if clause_sat t cl then ()
  else (negs_agree t cl empty_lset; propagate_sound t db (negs cl empty_lset) hints)

(* ---- the whole proof ---- *)

let rec run_steps (db:trie) (steps:list step) : Tot bool (decreases steps) =
  match steps with
  | [] -> false
  | s :: tl ->
    if propagate db (negs s.lits empty_lset) s.hints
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
    if propagate db (negs s.lits empty_lset) s.hints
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
