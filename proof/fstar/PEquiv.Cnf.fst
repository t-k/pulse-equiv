(* From a circuit to clauses. If the clauses have no model, the output literal
   is false under every assignment of the circuit's inputs.

   Variable g+1 stands for gate g. Input gates get no clauses, so two gates
   reading the same input variable are left unrelated: that only gives the
   solver more freedom, which keeps "no model" sound. *)
module PEquiv.Cnf

open FStar.List.Tot
open PEquiv.Circuit

type clause = list int
type cnf = list clause
type model = nat -> bool

let ilit_val (t:model) (i:int) : bool = if i > 0 then t i else not (t (- i))

let rec clause_sat (t:model) (cl:clause) : bool =
  match cl with
  | [] -> false
  | i :: tl -> ilit_val t i || clause_sat t tl

let rec cnf_sat (t:model) (f:cnf) : bool =
  match f with
  | [] -> true
  | cl :: tl -> clause_sat t cl && cnf_sat t tl

let cnf_unsat (f:cnf) : prop = forall (t:model). cnf_sat t f == false

(* A disjunction of circuit literals as a clause. None: trivially true. *)
let rec disj (ls:list lit) : option clause =
  match ls with
  | [] -> Some []
  | LConst b :: tl -> if b then None else disj tl
  | LNode id neg :: tl ->
    (match disj tl with
     | None -> None
     | Some cl -> Some ((if neg then - (id + 1) else id + 1) :: cl))

let model_of (vs:list bool) : model = fun x -> x > 0 && node_val vs (x - 1)

let rec any_lit (vs:list bool) (ls:list lit) : bool =
  match ls with
  | [] -> false
  | l :: tl -> lit_val vs l || any_lit vs tl

let rec disj_ok (vs:list bool) (ls:list lit)
  : Lemma (match disj ls with
           | None -> any_lit vs ls == true
           | Some cl -> clause_sat (model_of vs) cl == any_lit vs ls) =
  match ls with
  | [] -> ()
  | _ :: tl -> disj_ok vs tl

let add (ls:list lit) (f:cnf) : cnf =
  match disj ls with
  | None -> f
  | Some cl -> cl :: f

let add_ok (vs:list bool) (ls:list lit) (f:cnf)
  : Lemma (cnf_sat (model_of vs) (add ls f) == (any_lit vs ls && cnf_sat (model_of vs) f)) =
  disj_ok vs ls

(* Cone-of-influence and Plaisted-Greenbaum polarity map (0 = dead, 1 = pos, 2 = neg, 3 = both).
   Soundness holds for any subset of each gate's Tseitin clauses, so the polarity map itself
   needs no invariant; completeness for SAT models holds because c.gates is in reverse
   topological order and polarities are propagated top-down from `out`. *)
let pol_get (pm:PEquiv.Trie.trie (bool & bool)) (id:nat) : bool & bool =
  match PEquiv.Trie.find pm id with
  | Some pn -> pn
  | None -> (false, false)

let pol_mark (pm:PEquiv.Trie.trie (bool & bool)) (id:nat) (p n:bool) : PEquiv.Trie.trie (bool & bool) =
  let (p0, n0) = pol_get pm id in
  let p1 = p0 || p in
  let n1 = n0 || n in
  if p1 = p0 && n1 = n0 then pm
  else PEquiv.Trie.insert pm id (p1, n1)

let pol_lit (pm:PEquiv.Trie.trie (bool & bool)) (l:lit) (p n:bool) : PEquiv.Trie.trie (bool & bool) =
  match l with
  | LConst _ -> pm
  | LNode id false -> pol_mark pm id p n
  | LNode id true -> pol_mark pm id n p

let gate_cnf_pol (g:nat) (gt:gate) (p n:bool) (f:cnf) : cnf =
  if not p && not n then f
  else
    let x = LNode g false in
    let nx = LNode g true in
    match gt with
    | GIn _ -> f
    | GAnd a b ->
      let f1 = if n then add [x; lnot a; lnot b] f else f in
      if p then add [nx; a] (add [nx; b] f1) else f1
    | GXor a b ->
      let f1 = if n then add [x; lnot a; b] (add [x; a; lnot b] f) else f in
      if p then add [nx; a; b] (add [nx; lnot a; lnot b] f1) else f1

let gate_pol_step (pm:PEquiv.Trie.trie (bool & bool)) (gt:gate) (p n:bool) : PEquiv.Trie.trie (bool & bool) =
  if not p && not n then pm
  else
    match gt with
    | GIn _ -> pm
    | GAnd a b -> pol_lit (pol_lit pm a p n) b p n
    | GXor a b -> pol_lit (pol_lit pm a true true) b true true

let gate_wf (below:list gate) (gt:gate) : bool =
  match gt with
  | GIn _ -> true
  | GAnd a b -> wf_g below a && wf_g below b
  | GXor a b -> wf_g below a && wf_g below b

let rec circ_wf (c:list gate) : bool =
  match c with
  | [] -> true
  | g :: tl -> gate_wf tl g && circ_wf tl

let rec circ_cnf_pol (c:list gate) (n:nat{n == length c}) (pm:PEquiv.Trie.trie (bool & bool)) (f:cnf)
  : Tot cnf (decreases c) =
  match c with
  | [] -> f
  | g :: tl ->
    let id = n - 1 in
    let (p, ng) = pol_get pm id in
    let pm' = gate_pol_step pm g p ng in
    let f' = gate_cnf_pol id g p ng f in
    circ_cnf_pol tl id pm' f'

let rec ext_tail (g:gate) (tl full:list gate)
  : Lemma (requires ext_g (g :: tl) full) (ensures ext_g tl full) (decreases full) =
  if g :: tl = full then ()
  else match full with
       | _ :: ft -> ext_tail g tl ft

let lit_val_lnot (vs:list bool) (l:lit) : Lemma (lit_val vs (lnot l) == not (lit_val vs l)) = ()

#push-options "--z3rlimit 60 --fuel 4 --ifuel 2"
let gate_cnf_pol_ok (vs:list bool) (g:nat) (gt:gate) (p n:bool) (asg:assignment) (below:list bool) (f:cnf)
  : Lemma (requires node_val vs g == gate_val asg below gt /\
                    (match gt with
                     | GIn _ -> True
                     | GAnd a b -> lit_val vs a == lit_val below a /\ lit_val vs b == lit_val below b
                     | GXor a b -> lit_val vs a == lit_val below a /\ lit_val vs b == lit_val below b))
          (ensures cnf_sat (model_of vs) (gate_cnf_pol g gt p n f) == cnf_sat (model_of vs) f) =
  if not p && not n then ()
  else
    let x = LNode g false in
    let nx = LNode g true in
    match gt with
    | GIn _ -> ()
    | GAnd a b ->
      lit_val_lnot vs a; lit_val_lnot vs b;
      let f1 = if n then (add_ok vs [x; lnot a; lnot b] f; add [x; lnot a; lnot b] f) else f in
      if p then (add_ok vs [nx; b] f1; add_ok vs [nx; a] (add [nx; b] f1)) else ()
    | GXor a b ->
      lit_val_lnot vs a; lit_val_lnot vs b;
      let f1 =
        if n then (add_ok vs [x; a; lnot b] f; add_ok vs [x; lnot a; b] (add [x; a; lnot b] f);
                   add [x; lnot a; b] (add [x; a; lnot b] f))
        else f in
      if p then (add_ok vs [nx; lnot a; lnot b] f1; add_ok vs [nx; a; b] (add [nx; lnot a; lnot b] f1)) else ()

let rec circ_cnf_pol_ok (asg:assignment) (c full:list gate) (n:nat{n == length c})
                        (pm:PEquiv.Trie.trie (bool & bool)) (f:cnf)
  : Lemma (requires circ_wf c /\ ext_g c full)
          (ensures cnf_sat (model_of (eval_g asg full)) (circ_cnf_pol c n pm f) ==
                   cnf_sat (model_of (eval_g asg full)) f)
          (decreases c) =
  match c with
  | [] -> ()
  | g :: tl ->
    let id = n - 1 in
    let (p, ng) = pol_get pm id in
    let pm' = gate_pol_step pm g p ng in
    let f' = gate_cnf_pol id g p ng f in
    let vs = eval_g asg full in
    let below = eval_g asg tl in
    ext_tail g tl full;
    ext_g_lval asg c full (LNode id false);
    assert (node_val vs id == gate_val asg below g);
    (match g with
     | GIn _ -> ()
     | GAnd a b -> ext_g_lval asg tl full a; ext_g_lval asg tl full b
     | GXor a b -> ext_g_lval asg tl full a; ext_g_lval asg tl full b);
    gate_cnf_pol_ok vs id g p ng asg below f;
    circ_cnf_pol_ok asg tl full id pm' f'
#pop-options

(* The well-formedness check with the length passed down, so that it runs in linear time. *)
let wf_n (n:nat) (l:lit) : bool =
  match l with
  | LConst _ -> true
  | LNode id _ -> id < n

let gate_wf_n (n:nat) (gt:gate) : bool =
  match gt with
  | GIn _ -> true
  | GAnd a b -> wf_n n a && wf_n n b
  | GXor a b -> wf_n n a && wf_n n b

let rec circ_wf_n (c:list gate) (n:nat{n == length c}) : bool =
  match c with
  | [] -> true
  | g :: tl -> gate_wf_n (n - 1) g && circ_wf_n tl (n - 1)

let rec circ_wf_n_eq (c:list gate)
  : Lemma (ensures circ_wf_n c (length c) == circ_wf c) (decreases c) =
  match c with
  | [] -> ()
  | _ :: tl -> circ_wf_n_eq tl

let to_cnf (c:circuit) (out:lit) : option cnf =
  if circ_wf_n c.gates c.size && wf_n c.size out then
    let pm = pol_lit PEquiv.Trie.Leaf out true false in
    Some (circ_cnf_pol c.gates c.size pm (add [out] []))
  else None

let to_cnf_point (c:circuit) (out:lit) (asg:assignment)
  : Lemma (requires (match to_cnf c out with | Some f -> cnf_unsat f | None -> False))
          (ensures lval asg c out == false) =
  let vs = eval asg c in
  let pm = pol_lit PEquiv.Trie.Leaf out true false in
  circ_wf_n_eq c.gates;
  circ_cnf_pol_ok asg c.gates c.gates c.size pm (add [out] []);
  add_ok vs [out] []

let to_cnf_sound (c:circuit) (out:lit)
  : Lemma (requires (match to_cnf c out with | Some f -> cnf_unsat f | None -> False))
          (ensures forall (asg:assignment). lval asg c out == false) =
  Classical.forall_intro (Classical.move_requires (to_cnf_point c out))
