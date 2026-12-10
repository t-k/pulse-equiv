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

let gate_cnf (g:nat) (gt:gate) (f:cnf) : cnf =
  let x = LNode g false in
  let nx = LNode g true in
  match gt with
  | GIn _ -> f
  | GAnd a b -> add [nx; a] (add [nx; b] (add [x; lnot a; lnot b] f))
  | GXor a b -> add [nx; a; b] (add [nx; lnot a; lnot b] (add [x; lnot a; b] (add [x; a; lnot b] f)))

let gate_wf (below:circuit) (gt:gate) : bool =
  match gt with
  | GIn _ -> true
  | GAnd a b -> wf below a && wf below b
  | GXor a b -> wf below a && wf below b

let rec circ_wf (c:circuit) : bool =
  match c with
  | [] -> true
  | g :: tl -> gate_wf tl g && circ_wf tl

let rec circ_cnf (c:circuit) (f:cnf) : cnf =
  match c with
  | [] -> f
  | g :: tl -> gate_cnf (length tl) g (circ_cnf tl f)

let rec ext_tail (g:gate) (tl full:circuit)
  : Lemma (requires ext (g :: tl) full) (ensures ext tl full) (decreases full) =
  if g :: tl = full then ()
  else match full with
       | _ :: ft -> ext_tail g tl ft

let lit_val_lnot (vs:list bool) (l:lit) : Lemma (lit_val vs (lnot l) == not (lit_val vs l)) = ()

#push-options "--z3rlimit 60 --fuel 4 --ifuel 2"
let gate_cnf_ok (vs:list bool) (g:nat) (gt:gate) (asg:assignment) (below:list bool) (f:cnf)
  : Lemma (requires node_val vs g == gate_val asg below gt /\
                    (match gt with
                     | GIn _ -> True
                     | GAnd a b -> lit_val vs a == lit_val below a /\ lit_val vs b == lit_val below b
                     | GXor a b -> lit_val vs a == lit_val below a /\ lit_val vs b == lit_val below b))
          (ensures cnf_sat (model_of vs) (gate_cnf g gt f) == cnf_sat (model_of vs) f) =
  let x = LNode g false in
  let nx = LNode g true in
  match gt with
  | GIn _ -> ()
  | GAnd a b ->
    lit_val_lnot vs a; lit_val_lnot vs b;
    add_ok vs [x; lnot a; lnot b] f;
    add_ok vs [nx; b] (add [x; lnot a; lnot b] f);
    add_ok vs [nx; a] (add [nx; b] (add [x; lnot a; lnot b] f))
  | GXor a b ->
    lit_val_lnot vs a; lit_val_lnot vs b;
    add_ok vs [x; a; lnot b] f;
    add_ok vs [x; lnot a; b] (add [x; a; lnot b] f);
    add_ok vs [nx; lnot a; lnot b] (add [x; lnot a; b] (add [x; a; lnot b] f));
    add_ok vs [nx; a; b] (add [nx; lnot a; lnot b] (add [x; lnot a; b] (add [x; a; lnot b] f)))

let rec circ_cnf_ok (asg:assignment) (c full:circuit) (f:cnf)
  : Lemma (requires circ_wf c /\ ext c full)
          (ensures cnf_sat (model_of (eval asg full)) (circ_cnf c f) == cnf_sat (model_of (eval asg full)) f)
          (decreases c) =
  match c with
  | [] -> ()
  | g :: tl ->
    ext_tail g tl full;
    circ_cnf_ok asg tl full f;
    let vs = eval asg full in
    let below = eval asg tl in
    ext_lval asg c full (LNode (length tl) false);
    assert (node_val vs (length tl) == gate_val asg below g);
    (match g with
     | GIn _ -> ()
     | GAnd a b -> ext_lval asg tl full a; ext_lval asg tl full b
     | GXor a b -> ext_lval asg tl full a; ext_lval asg tl full b);
    gate_cnf_ok vs (length tl) g asg below (circ_cnf tl f)
#pop-options

(* The same two functions with the length passed down, so that the checker
   runs in linear time; to_cnf uses these. *)
let wf_n (n:nat) (l:lit) : bool =
  match l with
  | LConst _ -> true
  | LNode id _ -> id < n

let gate_wf_n (n:nat) (gt:gate) : bool =
  match gt with
  | GIn _ -> true
  | GAnd a b -> wf_n n a && wf_n n b
  | GXor a b -> wf_n n a && wf_n n b

let rec circ_wf_n (c:circuit) (n:nat{n == length c}) : bool =
  match c with
  | [] -> true
  | g :: tl -> gate_wf_n (n - 1) g && circ_wf_n tl (n - 1)

let rec circ_cnf_n (c:circuit) (n:nat{n == length c}) (f:cnf) : cnf =
  match c with
  | [] -> f
  | g :: tl -> gate_cnf (n - 1) g (circ_cnf_n tl (n - 1) f)

let rec circ_wf_n_eq (c:circuit)
  : Lemma (ensures circ_wf_n c (length c) == circ_wf c) (decreases c) =
  match c with
  | [] -> ()
  | _ :: tl -> circ_wf_n_eq tl

let rec circ_cnf_n_eq (c:circuit) (f:cnf)
  : Lemma (ensures circ_cnf_n c (length c) f == circ_cnf c f) (decreases c) =
  match c with
  | [] -> ()
  | _ :: tl -> circ_cnf_n_eq tl f

let to_cnf (c:circuit) (out:lit) : option cnf =
  let n = length c in
  if circ_wf_n c n && wf_n n out then Some (circ_cnf_n c n (add [out] [])) else None

let to_cnf_point (c:circuit) (out:lit) (asg:assignment)
  : Lemma (requires (match to_cnf c out with | Some f -> cnf_unsat f | None -> False))
          (ensures lval asg c out == false) =
  let vs = eval asg c in
  circ_wf_n_eq c; circ_cnf_n_eq c (add [out] []);
  circ_cnf_ok asg c c (add [out] []);
  add_ok vs [out] []

let to_cnf_sound (c:circuit) (out:lit)
  : Lemma (requires (match to_cnf c out with | Some f -> cnf_unsat f | None -> False))
          (ensures forall (asg:assignment). lval asg c out == false) =
  Classical.forall_intro (Classical.move_requires (to_cnf_point c out))
