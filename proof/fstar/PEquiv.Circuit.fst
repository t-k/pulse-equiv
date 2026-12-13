(* Boolean circuits with sharing, and word-level operations built from them.

   A circuit is an append-only list of gates. Every builder returns the grown
   circuit and the literals of its result, and comes with a lemma that relates
   the value of those literals, under any assignment of the inputs, to the
   arithmetic meaning of the operation. The symbolic executor is built from
   these, so its formulas mean what PEquiv.Sem says. *)
module PEquiv.Circuit

open FStar.List.Tot
open PEquiv.Trie

type lit =
  | LConst : bool -> lit
  | LNode : id:nat -> neg:bool -> lit

type gate =
  | GIn : var:nat -> gate
  | GAnd : lit -> lit -> gate
  | GXor : lit -> lit -> gate

(* The gate with id `id` (the number of gates below it), and the gates below it. *)
let rec gate_at (gs:list gate) (id:nat{id < length gs}) : Tot gate (decreases gs) =
  match gs with
  | g :: tl -> if id = length tl then g else gate_at tl id

let rec below (gs:list gate) (id:nat{id < length gs}) : Tot (list gate) (decreases gs) =
  match gs with
  | _ :: tl -> if id = length tl then tl else below tl id

let wf_g (gs:list gate) (l:lit) : bool =
  match l with
  | LConst _ -> true
  | LNode id _ -> id < length gs

(* A literal as a number: node id twice, plus one when negated. The gate tables are keyed by the
   numbers of a gate's inputs. *)
let enc (l:lit) : nat =
  match l with
  | LConst _ -> 0
  | LNode id neg -> 2 * id + (if neg then 1 else 0)

(* An entry (ka, kb) -> id of a gate table: the gate with that id is an AND (is_and) or a XOR of
   the nodes numbered ka and kb, both below it. *)
let entry (is_and:bool) (gs:list gate) (ka kb id:nat) : bool =
  id < length gs &&
  (match gate_at gs id with
   | GAnd a b -> is_and && LNode? a && LNode? b && enc a = ka && enc b = kb &&
                 wf_g (below gs id) a && wf_g (below gs id) b
   | GXor a b -> not is_and && LNode? a && LNode? b && enc a = ka && enc b = kb &&
                 wf_g (below gs id) a && wf_g (below gs id) b
   | GIn _ -> false)

let tab_ok (is_and:bool) (t:trie2 nat) (gs:list gate) : prop =
  forall (ka kb:nat). {:pattern (find2 t ka kb)}
    (match find2 t ka kb with | None -> True | Some id -> entry is_and gs ka kb id == true)

(* Newest gate first. The id of a gate is the number of gates below it. The
   number of gates is kept next to the list, so that adding a gate takes
   constant time in the extracted checker (computing the length of the list
   for every new gate made building a circuit quadratic).

   The AND and XOR gates are also kept in tables keyed by their inputs (structural hashing): a
   gate asked for twice is built once. Two sides that compute the same thing the same way then
   share their nodes, and the solver has nothing to prove about that part. Without it, CaDiCaL
   did not show two copies of one 64-bit urem equal within 120 s (Kissat took 0.5 s). *)
type circuit = {
  gates : list gate;
  size : n:nat{n == length gates};
  ands : t:trie2 nat{tab_ok true t gates};
  xors : t:trie2 nat{tab_ok false t gates}
}

let empty : circuit = { gates = []; size = 0; ands = Leaf; xors = Leaf }

let entry_push (is_and:bool) (gs:list gate) (g:gate) (ka kb id:nat)
  : Lemma (requires entry is_and gs ka kb id) (ensures entry is_and (g :: gs) ka kb id) = ()

let tab_push (is_and:bool) (t:trie2 nat) (gs:list gate) (g:gate)
  : Lemma (requires tab_ok is_and t gs) (ensures tab_ok is_and t (g :: gs)) =
  let aux (ka kb:nat)
    : Lemma (match find2 t ka kb with | None -> True | Some id -> entry is_and (g :: gs) ka kb id == true) =
    match find2 t ka kb with
    | None -> ()
    | Some id -> entry_push is_and gs g ka kb id
  in
  FStar.Classical.forall_intro_2 aux

(* A gate that goes into no table (an input). *)
let push (c:circuit) (g:gate) : circuit =
  tab_push true c.ands c.gates g; tab_push false c.xors c.gates g;
  { gates = g :: c.gates; size = c.size + 1; ands = c.ands; xors = c.xors }

let tab_insert (is_and:bool) (t:trie2 nat) (gs:list gate) (a b:lit)
  : Lemma (requires tab_ok is_and t gs /\ LNode? a /\ LNode? b /\ wf_g gs a /\ wf_g gs b)
          (ensures (let g = if is_and then GAnd a b else GXor a b in
                    tab_ok is_and (insert2 t (enc a) (enc b) (length gs)) (g :: gs))) =
  let g = if is_and then GAnd a b else GXor a b in
  let t' = insert2 t (enc a) (enc b) (length gs) in
  let aux (ka kb:nat)
    : Lemma (match find2 t' ka kb with | None -> True | Some id -> entry is_and (g :: gs) ka kb id == true) =
    find2_insert2 t (enc a) (enc b) (length gs) ka kb;
    if ka = enc a && kb = enc b then ()
    else match find2 t ka kb with
         | None -> ()
         | Some id -> entry_push is_and gs g ka kb id
  in
  FStar.Classical.forall_intro_2 aux

(* A node below n. Asking wf_g of c.gates instead counts the gates, which made building a
   circuit quadratic (3.4 s instead of 0.16 s for 34,000 gates). *)
let node_below (n:nat) (l:lit) : bool =
  match l with
  | LConst _ -> false
  | LNode id _ -> id < n

(* An AND or XOR gate, entered in its table when its inputs are nodes below it. *)
let push_gate (is_and:bool) (c:circuit) (a b:lit) : circuit =
  let g = if is_and then GAnd a b else GXor a b in
  let keep = node_below c.size a && node_below c.size b in
  if is_and then begin
    tab_push false c.xors c.gates g;
    if keep then (tab_insert true c.ands c.gates a b;
                  { gates = g :: c.gates; size = c.size + 1; ands = insert2 c.ands (enc a) (enc b) c.size; xors = c.xors })
    else (tab_push true c.ands c.gates g;
          { gates = g :: c.gates; size = c.size + 1; ands = c.ands; xors = c.xors })
  end else begin
    tab_push true c.ands c.gates g;
    if keep then (tab_insert false c.xors c.gates a b;
                  { gates = g :: c.gates; size = c.size + 1; ands = c.ands; xors = insert2 c.xors (enc a) (enc b) c.size })
    else (tab_push false c.xors c.gates g;
          { gates = g :: c.gates; size = c.size + 1; ands = c.ands; xors = c.xors })
  end

type assignment = nat -> bool

let rec node_val (vs:list bool) (id:nat) : bool =
  match vs with
  | [] -> false
  | v :: tl -> if id = length tl then v else node_val tl id

let lit_val (vs:list bool) (l:lit) : bool =
  match l with
  | LConst b -> b
  | LNode id neg -> node_val vs id <> neg

let gate_val (asg:assignment) (vs:list bool) (g:gate) : bool =
  match g with
  | GIn v -> asg v
  | GAnd a b -> lit_val vs a && lit_val vs b
  | GXor a b -> lit_val vs a <> lit_val vs b

(* The value of every gate of a list, newest first. *)
let rec eval_g (asg:assignment) (gs:list gate) : list bool =
  match gs with
  | [] -> []
  | g :: tl -> let vs = eval_g asg tl in gate_val asg vs g :: vs

let eval (asg:assignment) (c:circuit) : list bool = eval_g asg c.gates

let lval (asg:assignment) (c:circuit) (l:lit) : bool = lit_val (eval asg c) l

let rec eval_g_length (asg:assignment) (gs:list gate)
  : Lemma (length (eval_g asg gs) == length gs) [SMTPat (eval_g asg gs)] =
  match gs with
  | [] -> ()
  | _ :: tl -> eval_g_length asg tl

let eval_length (asg:assignment) (c:circuit)
  : Lemma (length (eval asg c) == c.size) [SMTPat (eval asg c)] =
  eval_g_length asg c.gates

let wf (c:circuit) (l:lit) : bool =
  match l with
  | LConst _ -> true
  | LNode id _ -> id < c.size

(* gs' is gs with zero or more gates added. *)
let rec ext_g (gs gs':list gate) : Tot bool (decreases gs') =
  gs = gs' || (match gs' with | [] -> false | _ :: tl -> ext_g gs tl)

let ext (c c':circuit) : bool = ext_g c.gates c'.gates

let rec ext_g_length (gs gs':list gate)
  : Lemma (requires ext_g gs gs') (ensures length gs <= length gs') (decreases gs') =
  if gs = gs' then () else match gs' with | _ :: tl -> ext_g_length gs tl

let ext_length (c c':circuit)
  : Lemma (requires ext c c') (ensures c.size <= c'.size) =
  ext_g_length c.gates c'.gates

let rec ext_g_trans (g1 g2 g3:list gate)
  : Lemma (requires ext_g g1 g2 /\ ext_g g2 g3) (ensures ext_g g1 g3) (decreases g3) =
  if g2 = g3 then () else match g3 with | _ :: tl -> ext_g_trans g1 g2 tl

let ext_trans (c1 c2 c3:circuit)
  : Lemma (requires ext c1 c2 /\ ext c2 c3) (ensures ext c1 c3) =
  ext_g_trans c1.gates c2.gates c3.gates

let ext_wf (c c':circuit) (l:lit)
  : Lemma (requires ext c c' /\ wf c l) (ensures wf c' l) =
  ext_length c c'

let rec ext_g_lval (asg:assignment) (gs gs':list gate) (l:lit)
  : Lemma (requires ext_g gs gs' /\ wf_g gs l)
          (ensures lit_val (eval_g asg gs') l == lit_val (eval_g asg gs) l) (decreases gs') =
  if gs = gs' then ()
  else match gs' with
       | _ :: tl -> ext_g_lval asg gs tl l; ext_g_length gs tl

(* Adding gates never changes the value of an existing literal. *)
let ext_lval (asg:assignment) (c c':circuit) (l:lit)
  : Lemma (requires ext c c' /\ wf c l) (ensures lval asg c' l == lval asg c l) =
  ext_g_lval asg c.gates c'.gates l

(* ---- a gate found in a table ---- *)

let rec below_length (gs:list gate) (id:nat{id < length gs})
  : Lemma (ensures length (below gs id) == id) (decreases gs) =
  match gs with
  | _ :: tl -> if id = length tl then () else below_length tl id

let rec below_ext (gs:list gate) (id:nat{id < length gs})
  : Lemma (ensures ext_g (below gs id) gs) (decreases gs) =
  match gs with
  | _ :: tl -> if id = length tl then () else (below_ext tl id; ext_g_trans (below tl id) tl gs)

(* A node has the value of its gate, computed from the gates below it. *)
let rec node_at (asg:assignment) (gs:list gate) (id:nat{id < length gs})
  : Lemma (ensures node_val (eval_g asg gs) id == gate_val asg (eval_g asg (below gs id)) (gate_at gs id))
          (decreases gs) =
  match gs with
  | _ :: tl -> if id = length tl then () else node_at asg tl id

let enc_inj (a b:lit)
  : Lemma (requires LNode? a /\ LNode? b /\ enc a = enc b) (ensures a == b) = ()

(* The value of an inner literal of the gate `id`, read at the gate and in the whole circuit. *)
let inner_val (asg:assignment) (gs:list gate) (id:nat{id < length gs}) (a:lit)
  : Lemma (requires wf_g (below gs id) a)
          (ensures lit_val (eval_g asg (below gs id)) a == lit_val (eval_g asg gs) a) =
  below_ext gs id;
  ext_g_lval asg (below gs id) gs a

(* A table hit for the inputs x and y (as numbers): the node is the gate of x and y. *)
let hit_ok (asg:assignment) (is_and:bool) (c:circuit) (x y:lit) (id:nat)
  : Lemma (requires LNode? x /\ LNode? y /\
                    find2 (if is_and then c.ands else c.xors) (enc x) (enc y) == Some id)
          (ensures id < c.size /\
                   node_val (eval asg c) id ==
                   (if is_and then lval asg c x && lval asg c y else lval asg c x <> lval asg c y)) =
  let gs = c.gates in
  assert (entry is_and gs (enc x) (enc y) id);
  node_at asg gs id;
  match gate_at gs id with
  | GAnd a b | GXor a b ->
    enc_inj a x; enc_inj b y;
    inner_val asg gs id a; inner_val asg gs id b

let order (a b:lit) : lit & lit = if enc a <= enc b then (a, b) else (b, a)

let plain (l:lit{LNode? l}) : lit =
  match l with
  | LNode id _ -> LNode id false

let neg_of (l:lit{LNode? l}) : bool =
  match l with
  | LNode _ n -> n

(* ---- single gates, with constant folding ---- *)

let lnot (l:lit) : lit =
  match l with
  | LConst b -> LConst (not b)
  | LNode id neg -> LNode id (not neg)

let mk_in (c:circuit) (v:nat) : circuit & lit = (push c (GIn v), LNode c.size false)

(* A literal and its complement fold too: a mux whose arms differ by a constant bit (the CRC
   step `s ? a xor 1 : a`) then costs one gate instead of three, and the solver no longer
   has to find that `a xor (not a)` is always true. *)
let mk_and (c:circuit) (a b:lit) : circuit & lit =
  match a, b with
  | LConst x, _ -> if x then (c, b) else (c, LConst false)
  | _, LConst y -> if y then (c, a) else (c, LConst false)
  | _ ->
    if a = b then (c, a)
    else if a = lnot b then (c, LConst false)
    else
      let (x, y) = order a b in
      match find2 c.ands (enc x) (enc y) with
      | Some id -> (c, LNode id false)
      | None -> (push_gate true c x y, LNode c.size false)

(* A XOR is kept on the plain nodes, and the negations go to its result: a xor (not b) is the
   same node as a xor b, negated. *)
let mk_xor (c:circuit) (a b:lit) : circuit & lit =
  match a, b with
  | LConst x, _ -> (c, (if x then lnot b else b))
  | _, LConst y -> (c, (if y then lnot a else a))
  | _ ->
    if a = b then (c, LConst false)
    else if a = lnot b then (c, LConst true)
    else
      let n = neg_of a <> neg_of b in
      let (x, y) = order (plain a) (plain b) in
      match find2 c.xors (enc x) (enc y) with
      | Some id -> (c, LNode id n)
      | None -> (push_gate false c x y, LNode c.size n)

let mk_or (c:circuit) (a b:lit) : circuit & lit =
  let (c', r) = mk_and c (lnot a) (lnot b) in
  (c', lnot r)

(* s ? a : b, as b xor (s and (a xor b)); a constant selector or equal arms
   add no gate. *)
let mk_mux (c:circuit) (s a b:lit) : circuit & lit =
  match s with
  | LConst true -> (c, a)
  | LConst false -> (c, b)
  | _ ->
    if a = b then (c, a)
    else
      let (c1, d) = mk_xor c a b in
      let (c2, m) = mk_and c1 s d in
      mk_xor c2 b m

let lnot_ok (asg:assignment) (c:circuit) (l:lit)
  : Lemma (wf c (lnot l) == wf c l /\ lval asg c (lnot l) == not (lval asg c l)) = ()

let mk_in_ok (asg:assignment) (c:circuit) (v:nat)
  : Lemma (let (c', r) = mk_in c v in ext c c' /\ wf c' r /\ lval asg c' r == asg v) = ()

let mk_and_ok (asg:assignment) (c:circuit) (a b:lit)
  : Lemma (requires wf c a /\ wf c b)
          (ensures (let (c', r) = mk_and c a b in
                    ext c c' /\ wf c' r /\ lval asg c' r == (lval asg c a && lval asg c b))) =
  match a, b with
  | LConst _, _ | _, LConst _ -> ()
  | _ ->
    if a = b || a = lnot b then ()
    else
      let (x, y) = order a b in
      match find2 c.ands (enc x) (enc y) with
      | Some id -> hit_ok asg true c x y id
      | None -> ()

let mk_xor_ok (asg:assignment) (c:circuit) (a b:lit)
  : Lemma (requires wf c a /\ wf c b)
          (ensures (let (c', r) = mk_xor c a b in
                    ext c c' /\ wf c' r /\ lval asg c' r == (lval asg c a <> lval asg c b))) =
  match a, b with
  | LConst _, _ | _, LConst _ -> ()
  | _ ->
    if a = b || a = lnot b then ()
    else
      let (x, y) = order (plain a) (plain b) in
      match find2 c.xors (enc x) (enc y) with
      | Some id -> hit_ok asg false c x y id
      | None -> ()

let mk_or_ok (asg:assignment) (c:circuit) (a b:lit)
  : Lemma (requires wf c a /\ wf c b)
          (ensures (let (c', r) = mk_or c a b in
                    ext c c' /\ wf c' r /\ lval asg c' r == (lval asg c a || lval asg c b))) =
  mk_and_ok asg c (lnot a) (lnot b)

let mk_mux_ok (asg:assignment) (c:circuit) (s a b:lit)
  : Lemma (requires wf c s /\ wf c a /\ wf c b)
          (ensures (let (c', r) = mk_mux c s a b in
                    ext c c' /\ wf c' r /\
                    lval asg c' r == (if lval asg c s then lval asg c a else lval asg c b))) =
  match s with
  | LConst _ -> ()
  | _ ->
    if a = b then ()
    else begin
      let (c1, d) = mk_xor c a b in
      mk_xor_ok asg c a b;
      ext_wf c c1 s; ext_lval asg c c1 s;
      let (c2, m) = mk_and c1 s d in
      mk_and_ok asg c1 s d;
      ext_trans c c1 c2;
      ext_wf c c2 b; ext_lval asg c c2 b;
      mk_xor_ok asg c2 b m;
      let (c3, _) = mk_xor c2 b m in
      ext_trans c c2 c3
    end

(* ---- words: lists of literals, least significant bit first ---- *)

let rec wfs (c:circuit) (bs:list lit) : bool =
  match bs with
  | [] -> true
  | b :: tl -> wf c b && wfs c tl

let b2n (b:bool) : nat = if b then 1 else 0

let rec bval (asg:assignment) (c:circuit) (bs:list lit) : nat =
  match bs with
  | [] -> 0
  | b :: tl -> b2n (lval asg c b) + 2 * bval asg c tl

let rec bval_bound (asg:assignment) (c:circuit) (bs:list lit)
  : Lemma (bval asg c bs < pow2 (length bs)) =
  match bs with
  | [] -> ()
  | _ :: tl -> bval_bound asg c tl

let rec ext_wfs (c c':circuit) (bs:list lit)
  : Lemma (requires ext c c' /\ wfs c bs) (ensures wfs c' bs) =
  match bs with
  | [] -> ()
  | b :: tl -> ext_wf c c' b; ext_wfs c c' tl

let rec ext_bval (asg:assignment) (c c':circuit) (bs:list lit)
  : Lemma (requires ext c c' /\ wfs c bs) (ensures bval asg c' bs == bval asg c bs) =
  match bs with
  | [] -> ()
  | b :: tl -> ext_lval asg c c' b; ext_bval asg c c' tl

(* ---- addition ---- *)

let full_add (c:circuit) (x y cin:lit) : circuit & lit & lit =
  match x, y, cin with
  | LConst true, _, _ ->
    let (c1, s) = mk_xor c (lnot y) cin in
    let (c2, cout) = mk_or c1 y cin in
    (c2, s, cout)
  | _, LConst true, _ ->
    let (c1, s) = mk_xor c (lnot x) cin in
    let (c2, cout) = mk_or c1 x cin in
    (c2, s, cout)
  | _, _, LConst true ->
    let (c1, t) = mk_xor c x y in
    let (c2, cout) = mk_or c1 x y in
    (c2, lnot t, cout)
  | _ ->
    let (c1, t) = mk_xor c x y in
    let (c2, s) = mk_xor c1 t cin in
    let (c3, g) = mk_and c2 x y in
    let (c4, p) = mk_and c3 t cin in
    let (c5, cout) = mk_or c4 g p in
    (c5, s, cout)

let full_add_ok (asg:assignment) (c:circuit) (x y cin:lit)
  : Lemma (requires wf c x /\ wf c y /\ wf c cin)
          (ensures (let (c', s, cout) = full_add c x y cin in
                    ext c c' /\ wf c' s /\ wf c' cout /\
                    b2n (lval asg c' s) + 2 * b2n (lval asg c' cout) ==
                    b2n (lval asg c x) + b2n (lval asg c y) + b2n (lval asg c cin))) =
  match x, y, cin with
  | LConst true, _, _ ->
    lnot_ok asg c y;
    let (c1, s) = mk_xor c (lnot y) cin in
    mk_xor_ok asg c (lnot y) cin;
    ext_wf c c1 y; ext_lval asg c c1 y;
    ext_wf c c1 cin; ext_lval asg c c1 cin;
    let (c2, _) = mk_or c1 y cin in
    mk_or_ok asg c1 y cin;
    ext_trans c c1 c2;
    ext_wf c1 c2 s; ext_lval asg c1 c2 s
  | _, LConst true, _ ->
    lnot_ok asg c x;
    let (c1, s) = mk_xor c (lnot x) cin in
    mk_xor_ok asg c (lnot x) cin;
    ext_wf c c1 x; ext_lval asg c c1 x;
    ext_wf c c1 cin; ext_lval asg c c1 cin;
    let (c2, _) = mk_or c1 x cin in
    mk_or_ok asg c1 x cin;
    ext_trans c c1 c2;
    ext_wf c1 c2 s; ext_lval asg c1 c2 s
  | _, _, LConst true ->
    let (c1, t) = mk_xor c x y in
    mk_xor_ok asg c x y;
    ext_wf c c1 x; ext_lval asg c c1 x;
    ext_wf c c1 y; ext_lval asg c c1 y;
    let (c2, _) = mk_or c1 x y in
    mk_or_ok asg c1 x y;
    ext_trans c c1 c2;
    ext_wf c1 c2 t; ext_lval asg c1 c2 t;
    lnot_ok asg c2 t
  | _ ->
    let (c1, t) = mk_xor c x y in
    mk_xor_ok asg c x y;
    ext_wf c c1 cin; ext_lval asg c c1 cin;
    let (c2, s) = mk_xor c1 t cin in
    mk_xor_ok asg c1 t cin;
    ext_trans c c1 c2;
    ext_wf c c2 x; ext_wf c c2 y; ext_lval asg c c2 x; ext_lval asg c c2 y;
    let (c3, g) = mk_and c2 x y in
    mk_and_ok asg c2 x y;
    ext_trans c c2 c3; ext_trans c1 c2 c3;
    ext_wf c1 c3 t; ext_lval asg c1 c3 t;
    ext_wf c c3 cin; ext_lval asg c c3 cin;
    let (c4, p) = mk_and c3 t cin in
    mk_and_ok asg c3 t cin;
    ext_wf c3 c4 g; ext_lval asg c3 c4 g;
    let (c5, cout) = mk_or c4 g p in
    mk_or_ok asg c4 g p;
    ext_trans c3 c4 c5; ext_trans c c3 c5; ext_trans c2 c3 c5;
    ext_wf c2 c5 s; ext_lval asg c2 c5 s

let add_step_arith (n:nat) (s cout x y cin rest co xt yt:nat)
  : Lemma (requires s + 2 * cout == x + y + cin /\ rest + pow2 n * co == xt + yt + cout)
          (ensures (s + 2 * rest) + pow2 (n + 1) * co == (x + 2 * xt) + (y + 2 * yt) + cin) =
  FStar.Math.Lemmas.pow2_double_mult n;
  FStar.Math.Lemmas.paren_mul_right 2 (pow2 n) co

let rec add_bits (c:circuit) (xs ys:list lit) (cin:lit)
  : Tot (circuit & list lit & lit) (decreases xs) =
  match xs, ys with
  | x :: xt, y :: yt ->
    let (c1, s, cout) = full_add c x y cin in
    let (c2, rest, co) = add_bits c1 xt yt cout in
    (c2, s :: rest, co)
  | _ -> (c, [], cin)

(* The sum bits and the carry out hold xs + ys + cin exactly. *)
let rec add_bits_ok (asg:assignment) (c:circuit) (xs ys:list lit) (cin:lit)
  : Lemma (requires wfs c xs /\ wfs c ys /\ wf c cin /\ length xs == length ys)
          (ensures (let (c', rs, co) = add_bits c xs ys cin in
                    ext c c' /\ wfs c' rs /\ wf c' co /\ length rs == length xs /\
                    bval asg c' rs + pow2 (length xs) * b2n (lval asg c' co) ==
                    bval asg c xs + bval asg c ys + b2n (lval asg c cin)))
          (decreases xs) =
  match xs, ys with
  | x :: xt, y :: yt ->
    let (c1, s, cout) = full_add c x y cin in
    full_add_ok asg c x y cin;
    ext_wfs c c1 xt; ext_wfs c c1 yt;
    ext_bval asg c c1 xt; ext_bval asg c c1 yt;
    let (c2, rest, co) = add_bits c1 xt yt cout in
    add_bits_ok asg c1 xt yt cout;
    ext_trans c c1 c2;
    ext_wf c1 c2 s; ext_lval asg c1 c2 s;
    assert (bval asg c2 (s :: rest) == b2n (lval asg c2 s) + 2 * bval asg c2 rest);
    assert (bval asg c xs == b2n (lval asg c x) + 2 * bval asg c xt);
    assert (bval asg c ys == b2n (lval asg c y) + 2 * bval asg c yt);
    add_step_arith (length xt)
      (b2n (lval asg c1 s)) (b2n (lval asg c1 cout))
      (b2n (lval asg c x)) (b2n (lval asg c y)) (b2n (lval asg c cin))
      (bval asg c2 rest) (b2n (lval asg c2 co)) (bval asg c1 xt) (bval asg c1 yt)
  | _ -> ()

(* Word addition as PEquiv.Sem defines it: the sum wraps, and the carry out is
   exactly the unsigned-overflow condition behind the nuw flag. *)
let add_word (c:circuit) (xs ys:list lit) : circuit & list lit & lit = add_bits c xs ys (LConst false)

let add_word_ok (asg:assignment) (c:circuit) (xs ys:list lit)
  : Lemma (requires wfs c xs /\ wfs c ys /\ length xs == length ys)
          (ensures (let (c', rs, co) = add_word c xs ys in
                    let w = length xs in
                    let sum = bval asg c xs + bval asg c ys in
                    ext c c' /\ wfs c' rs /\ wf c' co /\ length rs == w /\
                    bval asg c' rs == sum % pow2 w /\
                    lval asg c' co == (sum >= pow2 w))) =
  let (c', rs, co) = add_word c xs ys in
  let w = length xs in
  add_bits_ok asg c xs ys (LConst false);
  bval_bound asg c' rs;
  bval_bound asg c xs;
  bval_bound asg c ys;
  let carry = b2n (lval asg c' co) in
  FStar.Math.Lemmas.lemma_mod_plus (bval asg c' rs) carry (pow2 w);
  FStar.Math.Lemmas.small_mod (bval asg c' rs) (pow2 w)

(* ---- bitwise operations ---- *)

type bop = | BAnd | BOr | BXor

let bop_fn (op:bop) (x y:bool) : bool =
  match op with
  | BAnd -> x && y
  | BOr -> x || y
  | BXor -> x <> y

let mk_bop (op:bop) (c:circuit) (a b:lit) : circuit & lit =
  match op with
  | BAnd -> mk_and c a b
  | BOr -> mk_or c a b
  | BXor -> mk_xor c a b

let mk_bop_ok (asg:assignment) (op:bop) (c:circuit) (a b:lit)
  : Lemma (requires wf c a /\ wf c b)
          (ensures (let (c', r) = mk_bop op c a b in
                    ext c c' /\ wf c' r /\ lval asg c' r == bop_fn op (lval asg c a) (lval asg c b))) =
  match op with
  | BAnd -> mk_and_ok asg c a b
  | BOr -> mk_or_ok asg c a b
  | BXor -> mk_xor_ok asg c a b

let split2 (b t:nat) : Lemma (requires b < 2) (ensures (b + 2 * t) % 2 == b /\ (b + 2 * t) / 2 == t) = ()

let rec bop_bits (op:bop) (c:circuit) (xs ys:list lit) : Tot (circuit & list lit) (decreases xs) =
  match xs, ys with
  | x :: xt, y :: yt ->
    let (c1, r) = mk_bop op c x y in
    let (c2, rs) = bop_bits op c1 xt yt in
    (c2, r :: rs)
  | _ -> (c, [])

let rec bop_bits_ok (asg:assignment) (op:bop) (c:circuit) (xs ys:list lit)
  : Lemma (requires wfs c xs /\ wfs c ys /\ length xs == length ys)
          (ensures (let (c', rs) = bop_bits op c xs ys in
                    ext c c' /\ wfs c' rs /\ length rs == length xs /\
                    bval asg c' rs ==
                    PEquiv.Sem.bitwise (bop_fn op) (length xs) (bval asg c xs) (bval asg c ys)))
          (decreases xs) =
  match xs, ys with
  | x :: xt, y :: yt ->
    let (c1, r) = mk_bop op c x y in
    mk_bop_ok asg op c x y;
    ext_wfs c c1 xt; ext_wfs c c1 yt;
    ext_bval asg c c1 xt; ext_bval asg c c1 yt;
    let (c2, rs) = bop_bits op c1 xt yt in
    bop_bits_ok asg op c1 xt yt;
    ext_trans c c1 c2;
    ext_wf c1 c2 r; ext_lval asg c1 c2 r;
    assert (bval asg c xs == b2n (lval asg c x) + 2 * bval asg c xt);
    assert (bval asg c ys == b2n (lval asg c y) + 2 * bval asg c yt);
    split2 (b2n (lval asg c x)) (bval asg c xt);
    split2 (b2n (lval asg c y)) (bval asg c yt);
    assert (PEquiv.Sem.bitwise (bop_fn op) (length xs) (bval asg c xs) (bval asg c ys) ==
            b2n (bop_fn op (lval asg c x) (lval asg c y)) +
            2 * PEquiv.Sem.bitwise (bop_fn op) (length xt) (bval asg c xt) (bval asg c yt))
  | _ -> ()

(* ---- complement, subtraction, unsigned comparison ---- *)

let rec not_bits (xs:list lit) : list lit =
  match xs with
  | [] -> []
  | x :: tl -> lnot x :: not_bits tl

let rec not_bits_ok (asg:assignment) (c:circuit) (xs:list lit)
  : Lemma (requires wfs c xs)
          (ensures wfs c (not_bits xs) /\ length (not_bits xs) == length xs /\
                   bval asg c (not_bits xs) + bval asg c xs == pow2 (length xs) - 1) =
  match xs with
  | [] -> ()
  | x :: tl -> not_bits_ok asg c tl; lnot_ok asg c x

(* xs - ys as xs + not ys + 1. The carry out is set exactly when xs >= ys. *)
let sub_word (c:circuit) (xs ys:list lit) : circuit & list lit & lit =
  add_bits c xs (not_bits ys) (LConst true)

let sub_word_ok (asg:assignment) (c:circuit) (xs ys:list lit)
  : Lemma (requires wfs c xs /\ wfs c ys /\ length xs == length ys)
          (ensures (let (c', rs, co) = sub_word c xs ys in
                    let w = length xs in
                    let a = bval asg c xs in
                    let b = bval asg c ys in
                    ext c c' /\ wfs c' rs /\ wf c' co /\ length rs == w /\
                    bval asg c' rs == (a - b) % pow2 w /\
                    lval asg c' co == (a >= b))) =
  let (c', rs, co) = sub_word c xs ys in
  let w = length xs in
  not_bits_ok asg c ys;
  add_bits_ok asg c xs (not_bits ys) (LConst true);
  bval_bound asg c' rs;
  bval_bound asg c xs;
  bval_bound asg c ys;
  let carry = b2n (lval asg c' co) in
  (* rs + 2^w * carry == a - b + 2^w *)
  FStar.Math.Lemmas.lemma_mod_plus (bval asg c' rs) (carry - 1) (pow2 w);
  FStar.Math.Lemmas.small_mod (bval asg c' rs) (pow2 w)

(* ---- equality ---- *)

let rec eq_bits (c:circuit) (xs ys:list lit) : Tot (circuit & lit) (decreases xs) =
  match xs, ys with
  | x :: xt, y :: yt ->
    let (c1, d) = mk_xor c x y in
    let (c2, rest) = eq_bits c1 xt yt in
    mk_and c2 (lnot d) rest
  | _ -> (c, LConst true)

let rec eq_bits_ok (asg:assignment) (c:circuit) (xs ys:list lit)
  : Lemma (requires wfs c xs /\ wfs c ys /\ length xs == length ys)
          (ensures (let (c', r) = eq_bits c xs ys in
                    ext c c' /\ wf c' r /\
                    lval asg c' r == (bval asg c xs = bval asg c ys)))
          (decreases xs) =
  match xs, ys with
  | x :: xt, y :: yt ->
    let (c1, d) = mk_xor c x y in
    mk_xor_ok asg c x y;
    ext_wfs c c1 xt; ext_wfs c c1 yt;
    ext_bval asg c c1 xt; ext_bval asg c c1 yt;
    let (c2, rest) = eq_bits c1 xt yt in
    eq_bits_ok asg c1 xt yt;
    ext_wf c1 c2 d; ext_lval asg c1 c2 d;
    lnot_ok asg c2 d;
    mk_and_ok asg c2 (lnot d) rest;
    let (c3, _) = mk_and c2 (lnot d) rest in
    ext_trans c c1 c2; ext_trans c c2 c3;
    assert (bval asg c xs == b2n (lval asg c x) + 2 * bval asg c xt);
    assert (bval asg c ys == b2n (lval asg c y) + 2 * bval asg c yt)
  | _ -> ()

(* ---- selection ---- *)

let rec mux_bits (c:circuit) (s:lit) (xs ys:list lit) : Tot (circuit & list lit) (decreases xs) =
  match xs, ys with
  | x :: xt, y :: yt ->
    let (c1, r) = mk_mux c s x y in
    let (c2, rs) = mux_bits c1 s xt yt in
    (c2, r :: rs)
  | _ -> (c, [])

let rec mux_bits_ok (asg:assignment) (c:circuit) (s:lit) (xs ys:list lit)
  : Lemma (requires wf c s /\ wfs c xs /\ wfs c ys /\ length xs == length ys)
          (ensures (let (c', rs) = mux_bits c s xs ys in
                    ext c c' /\ wfs c' rs /\ length rs == length xs /\
                    bval asg c' rs == (if lval asg c s then bval asg c xs else bval asg c ys)))
          (decreases xs) =
  match xs, ys with
  | x :: xt, y :: yt ->
    let (c1, r) = mk_mux c s x y in
    mk_mux_ok asg c s x y;
    ext_wf c c1 s; ext_lval asg c c1 s;
    ext_wfs c c1 xt; ext_wfs c c1 yt;
    ext_bval asg c c1 xt; ext_bval asg c c1 yt;
    let (c2, rs) = mux_bits c1 s xt yt in
    mux_bits_ok asg c1 s xt yt;
    ext_trans c c1 c2;
    ext_wf c1 c2 r; ext_lval asg c1 c2 r
  | _ -> ()
