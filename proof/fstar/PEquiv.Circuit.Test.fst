(* Structural hashing, by evaluation: a gate asked for again (in either order of its inputs, and for
   a XOR with either input negated) is the node built the first time, and adds nothing to the
   circuit. PEquiv.Circuit proves that every literal means what it should, which holds with or
   without the tables; these checks are what tell that the tables are used at all. *)
module PEquiv.Circuit.Test

open PEquiv.Circuit

let c0 : circuit = fst (mk_in (fst (mk_in empty 0)) 1)
let a : lit = LNode 0 false
let b : lit = LNode 1 false

let and_ab = mk_and c0 a b
let and_ba = mk_and (fst and_ab) b a
let and_nab = mk_and (fst and_ba) (lnot a) b
let xor_ab = mk_xor (fst and_nab) a b
let xor_bna = mk_xor (fst xor_ab) b (lnot a)
let xor_nanb = mk_xor (fst xor_bna) (lnot a) (lnot b)

let _ = assert_norm ((fst and_ab).size == 3 /\ snd and_ab == LNode 2 false)
(* The same AND with its inputs swapped: the same node. *)
let _ = assert_norm ((fst and_ba).size == 3 /\ snd and_ba == LNode 2 false)
(* A different AND: a new node. *)
let _ = assert_norm ((fst and_nab).size == 4 /\ snd and_nab == LNode 3 false)
let _ = assert_norm ((fst xor_ab).size == 5 /\ snd xor_ab == LNode 4 false)
(* b xor (not a) is not (a xor b): the same node, negated. *)
let _ = assert_norm ((fst xor_bna).size == 5 /\ snd xor_bna == LNode 4 true)
let _ = assert_norm ((fst xor_nanb).size == 5 /\ snd xor_nanb == LNode 4 false)
(* A word built twice from the same inputs adds no gate the second time. *)
let sum1 = add_word c0 [a; b] [b; a]
let sum2 = add_word (let (c, _, _) = sum1 in c) [a; b] [b; a]
let _ = assert_norm ((let (c, _, _) = sum2 in c.size) == (let (c, _, _) = sum1 in c.size))
let _ = assert_norm ((let (_, r, _) = sum2 in r) == (let (_, r, _) = sum1 in r))
