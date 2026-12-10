(* Finite maps from natural numbers, as binary tries: the key 0 is the root, an odd key k goes
   left with k / 2, an even key k > 0 goes right with k / 2 - 1. Every key has one path, of
   length about log2 k, so finding and adding take logarithmic time in the extracted checker
   whatever the order of the keys (the gate ids of a circuit only grow, which would make an
   unbalanced search tree a list).

   PEquiv.Circuit keeps the gates it has built in two of these, keyed by their inputs, so that
   a gate built twice is one node. *)
module PEquiv.Trie

type trie (a:eqtype) =
  | Leaf : trie a
  | Node : v:option a -> l:trie a -> r:trie a -> trie a

let rec find (#a:eqtype) (t:trie a) (k:nat) : Tot (option a) (decreases k) =
  match t with
  | Leaf -> None
  | Node v l r -> if k = 0 then v else if k % 2 = 1 then find l (k / 2) else find r (k / 2 - 1)

let rec insert (#a:eqtype) (t:trie a) (k:nat) (x:a) : Tot (trie a) (decreases k) =
  let (v, l, r) = match t with | Leaf -> (None, Leaf, Leaf) | Node v l r -> (v, l, r) in
  if k = 0 then Node (Some x) l r
  else if k % 2 = 1 then Node v (insert l (k / 2) x) r
  else Node v l (insert r (k / 2 - 1) x)

let rec find_insert (#a:eqtype) (t:trie a) (k:nat) (x:a) (k':nat)
  : Lemma (ensures find (insert t k x) k' == (if k = k' then Some x else find t k'))
          (decreases k) =
  let (l, r) = match t with | Leaf -> (Leaf, Leaf) | Node _ l r -> (l, r) in
  if k = 0 || k' = 0 then ()
  else if k % 2 = 1 then (if k' % 2 = 1 then find_insert l (k / 2) x (k' / 2))
  else (if k' % 2 = 0 then find_insert r (k / 2 - 1) x (k' / 2 - 1))

(* Maps from pairs of natural numbers: a trie of tries. *)
type trie2 (a:eqtype) = trie (trie a)

let find2 (#a:eqtype) (t:trie2 a) (i j:nat) : option a =
  match find t i with
  | None -> None
  | Some u -> find u j

let insert2 (#a:eqtype) (t:trie2 a) (i j:nat) (x:a) : trie2 a =
  let u = match find t i with | None -> Leaf | Some u -> u in
  insert t i (insert u j x)

let find2_insert2 (#a:eqtype) (t:trie2 a) (i j:nat) (x:a) (i' j':nat)
  : Lemma (find2 (insert2 t i j x) i' j' == (if i = i' && j = j' then Some x else find2 t i' j')) =
  let u = match find t i with | None -> Leaf | Some u -> u in
  find_insert t i (insert u j x) i';
  find_insert u j x j'
