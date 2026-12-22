(* Symbolic execution with merging.

   The state is a frontier of guarded entries, each standing at the start of a
   block's body with the phis already resolved. When the CFG reachable from
   block 0 is acyclic (a DAG), one step picks the waiting entries whose block
   has the smallest topological rank (falling back to the lowest-numbered block
   when a reachable cycle exists or if topological execution runs out of fuel
   or hits an unsupported instruction), merges entries sharing the same block
   and freeze count `k` (guards or-ed, environments selected by guard), and
   executes the block once.

   What is proved: every leaf whose guard is true under an assignment carries
   the value that the concrete run returns, for some amount of fuel. Nothing
   requires guards to be mutually exclusive. *)
module PEquiv.Sym.Front

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Sym.Scalar
open PEquiv.Sym.Ops
open PEquiv.Sym.Value
open PEquiv.Sym.Instr
open PEquiv.Sym.Mem
open PEquiv.Sym.Run
open PEquiv.Sym.Merge
module S = PEquiv.Sem
module L = PEquiv.Sem.Lemmas

type entry = { blk : nat; g : lit; env : senv; k : nat }
type leaf = lit & sscalar

(* The concrete world one assignment stands for. `reach` says which outcomes
   the run being explored has: for a whole function, those of PEquiv.Sem.run
   on its arguments; for a stretch between cut points, those of the run from
   the stretch's starting state. *)
noeq type ctx = { f : func; m : S.memory; orc : S.oracle; reach : S.outcome -> prop }

(* Whatever a run continued from here finishes with, the explored run has. *)
let truth (x:ctx) (blk:nat) (e:S.env) (k:nat) : prop =
  forall (fuel:nat). L.finished (L.brun x.f x.m x.orc fuel blk e k) ==>
                     x.reach (L.brun x.f x.m x.orc fuel blk e k)

let edge_truth (x:ctx) (blk target:nat) (e2:S.env) (k2:nat) : prop =
  forall (fuel:nat). L.finished (S.run_from x.f x.m x.orc fuel (Some blk) target e2 k2) ==>
                     x.reach (S.run_from x.f x.m x.orc fuel (Some blk) target e2 k2)

let truth_sub (x:ctx) (blk:nat) (e' e:S.env) (k:nat)
  : Lemma (requires L.sub e' e /\ truth x blk e k) (ensures truth x blk e' k) =
  let aux (fuel:nat)
    : Lemma (L.finished (L.brun x.f x.m x.orc fuel blk e' k) ==>
             x.reach (L.brun x.f x.m x.orc fuel blk e' k)) =
    if L.finished (L.brun x.f x.m x.orc fuel blk e' k) then L.brun_mono x.f x.m x.orc fuel blk e' e k in
  Classical.forall_intro aux

let entry_ok (asg:assignment) (x:ctx) (c:circuit) (e:entry) : prop =
  wf c e.g /\ senv_ok c e.env /\ (lval asg c e.g ==> truth x e.blk (senv_val asg c e.env) e.k)

let rec front_ok (asg:assignment) (x:ctx) (c:circuit) (fr:list entry) : prop =
  match fr with
  | [] -> True
  | e :: tl -> entry_ok asg x c e /\ front_ok asg x c tl

let leaf_ok (asg:assignment) (x:ctx) (c:circuit) (l:leaf) : prop =
  wf c (fst l) /\ sc_ok c (snd l) /\
  (lval asg c (fst l) ==> x.reach (S.Ret (S.VInt (sc_val asg c (snd l)))))

let rec leaves_ok (asg:assignment) (x:ctx) (c:circuit) (ls:list leaf) : prop =
  match ls with
  | [] -> True
  | l :: tl -> leaf_ok asg x c l /\ leaves_ok asg x c tl

let entry_ext (asg:assignment) (x:ctx) (c c':circuit) (e:entry)
  : Lemma (requires ext c c' /\ entry_ok asg x c e) (ensures entry_ok asg x c' e) =
  ext_wf c c' e.g; ext_lval asg c c' e.g; ext_senv asg c c' e.env

let rec front_ext (asg:assignment) (x:ctx) (c c':circuit) (fr:list entry)
  : Lemma (requires ext c c' /\ front_ok asg x c fr) (ensures front_ok asg x c' fr) =
  match fr with
  | [] -> ()
  | e :: tl -> entry_ext asg x c c' e; front_ext asg x c c' tl

let rec leaves_ext (asg:assignment) (x:ctx) (c c':circuit) (ls:list leaf)
  : Lemma (requires ext c c' /\ leaves_ok asg x c ls) (ensures leaves_ok asg x c' ls) =
  match ls with
  | [] -> ()
  | l :: tl ->
    ext_wf c c' (fst l); ext_lval asg c c' (fst l); ext_sc_ok asg c c' (snd l);
    leaves_ext asg x c c' tl

let rec front_append (asg:assignment) (x:ctx) (c:circuit) (a b:list entry)
  : Lemma (requires front_ok asg x c a /\ front_ok asg x c b) (ensures front_ok asg x c (a @ b)) =
  match a with
  | [] -> ()
  | _ :: tl -> front_append asg x c tl b

let rec leaves_append (asg:assignment) (x:ctx) (c:circuit) (a b:list leaf)
  : Lemma (requires leaves_ok asg x c a /\ leaves_ok asg x c b) (ensures leaves_ok asg x c (a @ b)) =
  match a with
  | [] -> ()
  | _ :: tl -> leaves_append asg x c tl b

(* ---- choosing what to run next ---- *)

(* Topological ranking for acyclic CFGs (Kahn's algorithm on blocks reachable from block 0).
   When the reachable subgraph is a DAG, each reachable block gets a unique rank respecting
   all edges so merge points wait until all predecessors have run (entries with different
   freeze counts `k` still run separately). When a reachable cycle exists, returns None so
   execution keeps the original block numbering (avoiding merging loop-entry constants into
   symbolic counters or reordering cyclic CFGs). All helpers are tail-recursive and use
   PEquiv.Trie for O((V + E) log V) preprocessing. *)
let add_unique_bounded (n:nat) (x:nat) (seen:PEquiv.Trie.trie bool) (acc:list nat)
  : PEquiv.Trie.trie bool & list nat =
  if x < n then
    match PEquiv.Trie.find seen x with
    | Some true -> (seen, acc)
    | _ -> (PEquiv.Trie.insert seen x true, x :: acc)
  else (seen, acc)

let rec dedup_cases_bounded (n:nat) (cases:list (nat & nat))
                            (seen:PEquiv.Trie.trie bool) (acc:list nat)
  : list nat =
  match cases with
  | [] -> acc
  | (_, t) :: tl ->
    let (seen', acc') = add_unique_bounded n t seen acc in
    dedup_cases_bounded n tl seen' acc'

let term_succs (n:nat) (t:terminator) : list nat =
  match t with
  | TRet _ _ -> []
  | TBr tgt -> if tgt < n then [tgt] else []
  | TCondBr _ l1 l2 ->
    let (s1, a1) = add_unique_bounded n l1 PEquiv.Trie.Leaf [] in
    let (_, a2) = add_unique_bounded n l2 s1 a1 in
    a2
  | TSwitch _ _ def cases ->
    let (s1, a1) = add_unique_bounded n def PEquiv.Trie.Leaf [] in
    dedup_cases_bounded n cases s1 a1

let rec build_adj (n:nat) (bs:list block) (i:nat) (acc:PEquiv.Trie.trie (list nat))
  : PEquiv.Trie.trie (list nat) =
  match bs with
  | [] -> acc
  | b :: tl -> build_adj n tl (i + 1) (PEquiv.Trie.insert acc i (term_succs n b.term))

let get_succs (adj:PEquiv.Trie.trie (list nat)) (u:nat) : list nat =
  match PEquiv.Trie.find adj u with
  | Some ss -> ss
  | None -> []

let rec push_unseen (ss:list nat) (work:list nat) (vis:PEquiv.Trie.trie bool) (acc:list nat)
  : list nat & PEquiv.Trie.trie bool & list nat =
  match ss with
  | [] -> (work, vis, acc)
  | v :: tl ->
    (match PEquiv.Trie.find vis v with
     | Some true -> push_unseen tl work vis acc
     | _ -> push_unseen tl (v :: work) (PEquiv.Trie.insert vis v true) (v :: acc))

let rec collect_reach (adj:PEquiv.Trie.trie (list nat)) (fuel:nat)
                      (work:list nat) (vis:PEquiv.Trie.trie bool) (acc:list nat)
  : Tot (PEquiv.Trie.trie bool & list nat) (decreases fuel) =
  if fuel = 0 then (vis, acc)
  else
    match work with
    | [] -> (vis, acc)
    | u :: rest ->
      let (work', vis', acc') = push_unseen (get_succs adj u) rest vis acc in
      collect_reach adj (fuel - 1) work' vis' acc'

let get_nat (t:PEquiv.Trie.trie nat) (k:nat) : nat =
  match PEquiv.Trie.find t k with
  | Some v -> v
  | None -> 0

let rec add_indegs (ss:list nat) (indeg:PEquiv.Trie.trie nat) : PEquiv.Trie.trie nat =
  match ss with
  | [] -> indeg
  | v :: tl -> add_indegs tl (PEquiv.Trie.insert indeg v (get_nat indeg v + 1))

let rec build_indeg (adj:PEquiv.Trie.trie (list nat)) (nodes:list nat) (indeg:PEquiv.Trie.trie nat)
  : PEquiv.Trie.trie nat =
  match nodes with
  | [] -> indeg
  | u :: tl -> build_indeg adj tl (add_indegs (get_succs adj u) indeg)

let rec init_ready (nodes:list nat) (indeg:PEquiv.Trie.trie nat) (acc:list nat) : list nat =
  match nodes with
  | [] -> acc
  | u :: tl ->
    if get_nat indeg u = 0 then init_ready tl indeg (u :: acc)
    else init_ready tl indeg acc

let rec dec_indegs (ss:list nat) (indeg:PEquiv.Trie.trie nat) (ready:list nat)
  : PEquiv.Trie.trie nat & list nat =
  match ss with
  | [] -> (indeg, ready)
  | v :: tl ->
    let d = get_nat indeg v in
    let d' = if d > 0 then d - 1 else 0 in
    let indeg' = PEquiv.Trie.insert indeg v d' in
    let ready' = if d = 1 then v :: ready else ready in
    dec_indegs tl indeg' ready'

let rec kahn (adj:PEquiv.Trie.trie (list nat)) (fuel:nat)
             (ready:list nat) (indeg:PEquiv.Trie.trie nat)
             (ranks:PEquiv.Trie.trie nat) (next_r:nat)
  : Tot (PEquiv.Trie.trie nat & nat) (decreases fuel) =
  if fuel = 0 then (ranks, next_r)
  else
    match ready with
    | [] -> (ranks, next_r)
    | u :: rest ->
      let ranks' = PEquiv.Trie.insert ranks u next_r in
      let (indeg', ready') = dec_indegs (get_succs adj u) indeg rest in
      kahn adj (fuel - 1) ready' indeg' ranks' (next_r + 1)

let topo_rank_opt (f:func) : option (nat -> nat) =
  let n = length f.blocks in
  if n <= 1 then None
  else
    let adj = build_adj n f.blocks 0 PEquiv.Trie.Leaf in
    let (_, reach) = collect_reach adj n [0] (PEquiv.Trie.insert PEquiv.Trie.Leaf 0 true) [0] in
    let rlen = length reach in
    let indeg = build_indeg adj reach PEquiv.Trie.Leaf in
    let ready = init_ready reach indeg [] in
    let (ranks, placed) = kahn adj rlen ready indeg PEquiv.Trie.Leaf 0 in
    if placed = rlen then
      Some (fun b -> match PEquiv.Trie.find ranks b with | Some r -> r | None -> n + b)
    else
      None

let rec min_blk (rank:nat -> nat) (fr:list entry) (best_b:nat) (best_r:nat) : nat =
  match fr with
  | [] -> best_b
  | e :: tl ->
    let r = rank e.blk in
    if r < best_r then min_blk rank tl e.blk r else min_blk rank tl best_b best_r

let rec first_k (b:nat) (fr:list entry) : option nat =
  match fr with
  | [] -> None
  | e :: tl -> if e.blk = b then Some e.k else first_k b tl

let rec all_at (b k:nat) (fr:list entry) : bool =
  match fr with
  | [] -> true
  | e :: tl -> e.blk = b && e.k = k && all_at b k tl

let rec split (b k:nat) (fr:list entry) : list entry & list entry =
  match fr with
  | [] -> ([], [])
  | e :: tl ->
    let (s, r) = split b k tl in
    if e.blk = b && e.k = k then (e :: s, r) else (s, e :: r)

let rec split_ok (asg:assignment) (x:ctx) (c:circuit) (b k:nat) (fr:list entry)
  : Lemma (requires front_ok asg x c fr)
          (ensures (let (s, r) = split b k fr in
                    front_ok asg x c s /\ front_ok asg x c r /\ all_at b k s)) =
  match fr with
  | [] -> ()
  | _ :: tl -> split_ok asg x c b k tl

(* ---- merging ---- *)

let merge2 (c:circuit) (a b:entry) : circuit & entry =
  let (c1, env) = merge_env c a.g a.env b.env a.env in
  let (c2, g) = mk_or c1 a.g b.g in
  (c2, { blk = a.blk; g = g; env = env; k = a.k })

#push-options "--z3rlimit 80"
let merge2_ok (asg:assignment) (x:ctx) (c:circuit) (a b:entry)
  : Lemma (requires entry_ok asg x c a /\ entry_ok asg x c b /\ a.blk == b.blk /\ a.k == b.k)
          (ensures (let (c', r) = merge2 c a b in
                    ext c c' /\ entry_ok asg x c' r /\ r.blk == a.blk /\ r.k == a.k)) =
  let (c1, env) = merge_env c a.g a.env b.env a.env in
  merge_env_ok asg c a.g a.env b.env a.env;
  ext_wf c c1 a.g; ext_lval asg c c1 a.g;
  ext_wf c c1 b.g; ext_lval asg c c1 b.g;
  mk_or_ok asg c1 a.g b.g;
  let (c2, g) = mk_or c1 a.g b.g in
  ext_trans c c1 c2;
  ext_senv asg c1 c2 env;
  if lval asg c2 g then begin
    if lval asg c a.g
    then truth_sub x a.blk (senv_val asg c1 env) (senv_val asg c a.env) a.k
    else truth_sub x a.blk (senv_val asg c1 env) (senv_val asg c b.env) a.k
  end
#pop-options

let rec merge_all (c:circuit) (a:entry) (rest:list entry) : Tot (circuit & entry) (decreases rest) =
  match rest with
  | [] -> (c, a)
  | b :: tl ->
    let (c1, ab) = merge2 c a b in
    merge_all c1 ab tl

let rec merge_all_ok (asg:assignment) (x:ctx) (c:circuit) (a:entry) (rest:list entry)
  : Lemma (requires entry_ok asg x c a /\ front_ok asg x c rest /\ all_at a.blk a.k rest)
          (ensures (let (c', r) = merge_all c a rest in
                    ext c c' /\ entry_ok asg x c' r /\ r.blk == a.blk /\ r.k == a.k))
          (decreases rest) =
  match rest with
  | [] -> ()
  | b :: tl ->
    merge2_ok asg x c a b;
    let (c1, ab) = merge2 c a b in
    front_ext asg x c c1 tl;
    merge_all_ok asg x c1 ab tl;
    let (c2, _) = merge_all c1 ab tl in
    ext_trans c c1 c2

(* ---- successors ---- *)

(* An entry at `target` for the edge blk -> target, unless the guard is
   constantly false. *)
let mk_succ (f:func) (blk:nat) (e2:senv) (k2:nat) (target:nat) (guard:lit) : option (list entry) =
  match guard with
  | LConst false -> Some []
  | _ ->
    match nth f.blocks target with
    | None -> None
    | Some bt ->
      match sphis e2 (Some blk) bt.phis e2 with
      | None -> None
      | Some e3 -> Some [{ blk = target; g = guard; env = e3; k = k2 }]

let mk_succ_ok (asg:assignment) (x:ctx) (c:circuit) (blk:nat) (e2:senv) (k2:nat) (target:nat) (guard:lit)
  : Lemma (requires senv_ok c e2 /\ wf c guard /\
                    (lval asg c guard ==> edge_truth x blk target (senv_val asg c e2) k2))
          (ensures (match mk_succ x.f blk e2 k2 target guard with
                    | None -> True
                    | Some es -> front_ok asg x c es)) =
  match guard with
  | LConst false -> ()
  | _ ->
    match nth x.f.blocks target with
    | None -> ()
    | Some bt ->
      sphis_ok asg c e2 (Some blk) bt.phis e2;
      match sphis e2 (Some blk) bt.phis e2 with
      | None -> ()
      | Some e3 ->
        if lval asg c guard then begin
          let ev2 = senv_val asg c e2 in
          let ev3 = senv_val asg c e3 in
          let aux (fuel:nat)
            : Lemma (L.finished (L.brun x.f x.m x.orc fuel target ev3 k2) ==>
                     x.reach (L.brun x.f x.m x.orc fuel target ev3 k2)) =
            L.run_from_unfold x.f x.m x.orc (fuel + 1) (Some blk) target ev2 k2;
            assert (S.run_from x.f x.m x.orc (fuel + 1) (Some blk) target ev2 k2 ==
                    L.brun x.f x.m x.orc fuel target ev3 k2) in
          Classical.forall_intro aux
        end

let ret_sc (r:range) (c:circuit) (x:sscalar) : circuit & sscalar =
  let (c1, viol) = range_viol r c x.bits in
  finish c1 x.poison viol x.bits

let ret_sc_ok (asg:assignment) (r:range) (w:pos) (c:circuit) (x:sscalar)
  : Lemma (requires sc_wf c w x)
          (ensures (let (c', y) = ret_sc r c x in
                    ext c c' /\ sc_ok c' y /\
                    sc_val asg c' y ==
                    (match sc_val asg c x with
                     | Some v -> if S.in_range w r v then Some v else None
                     | None -> None))) =
  let (c1, viol) = range_viol r c x.bits in
  range_viol_ok asg r w c x.bits;
  ext_sc asg c c1 w x;
  finish_ok asg c1 w x.poison viol x.bits;
  let (c2, _) = finish c1 x.poison viol x.bits in
  ext_trans c c1 c2

(* The successors of a switch: case i is taken when it matches and no earlier
   case did; `rem` is the guard under which no case so far has matched. *)
let rec sw_succ (f:func) (blk:nat) (e2:senv) (k2:nat) (c:circuit) (rem:lit) (xs:list lit)
                (default:nat) (cases:list (nat & nat))
  : Tot (option (circuit & list entry)) (decreases cases) =
  match cases with
  | [] ->
    (match mk_succ f blk e2 k2 default rem with
     | None -> None
     | Some es -> Some (c, es))
  | (v, target) :: rest ->
    let (c1, hit) = eq_bits c xs (const_bits (length xs) v) in
    let (c2, here) = mk_and c1 rem hit in
    let (c3, rem') = mk_and c2 rem (lnot hit) in
    match mk_succ f blk e2 k2 target here with
    | None -> None
    | Some es ->
      match sw_succ f blk e2 k2 c3 rem' xs default rest with
      | None -> None
      | Some (c4, es') -> Some (c4, es @ es')

#push-options "--z3rlimit 150 --fuel 2 --ifuel 2"
let rec sw_succ_ok (asg:assignment) (x:ctx) (blk:nat) (e2:senv) (ev2:S.env) (k2:nat) (c:circuit)
                   (rem:lit) (w:pos) (xs:list lit) (default:nat) (cases:list (nat & nat))
  : Lemma (requires senv_ok c e2 /\ senv_val asg c e2 == ev2 /\ wf c rem /\ wfs c xs /\ length xs == w /\
                    cases_ok w cases /\
                    (lval asg c rem ==>
                       edge_truth x blk (switch_target (bval asg c xs) default cases) ev2 k2))
          (ensures (match sw_succ x.f blk e2 k2 c rem xs default cases with
                    | None -> True
                    | Some (c', es) -> ext c c' /\ front_ok asg x c' es))
          (decreases cases) =
  match cases with
  | [] -> mk_succ_ok asg x c blk e2 k2 default rem
  | (v, target) :: rest ->
    const_bits_ok asg c w v;
    FStar.Math.Lemmas.small_mod v (pow2 w);
    let (c1, hit) = eq_bits c xs (const_bits w v) in
    eq_bits_ok asg c xs (const_bits w v);
    ext_wf c c1 rem; ext_lval asg c c1 rem;
    mk_and_ok asg c1 rem hit;
    let (c2, here) = mk_and c1 rem hit in
    ext_wf c1 c2 rem; ext_lval asg c1 c2 rem;
    ext_wf c1 c2 hit; ext_lval asg c1 c2 hit;
    lnot_ok asg c2 hit;
    mk_and_ok asg c2 rem (lnot hit);
    let (c3, rem') = mk_and c2 rem (lnot hit) in
    ext_trans c c1 c2; ext_trans c c2 c3;
    ext_wf c2 c3 here; ext_lval asg c2 c3 here;
    ext_senv asg c c3 e2;
    ext_wfs c c3 xs; ext_bval asg c c3 xs;
    mk_succ_ok asg x c3 blk e2 k2 target here;
    match mk_succ x.f blk e2 k2 target here with
    | None -> ()
    | Some es ->
      sw_succ_ok asg x blk e2 ev2 k2 c3 rem' w xs default rest;
      match sw_succ x.f blk e2 k2 c3 rem' xs default rest with
      | None -> ()
      | Some (c4, es') ->
        ext_trans c c3 c4;
        front_ext asg x c3 c4 es;
        front_append asg x c4 es es'
#pop-options

(* ---- one block ---- *)

let step (fvk:nat -> nat -> nat) (v:view) (f:func) (c:circuit) (e:entry)
  : option (circuit & list entry & list leaf) =
  match nth f.blocks e.blk with
  | None -> None
  | Some b ->
    match sbody fvk v c e.env e.k e.g b.body with
    | None -> None
    | Some SDrop -> Some (c, [], [])
    | Some (SOk c2 e2 k2 gb) ->
      match b.term with
      | TRet t o ->
        (match t, seval_operand e2 t o with
         | TInt _, Some (SInt x) ->
           let (c3, y) = ret_sc f.ret_range c2 x in
           Some (c3, [], [(gb, y)])
         | _ -> None)
      | TBr target ->
        (match mk_succ f e.blk e2 k2 target gb with
         | None -> None
         | Some es -> Some (c2, es, []))
      | TCondBr cnd l1 l2 ->
        (match seval_operand e2 (TInt 1) cnd with
         | Some (SInt x) ->
           (match x.bits with
            | [s] ->
              let (c3, live) = mk_and c2 gb (lnot x.poison) in
              let (c4, g1) = mk_and c3 live s in
              let (c5, g2) = mk_and c4 live (lnot s) in
              (match mk_succ f e.blk e2 k2 l1 g1, mk_succ f e.blk e2 k2 l2 g2 with
               | Some es1, Some es2 -> Some (c5, es1 @ es2, [])
               | _ -> None)
            | _ -> None)
         | _ -> None)
      | TSwitch w cnd default cases ->
        (match seval_operand e2 (TInt w) cnd with
         | Some (SInt x) ->
           if not (cases_ok w cases) then None
           else
             let (c3, live) = mk_and c2 gb (lnot x.poison) in
             (match sw_succ f e.blk e2 k2 c3 live x.bits default cases with
              | None -> None
              | Some (c4, es) -> Some (c4, es, []))
         | _ -> None)

let mworld (asg:assignment) (x:ctx) (fvk:nat -> nat -> nat) (v:view) (c:circuit) : prop =
  view_ok c v /\ view_rel asg c v x.m /\ orc_agrees asg fvk x.orc

let mworld_ext (asg:assignment) (x:ctx) (fvk:nat -> nat -> nat) (v:view) (c c':circuit)
  : Lemma (requires ext c c' /\ mworld asg x fvk v c) (ensures mworld asg x fvk v c') =
  ext_view asg c c' v x.m

#push-options "--z3rlimit 300 --fuel 2 --ifuel 2"
let step_ok (asg:assignment) (x:ctx) (fvk:nat -> nat -> nat) (v:view) (c:circuit) (e:entry)
  : Lemma (requires entry_ok asg x c e /\ mworld asg x fvk v c)
          (ensures (match step fvk v x.f c e with
                    | None -> True
                    | Some (c', es, ls) -> ext c c' /\ front_ok asg x c' es /\ leaves_ok asg x c' ls)) =
  let ev = senv_val asg c e.env in
  match nth x.f.blocks e.blk with
  | None -> ()
  | Some b ->
    sbody_ok asg x.m x.orc fvk v c e.env e.k e.g b.body;
    match sbody fvk v c e.env e.k e.g b.body with
    | None -> ()
    | Some SDrop -> ()
    | Some (SOk c2 e2 k2 gb) ->
      let ev2 = senv_val asg c2 e2 in
      match b.term with
      | TRet t o ->
        seval_operand_ok asg c2 e2 t o;
        (match t, seval_operand e2 t o with
         | TInt w, Some (SInt xr) ->
           ret_sc_ok asg x.f.ret_range w c2 xr;
           let (c3, y) = ret_sc x.f.ret_range c2 xr in
           ext_trans c c2 c3;
           ext_wf c2 c3 gb; ext_lval asg c2 c3 gb;
           if lval asg c2 gb then begin
             assert (L.brun x.f x.m x.orc 0 e.blk ev e.k == S.Ret (S.VInt (sc_val asg c3 y)));
             assert (L.finished (L.brun x.f x.m x.orc 0 e.blk ev e.k))
           end
         | _ -> ())
      | TBr target ->
        (if lval asg c2 gb then begin
           let aux (fuel:nat)
             : Lemma (L.finished (S.run_from x.f x.m x.orc fuel (Some e.blk) target ev2 k2) ==>
                      x.reach (S.run_from x.f x.m x.orc fuel (Some e.blk) target ev2 k2)) =
             assert (L.brun x.f x.m x.orc fuel e.blk ev e.k ==
                     S.run_from x.f x.m x.orc fuel (Some e.blk) target ev2 k2) in
           Classical.forall_intro aux
         end);
        mk_succ_ok asg x c2 e.blk e2 k2 target gb
      | TCondBr cnd l1 l2 ->
        seval_operand_ok asg c2 e2 (TInt 1) cnd;
        (match seval_operand e2 (TInt 1) cnd with
         | Some (SInt xc) ->
           (match xc.bits with
            | [s] ->
              lnot_ok asg c2 xc.poison;
              mk_and_ok asg c2 gb (lnot xc.poison);
              let (c3, live) = mk_and c2 gb (lnot xc.poison) in
              ext_wf c2 c3 s; ext_lval asg c2 c3 s;
              mk_and_ok asg c3 live s;
              let (c4, g1) = mk_and c3 live s in
              ext_wf c3 c4 live; ext_lval asg c3 c4 live;
              ext_wf c3 c4 s; ext_lval asg c3 c4 s;
              lnot_ok asg c4 s;
              mk_and_ok asg c4 live (lnot s);
              let (c5, g2) = mk_and c4 live (lnot s) in
              ext_trans c2 c3 c4; ext_trans c2 c4 c5; ext_trans c c2 c5;
              ext_wf c4 c5 g1; ext_lval asg c4 c5 g1;
              ext_senv asg c2 c5 e2;
              let taken (target:nat) (fuel:nat)
                : Lemma (requires lval asg c2 gb /\ not (lval asg c2 xc.poison) /\
                                  target == (if lval asg c2 s then l1 else l2))
                        (ensures L.finished (S.run_from x.f x.m x.orc fuel (Some e.blk) target ev2 k2) ==>
                                 x.reach (S.run_from x.f x.m x.orc fuel (Some e.blk) target ev2 k2)) =
                assert (bval asg c2 xc.bits == b2n (lval asg c2 s));
                assert (L.brun x.f x.m x.orc fuel e.blk ev e.k ==
                        S.run_from x.f x.m x.orc fuel (Some e.blk) target ev2 k2) in
              (if lval asg c5 g1 then Classical.forall_intro (Classical.move_requires (taken l1)));
              (if lval asg c5 g2 then Classical.forall_intro (Classical.move_requires (taken l2)));
              mk_succ_ok asg x c5 e.blk e2 k2 l1 g1;
              mk_succ_ok asg x c5 e.blk e2 k2 l2 g2;
              (match mk_succ x.f e.blk e2 k2 l1 g1, mk_succ x.f e.blk e2 k2 l2 g2 with
               | Some es1, Some es2 -> front_append asg x c5 es1 es2
               | _ -> ())
            | _ -> ())
         | _ -> ())
      | TSwitch w cnd default cases ->
        seval_operand_ok asg c2 e2 (TInt w) cnd;
        (match seval_operand e2 (TInt w) cnd with
         | Some (SInt xc) ->
           if not (cases_ok w cases) then ()
           else begin
             lnot_ok asg c2 xc.poison;
             mk_and_ok asg c2 gb (lnot xc.poison);
             let (c3, live) = mk_and c2 gb (lnot xc.poison) in
             ext_trans c c2 c3;
             ext_senv asg c2 c3 e2;
             ext_wfs c2 c3 xc.bits; ext_bval asg c2 c3 xc.bits;
             let target = switch_target (bval asg c2 xc.bits) default cases in
             (if lval asg c3 live then begin
                let aux (fuel:nat)
                  : Lemma (L.finished (S.run_from x.f x.m x.orc fuel (Some e.blk) target ev2 k2) ==>
                           x.reach (S.run_from x.f x.m x.orc fuel (Some e.blk) target ev2 k2)) =
                  assert (L.brun x.f x.m x.orc fuel e.blk ev e.k ==
                          S.run_from x.f x.m x.orc fuel (Some e.blk) target ev2 k2) in
                Classical.forall_intro aux
              end);
             sw_succ_ok asg x e.blk e2 ev2 k2 c3 live w xc.bits default cases;
             match sw_succ x.f e.blk e2 k2 c3 live xc.bits default cases with
             | None -> ()
             | Some (c4, _) -> ext_trans c c3 c4
           end
         | _ -> ())
#pop-options

(* ---- the loop ---- *)

(* Successors at a cut point are set aside instead of being explored. *)
let rec part (stop:nat -> bool) (es:list entry) : list entry & list entry =
  match es with
  | [] -> ([], [])
  | e :: tl ->
    let (a, b) = part stop tl in
    if stop e.blk then (e :: a, b) else (a, e :: b)

let rec part_ok (asg:assignment) (x:ctx) (c:circuit) (stop:nat -> bool) (es:list entry)
  : Lemma (requires front_ok asg x c es)
          (ensures (let (a, b) = part stop es in front_ok asg x c a /\ front_ok asg x c b)) =
  match es with
  | [] -> ()
  | _ :: tl -> part_ok asg x c stop tl

(* Outcome of symbolic execution with merging, distinguishing fuel exhaustion
   from constructs outside the checked fragment. *)
noeq type srun_result =
  | SROk : circuit -> list leaf -> list entry -> srun_result
  | SROutOfFuel : srun_result
  | SRUnsupported : srun_result

(* Explores the frontier until it is empty. Returns the leaves (returns) and
   the entries that reached a cut point. The entries first given are run even
   when they stand at a cut point. *)
let rec srunm_loop (rank:nat -> nat) (fvk:nat -> nat -> nat) (v:view) (f:func) (stop:nat -> bool) (budget:nat)
                   (c:circuit) (fr:list entry) (leaves:list leaf) (cuts:list entry)
  : Tot srun_result (decreases budget) =
  match fr with
  | [] -> SROk c leaves cuts
  | e0 :: _ ->
    if budget = 0 then SROutOfFuel
    else
      let b = min_blk rank fr e0.blk (rank e0.blk) in
      match first_k b fr with
      | None -> SRUnsupported
      | Some k0 ->
        match split b k0 fr with
        | ([], _) -> SRUnsupported
        | (s0 :: stl, rest) ->
          let (c1, em) = merge_all c s0 stl in
          match step fvk v f c1 em with
          | None -> SRUnsupported
          | Some (c2, succs, newleaves) ->
            let (here, go) = part stop succs in
            srunm_loop rank fvk v f stop (budget - 1) c2 (go @ rest) (newleaves @ leaves) (here @ cuts)

let srunm_r (fvk:nat -> nat -> nat) (v:view) (f:func) (stop:nat -> bool) (budget:nat)
            (c:circuit) (fr:list entry) (leaves:list leaf) (cuts:list entry)
  : srun_result =
  match topo_rank_opt f with
  | None -> srunm_loop (fun b -> b) fvk v f stop budget c fr leaves cuts
  | Some rank ->
    match srunm_loop rank fvk v f stop budget c fr leaves cuts with
    | SROk c' ls cs -> SROk c' ls cs
    | _ -> srunm_loop (fun b -> b) fvk v f stop budget c fr leaves cuts

let srunm (fvk:nat -> nat -> nat) (v:view) (f:func) (stop:nat -> bool) (budget:nat)
          (c:circuit) (fr:list entry) (leaves:list leaf) (cuts:list entry)
  : option (circuit & list leaf & list entry) =
  match srunm_r fvk v f stop budget c fr leaves cuts with
  | SROk c' ls cs -> Some (c', ls, cs)
  | _ -> None

#push-options "--z3rlimit 150"
let rec srunm_loop_ok (rank:nat -> nat) (asg:assignment) (x:ctx) (fvk:nat -> nat -> nat) (v:view) (stop:nat -> bool) (budget:nat)
                      (c:circuit) (fr:list entry) (leaves:list leaf) (cuts:list entry)
  : Lemma (requires front_ok asg x c fr /\ leaves_ok asg x c leaves /\ front_ok asg x c cuts /\
                    mworld asg x fvk v c)
          (ensures (match srunm_loop rank fvk v x.f stop budget c fr leaves cuts with
                    | SROk c' ls cs -> ext c c' /\ leaves_ok asg x c' ls /\ front_ok asg x c' cs
                    | _ -> True))
          (decreases budget) =
  match fr with
  | [] -> ()
  | e0 :: _ ->
    if budget = 0 then ()
    else begin
      let b = min_blk rank fr e0.blk (rank e0.blk) in
      match first_k b fr with
      | None -> ()
      | Some k0 ->
        split_ok asg x c b k0 fr;
        match split b k0 fr with
        | ([], _) -> ()
        | (s0 :: stl, rest) ->
          merge_all_ok asg x c s0 stl;
          let (c1, em) = merge_all c s0 stl in
          mworld_ext asg x fvk v c c1;
          step_ok asg x fvk v c1 em;
          match step fvk v x.f c1 em with
          | None -> ()
          | Some (c2, succs, newleaves) ->
            ext_trans c c1 c2;
            front_ext asg x c c2 rest;
            front_ext asg x c c2 cuts;
            leaves_ext asg x c c2 leaves;
            part_ok asg x c2 stop succs;
            let (here, go) = part stop succs in
            front_append asg x c2 go rest;
            front_append asg x c2 here cuts;
            leaves_append asg x c2 newleaves leaves;
            mworld_ext asg x fvk v c1 c2;
            srunm_loop_ok rank asg x fvk v stop (budget - 1) c2 (go @ rest) (newleaves @ leaves) (here @ cuts);
            match srunm_loop rank fvk v x.f stop (budget - 1) c2 (go @ rest) (newleaves @ leaves) (here @ cuts) with
            | SROk c3 _ _ -> ext_trans c c2 c3
            | _ -> ()
    end
#pop-options

let srunm_r_ok (asg:assignment) (x:ctx) (fvk:nat -> nat -> nat) (v:view) (stop:nat -> bool) (budget:nat)
               (c:circuit) (fr:list entry) (leaves:list leaf) (cuts:list entry)
  : Lemma (requires front_ok asg x c fr /\ leaves_ok asg x c leaves /\ front_ok asg x c cuts /\
                    mworld asg x fvk v c)
          (ensures (match srunm_r fvk v x.f stop budget c fr leaves cuts with
                    | SROk c' ls cs -> ext c c' /\ leaves_ok asg x c' ls /\ front_ok asg x c' cs
                    | _ -> True)) =
  match topo_rank_opt x.f with
  | None -> srunm_loop_ok (fun b -> b) asg x fvk v stop budget c fr leaves cuts
  | Some rank ->
    srunm_loop_ok rank asg x fvk v stop budget c fr leaves cuts;
    match srunm_loop rank fvk v x.f stop budget c fr leaves cuts with
    | SROk _ _ _ -> ()
    | _ -> srunm_loop_ok (fun b -> b) asg x fvk v stop budget c fr leaves cuts

let srunm_ok (asg:assignment) (x:ctx) (fvk:nat -> nat -> nat) (v:view) (stop:nat -> bool) (budget:nat)
             (c:circuit) (fr:list entry) (leaves:list leaf) (cuts:list entry)
  : Lemma (requires front_ok asg x c fr /\ leaves_ok asg x c leaves /\ front_ok asg x c cuts /\
                    mworld asg x fvk v c)
          (ensures (match srunm fvk v x.f stop budget c fr leaves cuts with
                    | None -> True
                    | Some (c', ls, cs) -> ext c c' /\ leaves_ok asg x c' ls /\ front_ok asg x c' cs)) =
  srunm_r_ok asg x fvk v stop budget c fr leaves cuts
