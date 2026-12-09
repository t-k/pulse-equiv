(* The miter of two symbolic runs and the theorem that gives a verdict its
   meaning: if no assignment makes the miter literal true, the two functions
   are equivalent in the sense of PEquiv.Equiv. *)
module PEquiv.Miter

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Circuit.Word
open PEquiv.Sym.Scalar
open PEquiv.Sym.Value
open PEquiv.Sym.Mem
open PEquiv.Sym.Run
open PEquiv.Check
module S = PEquiv.Sem
module E = PEquiv.Equiv
module M = FStar.Math.Lemmas

(* ---- from a tree to "did not return a defined value" and the value ---- *)

let good (o:S.outcome) : bool =
  match o with
  | S.Ret (S.VInt (Some _)) -> true
  | _ -> false

let ret_num (o:S.outcome) : nat =
  match o with
  | S.Ret (S.VInt (Some x)) -> x
  | _ -> 0

let good_eq (a b:S.outcome)
  : Lemma (requires good a /\ good b /\ ret_num a == ret_num b) (ensures a == b) =
  match a, b with
  | S.Ret (S.VInt (Some _)), S.Ret (S.VInt (Some _)) -> ()

let rec tree_fail (c:circuit) (t:stree) : Tot (circuit & lit) (decreases t) =
  match t with
  | TRetS x -> (c, x.poison)
  | TUB | TTimeout -> (c, LConst true)
  | TIte l a b ->
    let (c1, fa) = tree_fail c a in
    let (c2, fb) = tree_fail c1 b in
    mk_mux c2 l fa fb

let rec tree_fail_ok (asg:assignment) (c:circuit) (t:stree)
  : Lemma (requires tree_ok c t)
          (ensures (let (c', r) = tree_fail c t in
                    ext c c' /\ wf c' r /\ lval asg c' r == not (good (tree_val asg c t))))
          (decreases t) =
  match t with
  | TRetS _ | TUB | TTimeout -> ()
  | TIte l a b ->
    tree_fail_ok asg c a;
    let (c1, fa) = tree_fail c a in
    ext_tree asg c c1 b;
    tree_fail_ok asg c1 b;
    let (c2, fb) = tree_fail c1 b in
    ext_wf c1 c2 fa; ext_lval asg c1 c2 fa;
    ext_trans c c1 c2;
    ext_wf c c2 l; ext_lval asg c c2 l;
    mk_mux_ok asg c2 l fa fb;
    let (c3, _) = mk_mux c2 l fa fb in
    ext_trans c c2 c3

let rec tree_bits (w:nat) (c:circuit) (t:stree) : Tot (option (circuit & list lit)) (decreases t) =
  match t with
  | TRetS x -> if length x.bits = w then Some (c, x.bits) else None
  | TUB | TTimeout -> Some (c, zeros w)
  | TIte l a b ->
    match tree_bits w c a with
    | None -> None
    | Some (c1, xa) ->
      match tree_bits w c1 b with
      | None -> None
      | Some (c2, xb) -> Some (mux_bits c2 l xa xb)

let rec tree_bits_ok (asg:assignment) (w:nat) (c:circuit) (t:stree)
  : Lemma (requires tree_ok c t)
          (ensures (match tree_bits w c t with
                    | None -> True
                    | Some (c', bs) ->
                      ext c c' /\ wfs c' bs /\ length bs == w /\
                      (good (tree_val asg c t) ==> bval asg c' bs == ret_num (tree_val asg c t))))
          (decreases t) =
  match t with
  | TRetS _ -> ()
  | TUB | TTimeout -> zeros_ok asg c w
  | TIte l a b ->
    tree_bits_ok asg w c a;
    match tree_bits w c a with
    | None -> ()
    | Some (c1, xa) ->
      ext_tree asg c c1 b;
      tree_bits_ok asg w c1 b;
      match tree_bits w c1 b with
      | None -> ()
      | Some (c2, xb) ->
        ext_wfs c1 c2 xa; ext_bval asg c1 c2 xa;
        ext_trans c c1 c2;
        ext_wf c c2 l; ext_lval asg c c2 l;
        mux_bits_ok asg c2 l xa xb;
        let (c3, _) = mux_bits c2 l xa xb in
        ext_trans c c2 c3

let rec leaf_width (t:stree) : option nat =
  match t with
  | TRetS x -> Some (length x.bits)
  | TUB | TTimeout -> None
  | TIte _ a b -> (match leaf_width a with | Some w -> Some w | None -> leaf_width b)

(* True when either side fails to return a defined value or the values differ. *)
let differ (c:circuit) (ta tb:stree) : option (circuit & lit) =
  let w = (match leaf_width ta with | Some w -> w | None -> 0) in
  let (c1, bada) = tree_fail c ta in
  let (c2, badb) = tree_fail c1 tb in
  match tree_bits w c2 ta with
  | None -> None
  | Some (c3, xa) ->
    match tree_bits w c3 tb with
    | None -> None
    | Some (c4, xb) ->
      let (c5, same) = eq_bits c4 xa xb in
      let (c6, bad) = mk_or c5 bada badb in
      Some (mk_or c6 bad (lnot same))

#push-options "--z3rlimit 80"
let differ_ok (asg:assignment) (c:circuit) (ta tb:stree)
  : Lemma (requires tree_ok c ta /\ tree_ok c tb)
          (ensures (match differ c ta tb with
                    | None -> True
                    | Some (c', bad) ->
                      wf c' bad /\
                      (lval asg c' bad == false ==>
                         good (tree_val asg c ta) /\ tree_val asg c ta == tree_val asg c tb))) =
  let w = (match leaf_width ta with | Some w -> w | None -> 0) in
  tree_fail_ok asg c ta;
  let (c1, bada) = tree_fail c ta in
  ext_tree asg c c1 tb; ext_tree asg c c1 ta;
  tree_fail_ok asg c1 tb;
  let (c2, badb) = tree_fail c1 tb in
  ext_tree asg c1 c2 ta; ext_tree asg c1 c2 tb;
  ext_wf c1 c2 bada; ext_lval asg c1 c2 bada;
  tree_bits_ok asg w c2 ta;
  match tree_bits w c2 ta with
  | None -> ()
  | Some (c3, xa) ->
    ext_tree asg c2 c3 tb;
    tree_bits_ok asg w c3 tb;
    match tree_bits w c3 tb with
    | None -> ()
    | Some (c4, xb) ->
      ext_wfs c3 c4 xa; ext_bval asg c3 c4 xa;
      eq_bits_ok asg c4 xa xb;
      let (c5, same) = eq_bits c4 xa xb in
      ext_trans c2 c3 c4; ext_trans c2 c4 c5;
      ext_wf c2 c5 bada; ext_lval asg c2 c5 bada;
      ext_wf c2 c5 badb; ext_lval asg c2 c5 badb;
      mk_or_ok asg c5 bada badb;
      let (c6, bad) = mk_or c5 bada badb in
      ext_wf c5 c6 same; ext_lval asg c5 c6 same;
      lnot_ok asg c6 same;
      mk_or_ok asg c6 bad (lnot same);
      let (c7, r) = mk_or c6 bad (lnot same) in
      let va = tree_val asg c ta in
      let vb = tree_val asg c tb in
      assert (lval asg c6 bad == (not (good va) || not (good vb)));
      assert (lval asg c6 same == (bval asg c4 xa = bval asg c4 xb));
      assert (good va ==> bval asg c4 xa == ret_num va);
      assert (good vb ==> bval asg c4 xb == ret_num vb);
      if not (lval asg c7 r) then good_eq va vb
#pop-options

let miter (n:nat) (fa fb:func) (fuel:nat) : option (circuit & lit) =
  if fa.params <> fb.params then None
  else
    let (c0, sm) = init_mem n [] 0 in
    match init_args (8 * n) c0 fa.params 0 with
    | None -> None
    | Some (c1, e) ->
      match sym_side 0 n sm e fa fuel c1 with
      | None -> None
      | Some (c2, ta) ->
        match sym_side 1 n sm e fb fuel c2 with
        | None -> None
        | Some (c3, tb) -> differ c3 ta tb

(* ---- the assignment that stands for a concrete world ---- *)

let bit_of (x:nat) (j:nat) : bool = (x / pow2 j) % 2 = 1

let rec asg_word_bits (asg:assignment) (fv:nat -> nat) (x:nat) (w:nat) (j:nat)
  : Lemma (requires forall (i:nat). j <= i /\ i < j + w ==> asg (fv i) == bit_of x i)
          (ensures asg_word asg fv w j == (x / pow2 j) % pow2 w)
          (decreases w) =
  if w = 0 then ()
  else begin
    asg_word_bits asg fv x (w - 1) (j + 1);
    let y = x / pow2 j in
    M.pow2_double_mult j;
    M.pow2_double_mult (w - 1);
    M.division_multiplication_lemma x (pow2 j) 2;
    assert (x / pow2 (j + 1) == y / 2);
    mod_double (pow2 (w - 1)) y;
    assert (y % pow2 w == y % 2 + 2 * ((y / 2) % pow2 (w - 1)));
    assert (asg (fv j) == bit_of x j);
    assert (b2n (asg (fv j)) == y % 2);
    assert (asg_word asg fv w j == b2n (asg (fv j)) + 2 * asg_word asg fv (w - 1) (j + 1))
  end

let nth0 (m:list nat) (i:nat) : nat =
  match nth m i with
  | Some x -> x
  | None -> 0

let arg_num (args:list S.value) (i:nat) : nat =
  match nth args i with
  | Some (S.VInt (Some x)) -> x
  | _ -> 0

let input_asg (n nargs:nat) (m:S.memory) (args:list S.value) (oa ob:S.oracle) : assignment =
  fun v ->
    if v < 8 * n then bit_of (nth0 m (v / 8)) (v % 8)
    else if v < 8 * n + 64 * nargs then bit_of (arg_num args ((v - 8 * n) / 64)) ((v - 8 * n) % 64)
    else
      let t = v - 8 * n - 64 * nargs in
      bit_of ((if t % 2 = 0 then oa else ob) ((t / 2) / 64)) ((t / 2) % 64)

let rec mem_of (f:nat -> nat) (i n:nat) : Tot (list nat) (decreases n) =
  if n = 0 then [] else f i :: mem_of f (i + 1) (n - 1)

let rec mem_of_nth (m:list nat) (f:nat -> nat) (i:nat)
  : Lemma (requires forall (k:nat). k < length m ==> f (i + k) == nth0 m k)
          (ensures mem_of f i (length m) == m)
          (decreases m) =
  match m with
  | [] -> ()
  | _ :: tl ->
    assert (f (i + 0) == nth0 m 0);
    let aux (k:nat) : Lemma (k < length tl ==> f (i + 1 + k) == nth0 tl k) =
      if k < length tl then begin
        assert (nth0 m (k + 1) == nth0 tl k);
        assert (f (i + (k + 1)) == nth0 m (k + 1))
      end in
    Classical.forall_intro aux;
    mem_of_nth tl f (i + 1)

let rec nth0_byte (m:list nat) (k:nat)
  : Lemma (requires E.bytes_ok m) (ensures nth0 m k < 256) (decreases m) =
  match m with
  | [] -> ()
  | _ :: tl -> if k = 0 then () else nth0_byte tl (k - 1)

let rec init_mem_ok (asg:assignment) (f:nat -> nat) (c:circuit) (n i:nat)
  : Lemma (requires (forall (k j:nat). i <= k /\ k < i + n /\ j < 8 ==> asg (byte_var k j) == bit_of (f k) j) /\
                    (forall (k:nat). f k < 256))
          (ensures (let (c', sm) = init_mem n c i in
                    ext c c' /\ smem_ok c' sm /\ length sm == n /\
                    smem_val asg c' sm == mem_of f i n))
          (decreases n) =
  if n = 0 then ()
  else begin
    let (c1, b) = fresh_bits (byte_var i) c 8 0 in
    fresh_bits_ok asg (byte_var i) c 8 0;
    asg_word_bits asg (byte_var i) (f i) 8 0;
    assert_norm (pow2 8 == 256);
    assert_norm (pow2 0 == 1);
    M.small_mod (f i) 256;
    init_mem_ok asg f c1 (n - 1) (i + 1);
    let (c2, _) = init_mem (n - 1) c1 (i + 1) in
    ext_trans c c1 c2;
    ext_wfs c1 c2 b; ext_bval asg c1 c2 b
  end

#push-options "--z3rlimit 80"
let rec init_args_ok (asg:assignment) (base nargs:nat) (num:nat -> nat) (c:circuit)
                     (ps:list ty) (i:nat) (args:list S.value)
  : Lemma (requires E.args_ok ps args /\ i + length ps <= nargs /\
                    (forall (k j:nat). k < nargs /\ j < 64 ==> asg (arg_var base k j) == bit_of (num k) j) /\
                    (forall (k:nat). k < length args ==>
                       (match nth args k with
                        | Some (S.VInt (Some x)) -> num (i + k) == x
                        | _ -> True)))
          (ensures (match init_args base c ps i with
                    | None -> True
                    | Some (c', e) ->
                      ext c c' /\ senv_ok c' e /\ senv_val asg c' e == S.bind_args i args))
          (decreases ps) =
  match ps, args with
  | [], [] -> ()
  | p :: tl, a :: atl ->
    let shift (k:nat)
      : Lemma (k < length atl ==>
                 (match nth atl k with
                  | Some (S.VInt (Some x)) -> num (i + 1 + k) == x
                  | _ -> True)) =
      if k < length atl then begin
        assert (nth args (k + 1) == nth atl k);
        assert (i + (k + 1) == i + 1 + k)
      end in
    Classical.forall_intro shift;
    (match p with
     | TPtr -> init_args_ok asg base nargs num c tl (i + 1) atl
     | TInt w ->
       if w > 64 then ()
       else begin
         let (c1, bits) = fresh_bits (arg_var base i) c w 0 in
         fresh_bits_ok asg (arg_var base i) c w 0;
         asg_word_bits asg (arg_var base i) (num i) w 0;
         assert_norm (pow2 0 == 1);
         assert (nth args 0 == Some a);
         assert (i + 0 == i);
         M.small_mod (num i) (pow2 w);
         init_args_ok asg base nargs num c1 tl (i + 1) atl;
         match init_args base c1 tl (i + 1) with
         | None -> ()
         | Some (c', _) ->
           ext_trans c c1 c';
           ext_wfs c1 c' bits; ext_bval asg c1 c' bits
       end
     | _ -> ())
  | _ -> ()
#pop-options

let side_orc (side:nat) (oa ob:S.oracle) : S.oracle = if side = 0 then oa else ob

let orc_word (n nargs:nat) (m:S.memory) (args:list S.value) (oa ob:S.oracle) (side:nat{side < 2}) (k w:nat)
  : Lemma (requires w <= max_freeze_width)
          (ensures asg_word (input_asg n nargs m args oa ob) (freeze_var (8 * n + 64 * nargs) side k) w 0 ==
                   S.wrap w (side_orc side oa ob k)) =
  let asg = input_asg n nargs m args oa ob in
  let base = 8 * n + 64 * nargs in
  let fv = freeze_var base side k in
  let x = side_orc side oa ob k in
  let aux (j:nat) : Lemma (j < w ==> asg (fv j) == bit_of x j) =
    if j < w then begin
      let t = 2 * (64 * k + j) + side in
      assert (fv j == base + t);
      assert (t % 2 == side);
      assert (t / 2 == 64 * k + j);
      assert ((64 * k + j) / 64 == k);
      assert ((64 * k + j) % 64 == j)
    end in
  Classical.forall_intro aux;
  asg_word_bits asg fv x w 0;
  assert_norm (pow2 0 == 1)

let orc_agrees_input (n nargs:nat) (m:S.memory) (args:list S.value) (oa ob:S.oracle) (side:nat{side < 2})
  : Lemma (orc_agrees (input_asg n nargs m args oa ob) (freeze_var (8 * n + 64 * nargs) side) (side_orc side oa ob)) =
  Classical.forall_intro_2 (Classical.move_requires_2 (orc_word n nargs m args oa ob side))

(* ---- the theorem ---- *)

let unsat (r:option (circuit & lit)) : prop =
  match r with
  | None -> False
  | Some (c, bad) -> forall (asg:assignment). lval asg c bad == false

let rec args_len (ps:list ty) (args:list S.value)
  : Lemma (requires E.args_ok ps args) (ensures length ps == length args) =
  match ps, args with
  | _ :: pt, _ :: at -> args_len pt at
  | _ -> ()

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
let miter_point (n:nat) (fa fb:func) (fuel:nat) (m:S.memory) (args:list S.value) (oa ob:S.oracle)
  : Lemma (requires unsat (miter n fa fb fuel) /\ length m = n /\ E.bytes_ok m /\ E.args_ok fa.params args)
          (ensures E.defined (S.run fa m oa fuel args) /\
                   S.run fa m oa fuel args == S.run fb m ob fuel args) =
  let nargs = length fa.params in
  let base = 8 * n + 64 * nargs in
  let asg = input_asg n nargs m args oa ob in
  args_len fa.params args;
  Classical.forall_intro (Classical.move_requires (nth0_byte m));
  let bytes (k j:nat) : Lemma (k < n /\ j < 8 ==> asg (byte_var k j) == bit_of (nth0 m k) j) =
    if k < n && j < 8 then begin
      assert ((8 * k + j) / 8 == k);
      assert ((8 * k + j) % 8 == j)
    end in
  Classical.forall_intro_2 bytes;
  init_mem_ok asg (nth0 m) [] n 0;
  mem_of_nth m (nth0 m) 0;
  let (c0, sm) = init_mem n [] 0 in
  let argbits (k j:nat) : Lemma (k < nargs /\ j < 64 ==> asg (arg_var (8 * n) k j) == bit_of (arg_num args k) j) =
    if k < nargs && j < 64 then begin
      assert ((64 * k + j) / 64 == k);
      assert ((64 * k + j) % 64 == j)
    end in
  Classical.forall_intro_2 argbits;
  init_args_ok asg (8 * n) nargs (arg_num args) c0 fa.params 0 args;
  match init_args (8 * n) c0 fa.params 0 with
  | Some (c1, e) ->
    ext_smem asg c0 c1 sm;
    orc_agrees_input n nargs m args oa ob 0;
    srun_ok asg m oa (freeze_var base 0) n sm fa fuel None 0 c1 e 0;
    (match sym_side 0 n sm e fa fuel c1 with
     | Some (c2, ta) ->
       ext_senv asg c1 c2 e; ext_smem asg c1 c2 sm;
       orc_agrees_input n nargs m args oa ob 1;
       srun_ok asg m ob (freeze_var base 1) n sm fb fuel None 0 c2 e 0;
       (match sym_side 1 n sm e fb fuel c2 with
        | Some (c3, tb) ->
          ext_tree asg c2 c3 ta;
          differ_ok asg c3 ta tb))
#pop-options

let miter_sound (n:nat) (fa fb:func) (fuel:nat)
  : Lemma (requires unsat (miter n fa fb fuel))
          (ensures E.equivalent fa fb n) =
  let aux (m:S.memory) (args:list S.value) (oa ob:S.oracle)
    : Lemma ((length m = n /\ E.bytes_ok m /\ E.args_ok fa.params args) ==>
             (exists (fuel:nat).
                E.defined (S.run fa m oa fuel args) /\
                S.run fa m oa fuel args == S.run fb m ob fuel args)) =
    if length m = n && E.bytes_ok m && E.args_ok fa.params args
    then miter_point n fa fb fuel m args oa ob in
  Classical.forall_intro_4 aux
