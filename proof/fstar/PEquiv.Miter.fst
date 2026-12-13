(* The miter built from the merging executor, and its soundness theorem. *)
module PEquiv.Miter

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Circuit.Word
open PEquiv.Sym.Scalar
open PEquiv.Sym.Value
open PEquiv.Sym.Mem
open PEquiv.Sym.Front
open PEquiv.Inputs
module S = PEquiv.Sem
module E = PEquiv.Equiv
module L = PEquiv.Sem.Lemmas

(* Whether some leaf returns a defined value, and that value. *)
let rec leaves_fold (w:nat) (c:circuit) (ls:list leaf)
  : Tot (option (circuit & lit & list lit)) (decreases ls) =
  match ls with
  | [] -> Some (c, LConst false, zeros w)
  | (g, x) :: tl ->
    if length x.bits <> w then None
    else
      match leaves_fold w c tl with
      | None -> None
      | Some (c1, any, bits) ->
        let (c2, here) = mk_and c1 g (lnot x.poison) in
        let (c3, bits') = mux_bits c2 here x.bits bits in
        let (c4, any') = mk_or c3 here any in
        Some (c4, any', bits')

#push-options "--z3rlimit 150"
let rec leaves_fold_ok (asg:assignment) (x:ctx) (w:nat) (c:circuit) (ls:list leaf)
  : Lemma (requires leaves_ok asg x c ls)
          (ensures (match leaves_fold w c ls with
                    | None -> True
                    | Some (c', any, bits) ->
                      ext c c' /\ wf c' any /\ wfs c' bits /\ length bits == w /\
                      (lval asg c' any ==> x.reach (S.Ret (S.VInt (Some (bval asg c' bits)))))))
          (decreases ls) =
  match ls with
  | [] -> zeros_ok asg c w
  | (g, sx) :: tl ->
    if length sx.bits <> w then ()
    else begin
      leaves_fold_ok asg x w c tl;
      match leaves_fold w c tl with
      | None -> ()
      | Some (c1, any, bits) ->
        ext_wf c c1 g; ext_lval asg c c1 g;
        ext_sc_ok asg c c1 sx;
        lnot_ok asg c1 sx.poison;
        mk_and_ok asg c1 g (lnot sx.poison);
        let (c2, here) = mk_and c1 g (lnot sx.poison) in
        ext_wfs c1 c2 sx.bits; ext_bval asg c1 c2 sx.bits;
        ext_wfs c1 c2 bits; ext_bval asg c1 c2 bits;
        mux_bits_ok asg c2 here sx.bits bits;
        let (c3, bits') = mux_bits c2 here sx.bits bits in
        ext_trans c1 c2 c3;
        ext_wf c2 c3 here; ext_lval asg c2 c3 here;
        ext_wf c1 c3 any; ext_lval asg c1 c3 any;
        mk_or_ok asg c3 here any;
        let (c4, _) = mk_or c3 here any in
        ext_trans c c1 c3; ext_trans c c3 c4;
        ext_wfs c3 c4 bits'; ext_bval asg c3 c4 bits';
        assert (lval asg c2 here ==> sc_val asg c sx == Some (bval asg c2 sx.bits))
    end
#pop-options

(* The context of a whole run of f on args. *)
let whole (f:func) (m:S.memory) (orc:S.oracle) (args:list S.value) : ctx =
  { f = f; m = m; orc = orc; reach = L.reaches f m orc args }

let never (_:nat) : bool = false

noeq type side_result =
  | SideOk : circuit -> list leaf -> side_result
  | SideOutOfFuel : side_result
  | SideUnsupported : side_result

let side_r (num:nat) (n:nat) (v:view) (e:senv) (f:func) (budget:nat) (c:circuit)
  : side_result =
  match nth f.blocks 0 with
  | None -> SideUnsupported
  | Some b0 ->
    if Cons? b0.phis then SideUnsupported
    else
      let base = 8 * n + 64 * length f.params in
      match srunm_r (freeze_var base num) v f never budget c [{ blk = 0; g = LConst true; env = e; k = 0 }] [] [] with
      | SROk c' ls _ -> SideOk c' ls
      | SROutOfFuel -> SideOutOfFuel
      | SRUnsupported -> SideUnsupported

let side (num:nat) (n:nat) (v:view) (e:senv) (f:func) (budget:nat) (c:circuit)
  : option (circuit & list leaf) =
  match side_r num n v e f budget c with
  | SideOk c' ls -> Some (c', ls)
  | _ -> None

let side_ok (asg:assignment) (f:func) (m:S.memory) (orc:S.oracle) (args:list S.value)
            (num:nat) (n:nat) (v:view) (e:senv) (budget:nat) (c:circuit)
  : Lemma (requires senv_ok c e /\ senv_val asg c e == S.bind_args 0 args /\
                    mworld asg (whole f m orc args) (freeze_var (8 * n + 64 * length f.params) num) v c)
          (ensures (match side num n v e f budget c with
                    | None -> True
                    | Some (c', ls) -> ext c c' /\ leaves_ok asg (whole f m orc args) c' ls)) =
  let x = whole f m orc args in
  match nth f.blocks 0 with
  | None -> ()
  | Some b0 ->
    if Cons? b0.phis then ()
    else begin
      let ev = S.bind_args 0 args in
      let aux (fuel:nat)
        : Lemma (L.finished (L.brun f m orc fuel 0 ev 0) ==>
                 L.reaches f m orc args (L.brun f m orc fuel 0 ev 0)) =
        L.run_from_unfold f m orc (fuel + 1) None 0 ev 0;
        assert (S.run f m orc (fuel + 1) args == L.brun f m orc fuel 0 ev 0) in
      Classical.forall_intro aux;
      let base = 8 * n + 64 * length f.params in
      srunm_r_ok asg x (freeze_var base num) v never budget c [{ blk = 0; g = LConst true; env = e; k = 0 }] [] []
    end

let first_width (ls:list leaf) : nat =
  match ls with
  | (_, x) :: _ -> length x.bits
  | [] -> 0

(* The width of the returned values, from whichever side has a leaf: a side with none never returns
   a defined value, and taking 0 from it would refuse the pair instead of reporting it. *)
let pair_width (la lb:list leaf) : nat =
  match la with
  | [] -> first_width lb
  | _ -> first_width la

let differ_m (c:circuit) (la lb:list leaf) : option (circuit & lit) =
  let w = pair_width la lb in
  match leaves_fold w c la with
  | None -> None
  | Some (c1, anya, bitsa) ->
    match leaves_fold w c1 lb with
    | None -> None
    | Some (c2, anyb, bitsb) ->
      let (c3, same) = eq_bits c2 bitsa bitsb in
      let (c4, both) = mk_and c3 anya anyb in
      let (c5, good) = mk_and c4 both same in
      Some (c5, lnot good)

(* The whole buffer as a view: offset 0, n bytes. *)
let whole_view (n:nat) (sm:smem) : view = { org = zeros 64; size = const_bits 64 n; win = sm }

noeq type miter_result =
  | MOk : circuit -> lit -> miter_result
  | MOutOfFuel : miter_result
  | MUnsupported : miter_result

let miter_r (n:nat) (fa fb:func) (budget:nat) : miter_result =
  if fa.params <> fb.params || n >= pow2 64 then MUnsupported
  else
    let (c0, sm) = init_mem n empty 0 in
    let v = whole_view n sm in
    match init_args (8 * n) c0 fa.params 0 with
    | None -> MUnsupported
    | Some (c1, e) ->
      match side_r 0 n v e fa budget c1 with
      | SideOutOfFuel -> MOutOfFuel
      | SideUnsupported -> MUnsupported
      | SideOk c2 la ->
        match side_r 1 n v e fb budget c2 with
        | SideOutOfFuel -> MOutOfFuel
        | SideUnsupported -> MUnsupported
        | SideOk c3 lb ->
          match differ_m c3 la lb with
          | None -> MUnsupported
          | Some (c4, bad) -> MOk c4 bad

let miter (n:nat) (fa fb:func) (budget:nat) : option (circuit & lit) =
  match miter_r n fa fb budget with
  | MOk c bad -> Some (c, bad)
  | _ -> None

(* Both runs reach the same defined value, so one amount of fuel shows it. *)
let join (fa fb:func) (m:S.memory) (oa ob:S.oracle) (args:list S.value) (v:nat)
  : Lemma (requires L.reaches fa m oa args (S.Ret (S.VInt (Some v))) /\
                    L.reaches fb m ob args (S.Ret (S.VInt (Some v))))
          (ensures exists (fuel:nat).
                     E.defined (S.run fa m oa fuel args) /\
                     S.run fa m oa fuel args == S.run fb m ob fuel args) =
  let goal = (exists (fuel:nat).
                E.defined (S.run fa m oa fuel args) /\
                S.run fa m oa fuel args == S.run fb m ob fuel args) in
  let o = S.Ret (S.VInt (Some v)) in
  Classical.exists_elim goal #nat #(fun fuela -> S.run fa m oa fuela args == o) ()
    (fun (fuela:nat{S.run fa m oa fuela args == o}) ->
       Classical.exists_elim goal #nat #(fun fuelb -> S.run fb m ob fuelb args == o) ()
         (fun (fuelb:nat{S.run fb m ob fuelb args == o}) ->
            let fuel = fuela + fuelb in
            L.run_from_le fa m oa fuela fuel None 0 (S.bind_args 0 args) 0;
            L.run_from_le fb m ob fuelb fuel None 0 (S.bind_args 0 args) 0;
            assert (S.run fa m oa fuel args == o);
            assert (S.run fb m ob fuel args == o)))

#push-options "--z3rlimit 150"
let differ_m_ok (asg:assignment) (fa fb:func) (m:S.memory) (oa ob:S.oracle) (args:list S.value)
                (c:circuit) (la lb:list leaf)
  : Lemma (requires leaves_ok asg (whole fa m oa args) c la /\ leaves_ok asg (whole fb m ob args) c lb)
          (ensures (match differ_m c la lb with
                    | None -> True
                    | Some (c', bad) ->
                      wf c' bad /\
                      (lval asg c' bad == false ==>
                         (exists (fuel:nat).
                            E.defined (S.run fa m oa fuel args) /\
                            S.run fa m oa fuel args == S.run fb m ob fuel args)))) =
  let xa = whole fa m oa args in
  let xb = whole fb m ob args in
  let w = pair_width la lb in
  leaves_fold_ok asg xa w c la;
  match leaves_fold w c la with
  | None -> ()
  | Some (c1, anya, bitsa) ->
    leaves_ext asg xb c c1 lb;
    leaves_fold_ok asg xb w c1 lb;
    match leaves_fold w c1 lb with
    | None -> ()
    | Some (c2, anyb, bitsb) ->
      ext_wfs c1 c2 bitsa; ext_bval asg c1 c2 bitsa;
      ext_wf c1 c2 anya; ext_lval asg c1 c2 anya;
      eq_bits_ok asg c2 bitsa bitsb;
      let (c3, same) = eq_bits c2 bitsa bitsb in
      ext_wf c2 c3 anya; ext_lval asg c2 c3 anya;
      ext_wf c2 c3 anyb; ext_lval asg c2 c3 anyb;
      mk_and_ok asg c3 anya anyb;
      let (c4, both) = mk_and c3 anya anyb in
      ext_wf c3 c4 same; ext_lval asg c3 c4 same;
      mk_and_ok asg c4 both same;
      let (c5, good) = mk_and c4 both same in
      lnot_ok asg c5 good;
      if lval asg c5 good then begin
        let v = bval asg c2 bitsa in
        assert (lval asg c1 anya /\ lval asg c2 anyb);
        assert (bval asg c1 bitsa == v /\ bval asg c2 bitsb == v);
        join fa fb m oa ob args v
      end
#pop-options

let unsat (r:option (circuit & lit)) : prop =
  match r with
  | None -> False
  | Some (c, bad) -> forall (asg:assignment). lval asg c bad == false

(* Division by a positive constant of a number written in that base, proved outside the large
   context of miter_point (where the same assertions timed out once a circuit gate gained a
   branch). *)
let digit_split (b:pos) (k:nat) (j:nat{j < b}) : Lemma ((b * k + j) / b == k /\ (b * k + j) % b == j) =
  FStar.Math.Lemmas.lemma_div_plus j k b;
  FStar.Math.Lemmas.small_div j b;
  FStar.Math.Lemmas.lemma_mod_plus j k b;
  FStar.Math.Lemmas.small_mod j b

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
let miter_point (n:nat) (fa fb:func) (budget:nat) (m:S.memory) (args:list S.value) (oa ob:S.oracle)
  : Lemma (requires unsat (miter n fa fb budget) /\ length m = n /\ E.bytes_ok m /\ E.args_ok fa.params args)
          (ensures exists (fuel:nat).
                     E.defined (S.run fa m oa fuel args) /\
                     S.run fa m oa fuel args == S.run fb m ob fuel args) =
  let nargs = length fa.params in
  let base = 8 * n + 64 * nargs in
  let asg = input_asg n nargs m args oa ob in
  args_len fa.params args;
  Classical.forall_intro (Classical.move_requires (nth0_byte m));
  let bytes (k j:nat) : Lemma (k < n /\ j < 8 ==> asg (byte_var k j) == bit_of (nth0 m k) j) =
    if k < n && j < 8 then digit_split 8 k j in
  Classical.forall_intro_2 bytes;
  init_mem_ok asg (nth0 m) empty n 0;
  mem_of_nth m (nth0 m) 0;
  let (c0, sm) = init_mem n empty 0 in
  let argbits (k j:nat) : Lemma (k < nargs /\ j < 64 ==> asg (arg_var (8 * n) k j) == bit_of (arg_num args k) j) =
    if k < nargs && j < 64 then digit_split 64 k j in
  Classical.forall_intro_2 argbits;
  let v = whole_view n sm in
  zeros_ok asg c0 64;
  const_bits_ok asg c0 64 n;
  FStar.Math.Lemmas.small_mod n (pow2 64);
  smem_win asg c0 m 0 sm;
  assert (view_ok c0 v /\ view_rel asg c0 v m);
  init_args_ok asg (8 * n) nargs (arg_num args) c0 fa.params 0 args;
  match init_args (8 * n) c0 fa.params 0 with
  | Some (c1, e) ->
    ext_view asg c0 c1 v m;
    orc_agrees_input n nargs m args oa ob 0;
    side_ok asg fa m oa args 0 n v e budget c1;
    (match side 0 n v e fa budget c1 with
     | Some (c2, la) ->
       ext_senv asg c1 c2 e; ext_view asg c1 c2 v m;
       orc_agrees_input n nargs m args oa ob 1;
       side_ok asg fb m ob args 1 n v e budget c2;
       (match side 1 n v e fb budget c2 with
        | Some (c3, lb) ->
          leaves_ext asg (whole fa m oa args) c2 c3 la;
          differ_m_ok asg fa fb m oa ob args c3 la lb))
#pop-options

let miter_sound (n:nat) (fa fb:func) (budget:nat)
  : Lemma (requires unsat (miter n fa fb budget))
          (ensures E.equivalent fa fb n) =
  let aux (m:S.memory) (args:list S.value) (oa ob:S.oracle)
    : Lemma ((length m = n /\ E.bytes_ok m /\ E.args_ok fa.params args) ==>
             (exists (fuel:nat).
                E.defined (S.run fa m oa fuel args) /\
                S.run fa m oa fuel args == S.run fb m ob fuel args)) =
    if length m = n && E.bytes_ok m && E.args_ok fa.params args
    then miter_point n fa fb budget m args oa ob in
  Classical.forall_intro_4 aux
