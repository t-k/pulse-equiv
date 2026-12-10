(* The obligations of span mode and what each one proves.

   An obligation starts both functions from a symbolic pair of states (the
   entry of both functions, or the blocks of one cut with fresh values for its
   live registers), runs each side until it returns or reaches a cut, and asks
   whether some pair of outcomes is good (PEquiv.Span.Good). Its literal `bad`
   is "the premise holds and no pair is good"; each obligation is a circuit of
   its own and is shown unsatisfiable on its own. *)
module PEquiv.Span.Obl

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Circuit.Word
open PEquiv.Sym.Scalar
open PEquiv.Sym.Value
open PEquiv.Sym.Mem
open PEquiv.Sym.Front
open PEquiv.Inputs
open PEquiv.Span.Live
open PEquiv.Span.Inv
open PEquiv.Span.Asg
open PEquiv.Span.Good
module S = PEquiv.Sem
module E = PEquiv.Equiv
module L = PEquiv.Sem.Lemmas
module SH = PEquiv.Sem.Shift

(* ---- the symbolic starting point ---- *)

let entry_vals (nb:list lit) : list svalue =
  [SPtr ({ bits = zeros 64; poison = LConst false }); SInt ({ bits = nb; poison = LConst false })]

#push-options "--fuel 3 --ifuel 1"
let entry_vals_ok (asg:assignment) (c:circuit) (nb:list lit) (n:nat)
  : Lemma (requires wfs c nb /\ length nb == 64 /\ bval asg c nb == n)
          (ensures svals_ok c (entry_vals nb) /\
                   svals asg c (entry_vals nb) == PEquiv.Equiv.Span.span_args n) =
  zeros_ok asg c 64
#pop-options

(* The arguments: the buffer at offset 0 and its length. *)
let entry_env (nb:list lit) : senv = sbind 0 (entry_vals nb)

noeq type start = {
  nb : list lit;              (* the buffer size *)
  sa : senv;                  (* side A's state *)
  sb : senv;                  (* side B's state *)
  pre : lit;                  (* the premise: the starting cut's invariant *)
  rb : option (list lit);     (* the starting rank, for a cut *)
  view : view;                (* the bytes the obligation may read *)
}

let start_ok (asg:assignment) (m:S.memory) (c:circuit) (st:start) (bound:option nat) : prop =
  wfs c st.nb /\ length st.nb == 64 /\ bval asg c st.nb == length m /\
  senv_ok c st.sa /\ senv_ok c st.sb /\ wf c st.pre /\ bound_rel asg c st.rb bound /\
  view_ok c st.view /\ view_rel asg c st.view m

let lives_len (ct:cut) : nat = length ct.live_a + length ct.live_b

(* The size and fresh values for the live registers of both sides. *)
let lives_part (ct:cut) (c:circuit) : option (circuit & list lit & senv & senv) =
  let (c1, nb) = size_bits c in
  match fresh_lives c1 0 ct.live_a with
  | None -> None
  | Some (c2, sa) ->
    match fresh_lives c2 (length ct.live_a) ct.live_b with
    | None -> None
    | Some (c3, sb) -> Some (c3, nb, sa, sb)

let cut_start (ct:cut) (c:circuit) : option (circuit & start) =
  let l = lives_len ct in
  let fva = freeze_var (frz_base l ct.width) 0 in
  match lives_part ct c with
  | None -> None
  | Some (c3, nb, sa, sb) ->
    match sinv fva c3 ct nb (map snd sa) (map snd sb) with
    | None -> None
    | Some (c4, li, rv, ov) ->
      if ct.width >= pow2 64 then None
      else
        let (c5, win) = fresh_win l c4 0 ct.width in
        Some (c5, { nb = nb; sa = sa @ entry_env nb; sb = sb @ entry_env nb; pre = li; rb = Some rv.bits;
                    view = { org = ov.bits; size = nb; win = win } })

let entry_start (w:nat) (c:circuit) : option (circuit & start) =
  let (c1, nb) = size_bits c in
  if w >= pow2 64 then None
  else
    let (c2, win) = fresh_win 0 c1 0 w in
    let e = entry_env nb in
    Some (c2, { nb = nb; sa = e; sb = e; pre = LConst true; rb = None;
                view = { org = zeros 64; size = nb; win = win } })

(* ---- running both sides and judging the outcomes ---- *)

let stop_a (cuts:list cut) (b:nat) : bool = existsb (fun (ct:cut) -> ct.blk_a = b) cuts
let stop_b (cuts:list cut) (b:nat) : bool = existsb (fun (ct:cut) -> ct.blk_b = b) cuts

let first (blk:nat) (e:senv) : entry = { blk = blk; g = LConst true; env = e; k = 0 }

let first_ok (asg:assignment) (x:ctx) (c:circuit) (blk:nat) (e:senv)
  : Lemma (requires senv_ok c e /\ truth x blk (senv_val asg c e) 0)
          (ensures front_ok asg x c [first blk e]) =
  assert_norm (front_ok asg x c [first blk e] <==> entry_ok asg x c (first blk e) /\ True)

let small_size (c:circuit) (nb:list lit) : circuit & lit = ult_word c nb (const_bits 64 (pow2 63))

let obligation (fa fb:func) (cuts:list cut) (budget:nat) (l w ba bb:nat) (s:option (circuit & start))
  : option (circuit & lit) =
  match s with
  | None -> None
  | Some (c1, st) ->
    let fva = freeze_var (frz_base l w) 0 in
    let fvb = freeze_var (frz_base l w) 1 in
    match srunm fva st.view fa (stop_a cuts) budget c1 [first ba st.sa] [] [] with
    | None -> None
    | Some (c2, la, ca) ->
      match srunm fvb st.view fb (stop_b cuts) budget c2 [first bb st.sb] [] [] with
      | None -> None
      | Some (c3, lb, cb) ->
        match goodness fva c3 cuts st.nb st.rb la lb ca cb with
        | None -> None
        | Some (c4, good) ->
          let (c5, small) = small_size c4 st.nb in
          let (c6, pre) = mk_and c5 st.pre small in
          Some (mk_and c6 pre (lnot good))

let obl_cut (fa fb:func) (cuts:list cut) (budget:nat) (ct:cut) : option (circuit & lit) =
  obligation fa fb cuts budget (lives_len ct) ct.width ct.blk_a ct.blk_b (cut_start ct empty)

let obl_entry (fa fb:func) (cuts:list cut) (budget:nat) (w:nat) : option (circuit & lit) =
  match nth fa.blocks 0, nth fb.blocks 0 with
  | Some b0a, Some b0b ->
    if Cons? b0a.phis || Cons? b0b.phis then None
    else obligation fa fb cuts budget 0 w 0 0 (entry_start w empty)
  | _ -> None

(* ---- what an obligation shows, in general ---- *)

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
let obligation_ok (asg:assignment) (xa xb:ctx) (cuts:list cut) (budget:nat) (l w ba bb:nat)
                  (s:option (circuit & start)) (bound:option nat) (ih:ih_t xa xb cuts bound)
  : Lemma (requires xb.m == xa.m /\ length xa.m < pow2 63 /\
                    (match s with
                     | None -> True
                     | Some (c1, st) ->
                       start_ok asg xa.m c1 st bound /\
                       orc_agrees asg (freeze_var (frz_base l w) 0) xa.orc /\
                       orc_agrees asg (freeze_var (frz_base l w) 1) xb.orc /\
                       truth xa ba (senv_val asg c1 st.sa) 0 /\ truth xb bb (senv_val asg c1 st.sb) 0))
          (ensures (match obligation xa.f xb.f cuts budget l w ba bb s with
                    | None -> True
                    | Some (c', bad) ->
                      (match s with
                       | Some (c1, st) ->
                         ext c1 c' /\ wf c' bad /\
                         (lval asg c' bad == false ==> lval asg c1 st.pre ==> concl xa xb)
                       | None -> False))) =
  match s with
  | None -> ()
  | Some (c1, st) ->
    let fva = freeze_var (frz_base l w) 0 in
    let fvb = freeze_var (frz_base l w) 1 in
    let m = xa.m in
    first_ok asg xa c1 ba st.sa;
    srunm_ok asg xa fva st.view (stop_a cuts) budget c1 [first ba st.sa] [] [];
    match srunm fva st.view xa.f (stop_a cuts) budget c1 [first ba st.sa] [] [] with
    | None -> ()
    | Some (c2, la, ca) ->
      ext_view asg c1 c2 st.view m;
      ext_senv asg c1 c2 st.sb;
      first_ok asg xb c2 bb st.sb;
      srunm_ok asg xb fvb st.view (stop_b cuts) budget c2 [first bb st.sb] [] [];
      match srunm fvb st.view xb.f (stop_b cuts) budget c2 [first bb st.sb] [] [] with
      | None -> ()
      | Some (c3, lb, cb) ->
        ext_trans c1 c2 c3;
        leaves_ext asg xa c2 c3 la;
        front_ext asg xa c2 c3 ca;
        ext_wfs c1 c3 st.nb; ext_bval asg c1 c3 st.nb;
        bound_ext asg c1 c3 st.rb bound;
        assert (gctx asg xa xb fva c3 cuts st.nb st.rb bound);
        goodness_ok asg xa xb fva c3 cuts st.nb st.rb bound ih la lb ca cb;
        match goodness fva c3 cuts st.nb st.rb la lb ca cb with
        | None -> ()
        | Some (c4, good) ->
          ext_trans c1 c3 c4;
          ext_wfs c1 c4 st.nb; ext_bval asg c1 c4 st.nb;
          const_bits_ok asg c4 64 (pow2 63);
          FStar.Math.Lemmas.small_mod (pow2 63) (pow2 64);
          ult_word_ok asg c4 st.nb (const_bits 64 (pow2 63));
          let (c5, small) = small_size c4 st.nb in
          ext_trans c1 c4 c5;
          ext_wf c1 c5 st.pre; ext_lval asg c1 c5 st.pre;
          mk_and_ok asg c5 st.pre small;
          let (c6, pre) = mk_and c5 st.pre small in
          ext_wf c4 c6 good; ext_lval asg c4 c6 good;
          ext_trans c4 c5 c6;
          lnot_ok asg c6 good;
          mk_and_ok asg c6 pre (lnot good);
          let (c7, _) = mk_and c6 pre (lnot good) in
          ext_trans c1 c5 c6; ext_trans c1 c6 c7
#pop-options

(* ---- the starting points stand for concrete states ---- *)

#push-options "--z3rlimit 100"
let lives_part_ok (asg:assignment) (ct:cut) (n:nat) (va vb:list S.value) (ea eb:S.env) (c:circuit)
  : Lemma (requires n < pow2 64 /\ (forall (j:nat). j < 64 ==> asg j == bit_of n j) /\
                    lookup_live ea ct.live_a == Some va /\ lookup_live eb ct.live_b == Some vb /\
                    slots_ok asg 0 va /\ slots_ok asg (length va) vb)
          (ensures (match lives_part ct c with
                    | None -> False
                    | Some (c', nb, sa, sb) ->
                      ext c c' /\ wfs c' nb /\ length nb == 64 /\ bval asg c' nb == n /\
                      senv_ok c' sa /\ senv_ok c' sb /\
                      senv_val asg c' sa == zip_env ct.live_a va /\ senv_val asg c' sb == zip_env ct.live_b vb /\
                      svals_ok c' (map snd sa) /\ svals asg c' (map snd sa) == va /\
                      svals_ok c' (map snd sb) /\ svals asg c' (map snd sb) == vb)) =
  lookup_live_len ea ct.live_a;
  size_ok asg c n;
  let (c1, nb) = size_bits c in
  fresh_lives_ok asg c1 0 ct.live_a va ea;
  let Some (c2, sa) = fresh_lives c1 0 ct.live_a in
  fresh_lives_ok asg c2 (length ct.live_a) ct.live_b vb eb;
  let Some (c3, sb) = fresh_lives c2 (length ct.live_a) ct.live_b in
  ext_trans c c1 c2; ext_trans c c2 c3; ext_trans c1 c2 c3;
  ext_wfs c1 c3 nb; ext_bval asg c1 c3 nb;
  ext_senv asg c2 c3 sa;
  svals_ext asg c2 c3 (map snd sa)
#pop-options

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
let cut_start_ok (ct:cut) (m:S.memory) (oa ob:S.oracle) (va vb:list S.value) (ea eb:S.env) (r p:nat) (c:circuit)
  : Lemma (requires length m < pow2 64 /\ E.bytes_ok m /\
                    lookup_live ea ct.live_a == Some va /\ lookup_live eb ct.live_b == Some vb /\
                    inv_vals m ct (length m) va vb r p)
          (ensures (let asg = seg_asg (lives_len ct) ct.width (length m) (va @ vb) m p oa ob in
                    match cut_start ct c with
                    | None -> True
                    | Some (c', st) ->
                      start_ok asg m c' st (Some r) /\ lval asg c' st.pre /\
                      senv_val asg c' st.sa == zip_env ct.live_a va @ S.bind_args 0 (PEquiv.Equiv.Span.span_args (length m)) /\
                      senv_val asg c' st.sb == zip_env ct.live_b vb @ S.bind_args 0 (PEquiv.Equiv.Span.span_args (length m)))) =
  let n = length m in
  let l = lives_len ct in
  let w = ct.width in
  let vals = va @ vb in
  let asg = seg_asg l w n vals m p oa ob in
  let fva = freeze_var (frz_base l w) 0 in
  lookup_live_len ea ct.live_a;
  lookup_live_len eb ct.live_b;
  append_length va vb;
  seg_size l w n vals m p oa ob;
  seg_slots l w n vals m p oa ob 0 vals;
  slots_split asg 0 va vb;
  lives_part_ok asg ct n va vb ea eb c;
  let Some (c3, nb, sa, sb) = lives_part ct c in
  seg_orc l w n vals m p oa ob 0;
  assert (side_orc 0 oa ob == oa);
  sinv_ok asg m oa fva c3 ct nb (map snd sa) (map snd sb);
  match sinv fva c3 ct nb (map snd sa) (map snd sb) with
  | None -> ()
  | Some (c4, li, rv, ov) ->
    if w >= pow2 64 then ()
    else begin
      assert (lval asg c4 li /\ bval asg c4 rv.bits == r /\ bval asg c4 ov.bits == p);
      fresh_win_ok l w n vals m p oa ob c4 0 w;
      let (c5, win) = fresh_win l c4 0 w in
      ext_trans c3 c4 c5;
      ext_wfs c3 c5 nb; ext_bval asg c3 c5 nb;
      ext_senv asg c3 c5 sa; ext_senv asg c3 c5 sb;
      ext_wf c4 c5 li; ext_lval asg c4 c5 li;
      ext_wfs c4 c5 rv.bits; ext_bval asg c4 c5 rv.bits;
      ext_wfs c4 c5 ov.bits; ext_bval asg c4 c5 ov.bits;
      entry_vals_ok asg c5 nb n;
      sbind_ok asg c5 0 (entry_vals nb);
      senv_append asg c5 sa (entry_env nb);
      senv_append asg c5 sb (entry_env nb);
      assert (p + 0 == p)
    end
#pop-options

#push-options "--z3rlimit 100 --fuel 1 --ifuel 1"
let entry_start_ok (m:S.memory) (oa ob:S.oracle) (w:nat) (c:circuit)
  : Lemma (requires length m < pow2 64 /\ E.bytes_ok m)
          (ensures (let asg = seg_asg 0 w (length m) [] m 0 oa ob in
                    match entry_start w c with
                    | None -> True
                    | Some (c', st) ->
                      start_ok asg m c' st None /\ lval asg c' st.pre /\ st.sb == st.sa /\
                      senv_val asg c' st.sa == S.bind_args 0 (PEquiv.Equiv.Span.span_args (length m)))) =
  let n = length m in
  let asg = seg_asg 0 w n [] m 0 oa ob in
  seg_size 0 w n [] m 0 oa ob;
  size_ok asg c n;
  let (c1, nb) = size_bits c in
  if w >= pow2 64 then ()
  else begin
    fresh_win_ok 0 w n [] m 0 oa ob c1 0 w;
    let (c2, win) = fresh_win 0 c1 0 w in
    ext_wfs c1 c2 nb; ext_bval asg c1 c2 nb;
    zeros_ok asg c2 64;
    entry_vals_ok asg c2 nb n;
    sbind_ok asg c2 0 (entry_vals nb)
  end
#pop-options

(* ---- each obligation, at a concrete state ---- *)

let seg_ctx (f:func) (m:S.memory) (orc:S.oracle) (blk:nat) (e:S.env) : ctx =
  { f = f; m = m; orc = orc; reach = SH.sreach f m orc blk e 0 }

#push-options "--fuel 3 --ifuel 1"
let args_sub (e:S.env) (n:nat)
  : Lemma (requires args_hold e n) (ensures L.sub (S.bind_args 0 (PEquiv.Equiv.Span.span_args n)) e) = ()
#pop-options

let start_truth (f:func) (m:S.memory) (orc:S.oracle) (blk:nat) (live:list (nat & ty)) (vals:list S.value)
                (e:S.env) (n:nat)
  : Lemma (requires lookup_live e live == Some vals /\ args_hold e n)
          (ensures truth (seg_ctx f m orc blk e) blk
                         (zip_env live vals @ S.bind_args 0 (PEquiv.Equiv.Span.span_args n)) 0) =
  let e' = zip_env live vals @ S.bind_args 0 (PEquiv.Equiv.Span.span_args n) in
  zip_sub live vals e;
  args_sub e n;
  sub_append (zip_env live vals) (S.bind_args 0 (PEquiv.Equiv.Span.span_args n)) e;
  let aux (fuel:nat)
    : Lemma (L.finished (L.brun f m orc fuel blk e' 0) ==> SH.sreach f m orc blk e 0 (L.brun f m orc fuel blk e' 0)) =
    if L.finished (L.brun f m orc fuel blk e' 0) then L.brun_mono f m orc fuel blk e' e 0 in
  Classical.forall_intro aux

let goal_abs (fa fb:func) (m:S.memory) (oa ob:S.oracle) (ct:cut) (ea eb:S.env) (ka kb:nat) : prop =
  exists (fuel:nat).
    E.defined (L.brun fa m oa fuel ct.blk_a ea ka) /\
    L.brun fa m oa fuel ct.blk_a ea ka == L.brun fb m ob fuel ct.blk_b eb kb

(* The induction hypothesis, with the oracles as they are. *)
let ih_abs (fa fb:func) (m:S.memory) (oa ob:S.oracle) (cuts:list cut) (bound:option nat) =
  ct:cut -> ea:S.env -> eb:S.env -> ka:nat -> kb:nat -> r:nat -> p:nat ->
  Lemma (requires memP ct cuts /\ below bound r /\ inv_holds m ct (length m) ea eb r p)
        (ensures goal_abs fa fb m oa ob ct ea eb ka kb)

let goal_shift (fa fb:func) (m:S.memory) (oa ob:S.oracle) (ka0 kb0:nat) (xa xb:ctx)
               (ct:cut) (ea eb:S.env) (ka kb:nat)
  : Lemma (requires xa.f == fa /\ xb.f == fb /\ xa.m == m /\ xb.m == m /\
                    xa.orc == SH.shift oa ka0 /\ xb.orc == SH.shift ob kb0 /\
                    goal_abs fa fb m oa ob ct ea eb (ka0 + ka) (kb0 + kb))
          (ensures ih_goal xa xb ct ea eb ka kb) =
  Classical.forall_intro (fun (fuel:nat) -> SH.brun_shift fa m oa ka0 fuel ct.blk_a ea ka);
  Classical.forall_intro (fun (fuel:nat) -> SH.brun_shift fb m ob kb0 fuel ct.blk_b eb kb)

let ih_shift (fa fb:func) (m:S.memory) (oa ob:S.oracle) (cuts:list cut) (bound:option nat)
             (h:ih_abs fa fb m oa ob cuts bound) (ka0 kb0:nat)
             (xa:ctx{xa.f == fa /\ xa.m == m /\ xa.orc == SH.shift oa ka0})
             (xb:ctx{xb.f == fb /\ xb.m == m /\ xb.orc == SH.shift ob kb0})
  : ih_t xa xb cuts bound =
  let aux (ct:cut) (ea eb:S.env) (ka kb r p:nat)
    : Lemma (requires memP ct cuts /\ below bound r /\ inv_holds xa.m ct (length xa.m) ea eb r p)
            (ensures ih_goal xa xb ct ea eb ka kb) =
    h ct ea eb (ka0 + ka) (kb0 + kb) r p;
    goal_shift fa fb m oa ob ka0 kb0 xa xb ct ea eb ka kb in
  aux

let concl_goal (fa fb:func) (m:S.memory) (oa ob:S.oracle) (ct:cut) (ea eb:S.env) (ka kb:nat)
  : Lemma (requires concl (seg_ctx fa m (SH.shift oa ka) ct.blk_a ea) (seg_ctx fb m (SH.shift ob kb) ct.blk_b eb))
          (ensures goal_abs fa fb m oa ob ct ea eb ka kb) =
  let xa = seg_ctx fa m (SH.shift oa ka) ct.blk_a ea in
  let xb = seg_ctx fb m (SH.shift ob kb) ct.blk_b eb in
  Classical.exists_elim (goal_abs fa fb m oa ob ct ea eb ka kb)
    #S.outcome #(fun o -> E.defined o /\ xa.reach o /\ xb.reach o) ()
    (fun o ->
       SH.sreach_shift fa m oa ka ct.blk_a ea 0 o;
       SH.sreach_shift fb m ob kb ct.blk_b eb 0 o;
       SH.brun_join fa fb m oa ob ct.blk_a ct.blk_b ea eb ka kb o)

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
let cut_point (fa fb:func) (cuts:list cut) (budget:nat) (ct:cut) (m:S.memory) (oa ob:S.oracle)
              (ea eb:S.env) (ka kb r p:nat) (h:ih_abs fa fb m oa ob cuts (Some r))
  : Lemma (requires PEquiv.Miter.unsat (obl_cut fa fb cuts budget ct) /\ length m < pow2 63 /\ E.bytes_ok m /\
                    inv_holds m ct (length m) ea eb r p)
          (ensures goal_abs fa fb m oa ob ct ea eb ka kb) =
  let n = length m in
  let Some va = lookup_live ea ct.live_a in
  let Some vb = lookup_live eb ct.live_b in
  let oa' = SH.shift oa ka in
  let ob' = SH.shift ob kb in
  let l = lives_len ct in
  let w = ct.width in
  let asg = seg_asg l w n (va @ vb) m p oa' ob' in
  let xa = seg_ctx fa m oa' ct.blk_a ea in
  let xb = seg_ctx fb m ob' ct.blk_b eb in
  cut_start_ok ct m oa' ob' va vb ea eb r p empty;
  match cut_start ct empty with
  | None -> ()
  | Some (c1, st) ->
    seg_orc l w n (va @ vb) m p oa' ob' 0;
    seg_orc l w n (va @ vb) m p oa' ob' 1;
    start_truth fa m oa' ct.blk_a ct.live_a va ea n;
    start_truth fb m ob' ct.blk_b ct.live_b vb eb n;
    let ih = ih_shift fa fb m oa ob cuts (Some r) h ka kb xa xb in
    obligation_ok asg xa xb cuts budget l w ct.blk_a ct.blk_b (cut_start ct empty) (Some r) ih;
    concl_goal fa fb m oa ob ct ea eb ka kb
#pop-options

let entry_join (fa fb:func) (m:S.memory) (oa ob:S.oracle) (args:list S.value) (o:S.outcome)
  : Lemma (requires E.defined o /\ L.reaches fa m oa args o /\ L.reaches fb m ob args o)
          (ensures exists (fuel:nat).
                     E.defined (S.run fa m oa fuel args) /\
                     S.run fa m oa fuel args == S.run fb m ob fuel args) =
  let goal = (exists (fuel:nat).
                E.defined (S.run fa m oa fuel args) /\
                S.run fa m oa fuel args == S.run fb m ob fuel args) in
  Classical.exists_elim goal #nat #(fun fuela -> S.run fa m oa fuela args == o) ()
    (fun (fuela:nat{S.run fa m oa fuela args == o}) ->
       Classical.exists_elim goal #nat #(fun fuelb -> S.run fb m ob fuelb args == o) ()
         (fun (fuelb:nat{S.run fb m ob fuelb args == o}) ->
            let fuel = fuela + fuelb in
            L.run_from_le fa m oa fuela fuel None 0 (S.bind_args 0 args) 0;
            L.run_from_le fb m ob fuelb fuel None 0 (S.bind_args 0 args) 0))

let entry_truth (f:func) (m:S.memory) (orc:S.oracle) (args:list S.value)
  : Lemma (requires (match nth f.blocks 0 with Some b0 -> Nil? b0.phis | None -> False))
          (ensures truth (PEquiv.Miter.whole f m orc args) 0 (S.bind_args 0 args) 0) =
  let ev = S.bind_args 0 args in
  let aux (fuel:nat)
    : Lemma (L.finished (L.brun f m orc fuel 0 ev 0) ==> L.reaches f m orc args (L.brun f m orc fuel 0 ev 0)) =
    L.run_from_unfold f m orc (fuel + 1) None 0 ev 0;
    assert (S.run f m orc (fuel + 1) args == L.brun f m orc fuel 0 ev 0) in
  Classical.forall_intro aux

let ih_whole (fa fb:func) (m:S.memory) (oa ob:S.oracle) (args:list S.value) (cuts:list cut)
             (h:ih_abs fa fb m oa ob cuts None)
  : ih_t (PEquiv.Miter.whole fa m oa args) (PEquiv.Miter.whole fb m ob args) cuts None =
  let aux (ct:cut) (ea eb:S.env) (ka kb r p:nat)
    : Lemma (requires memP ct cuts /\ below None r /\ inv_holds m ct (length m) ea eb r p)
            (ensures ih_goal (PEquiv.Miter.whole fa m oa args) (PEquiv.Miter.whole fb m ob args) ct ea eb ka kb) =
    h ct ea eb ka kb r p in
  aux

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
let entry_point (fa fb:func) (cuts:list cut) (budget:nat) (w:nat) (m:S.memory) (oa ob:S.oracle)
                (h:ih_abs fa fb m oa ob cuts None)
  : Lemma (requires PEquiv.Miter.unsat (obl_entry fa fb cuts budget w) /\ length m < pow2 63 /\ E.bytes_ok m)
          (ensures (let args = PEquiv.Equiv.Span.span_args (length m) in
                    exists (fuel:nat).
                      E.defined (S.run fa m oa fuel args) /\
                      S.run fa m oa fuel args == S.run fb m ob fuel args)) =
  let n = length m in
  let args = PEquiv.Equiv.Span.span_args n in
  let asg = seg_asg 0 w n [] m 0 oa ob in
  let xa = PEquiv.Miter.whole fa m oa args in
  let xb = PEquiv.Miter.whole fb m ob args in
  match nth fa.blocks 0, nth fb.blocks 0 with
  | Some b0a, Some b0b ->
    if Cons? b0a.phis || Cons? b0b.phis then ()
    else begin
      entry_start_ok m oa ob w empty;
      match entry_start w empty with
      | None -> ()
      | Some (c1, st) ->
        seg_orc 0 w n [] m 0 oa ob 0;
        seg_orc 0 w n [] m 0 oa ob 1;
        entry_truth fa m oa args;
        entry_truth fb m ob args;
        let ih = ih_whole fa fb m oa ob args cuts h in
        obligation_ok asg xa xb cuts budget 0 w 0 0 (entry_start w empty) None ih;
        Classical.exists_elim
          (exists (fuel:nat). E.defined (S.run fa m oa fuel args) /\ S.run fa m oa fuel args == S.run fb m ob fuel args)
          #S.outcome #(fun o -> E.defined o /\ xa.reach o /\ xb.reach o) ()
          (fun o -> entry_join fa fb m oa ob args o)
    end
  | _ -> ()
#pop-options
