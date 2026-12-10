(* When the two runs of one obligation end well.

   An obligation explores both functions from a pair of states until each
   returns or reaches a cut point. The pair of outcomes is good when both
   return the same defined value, or when both stand at the blocks of one cut,
   its invariant holds there, and (for an obligation that starts at a cut) the
   rank went down. The good literal is the disjunction over all such pairs. *)
module PEquiv.Span.Good

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Circuit.Word
open PEquiv.Sym.Scalar
open PEquiv.Sym.Value
open PEquiv.Sym.Mem
open PEquiv.Sym.Front
open PEquiv.Span.Live
open PEquiv.Span.Inv
open PEquiv.Miter
module S = PEquiv.Sem
module E = PEquiv.Equiv
module L = PEquiv.Sem.Lemmas

(* What an obligation shows: the two explored runs have one defined outcome. *)
let concl (xa xb:ctx) : prop = exists (o:S.outcome). E.defined o /\ xa.reach o /\ xb.reach o

let below (bound:option nat) (r:nat) : bool =
  match bound with
  | None -> true
  | Some b -> r < b

(* What an obligation may assume: from any pair of states at a cut whose
   invariant holds with a rank under the bound, the two runs finish with the
   same defined outcome. It is passed as a lemma, so that using it is a call
   and not a quantifier for the solver to instantiate. *)
let ih_goal (xa xb:ctx) (ct:cut) (ea eb:S.env) (ka kb:nat) : prop =
  exists (fuel:nat).
    E.defined (L.brun xa.f xa.m xa.orc fuel ct.blk_a ea ka) /\
    L.brun xa.f xa.m xa.orc fuel ct.blk_a ea ka == L.brun xb.f xb.m xb.orc fuel ct.blk_b eb kb

let ih_t (xa xb:ctx) (cuts:list cut) (bound:option nat) =
  ct:cut -> ea:S.env -> eb:S.env -> ka:nat -> kb:nat -> r:nat -> p:nat ->
  Lemma (requires memP ct cuts /\ below bound r /\ inv_holds xa.m ct (length xa.m) ea eb r p)
        (ensures ih_goal xa xb ct ea eb ka kb)

(* The literals of the bound stand for the number. *)
let bound_rel (asg:assignment) (c:circuit) (rb:option (list lit)) (bound:option nat) : prop =
  match rb, bound with
  | None, None -> True
  | Some bits, Some r -> wfs c bits /\ length bits == 64 /\ bval asg c bits == r
  | _ -> False

let bound_ext (asg:assignment) (c c':circuit) (rb:option (list lit)) (bound:option nat)
  : Lemma (requires ext c c' /\ bound_rel asg c rb bound) (ensures bound_rel asg c' rb bound) =
  match rb with
  | Some bits -> ext_wfs c c' bits; ext_bval asg c c' bits
  | None -> ()

(* The reached state's finished outcomes are the explored run's, and the
   induction hypothesis gives one such outcome on each side. *)
let reach_pair (xa xb:ctx) (cuts:list cut) (bound:option nat) (ih:ih_t xa xb cuts bound)
               (ct:cut) (ea eb:S.env) (ka kb r p:nat)
  : Lemma (requires memP ct cuts /\ below bound r /\
                    inv_holds xa.m ct (length xa.m) ea eb r p /\
                    truth xa ct.blk_a ea ka /\ truth xb ct.blk_b eb kb)
          (ensures concl xa xb) =
  ih ct ea eb ka kb r p;
  Classical.exists_elim (concl xa xb)
    #nat #(fun fuel -> E.defined (L.brun xa.f xa.m xa.orc fuel ct.blk_a ea ka) /\
                       L.brun xa.f xa.m xa.orc fuel ct.blk_a ea ka == L.brun xb.f xb.m xb.orc fuel ct.blk_b eb kb) ()
    (fun fuel -> ())

(* ---- one pair of cut entries ---- *)

let rank_below (c:circuit) (rb:option (list lit)) (rv:sscalar) : circuit & lit =
  match rb with
  | None -> (c, LConst true)
  | Some bits -> if length bits = 64 && length rv.bits = 64 then ult_word c rv.bits bits else (c, LConst false)

let rank_below_ok (asg:assignment) (c:circuit) (rb:option (list lit)) (bound:option nat) (rv:sscalar)
  : Lemma (requires bound_rel asg c rb bound /\ wfs c rv.bits)
          (ensures (let (c', lt) = rank_below c rb rv in
                    ext c c' /\ wf c' lt /\ (lval asg c' lt ==> below bound (bval asg c rv.bits)))) =
  match rb with
  | None -> ()
  | Some bits -> if length bits = 64 && length rv.bits = 64 then ult_word_ok asg c rv.bits bits

(* The arguments as the obligations bind them. Registers 0 and 1 are never
   written in SSA form, and merging two equal values gives the same value, so a
   reached state still holds these very values; anything else is refused. *)
let sargs_ok (e:senv) (nb:list lit) : bool =
  assoc 0 e = Some (SPtr ({ bits = zeros 64; poison = LConst false })) &&
  assoc 1 e = Some (SInt ({ bits = nb; poison = LConst false }))

let sargs_val (asg:assignment) (c:circuit) (e:senv) (nb:list lit) (n:nat)
  : Lemma (requires senv_ok c e /\ sargs_ok e nb /\ wfs c nb /\ length nb == 64 /\ bval asg c nb == n)
          (ensures args_hold (senv_val asg c e) n) =
  senv_assoc asg c e 0; senv_assoc asg c e 1; zeros_ok asg c 64

let pair_good (fvk:nat -> nat -> nat) (c:circuit) (ct:cut) (nb:list lit) (rb:option (list lit)) (ea eb:entry)
  : option (circuit & lit) =
  if ea.blk <> ct.blk_a || eb.blk <> ct.blk_b || not (sargs_ok ea.env nb) || not (sargs_ok eb.env nb) then None
  else
    match slive ea.env ct.live_a, slive eb.env ct.live_b with
    | Some va, Some vb ->
      (match sinv fvk c ct nb va vb with
       | None -> None
       | Some (c1, l, rv, _) ->
         let (c2, lt) = rank_below c1 rb rv in
         let (c3, g1) = mk_and c2 ea.g eb.g in
         let (c4, g2) = mk_and c3 l lt in
         Some (mk_and c4 g1 g2))
    | _ -> None

(* The facts every step of the fold needs about the world. *)
let gctx (asg:assignment) (xa xb:ctx) (fvk:nat -> nat -> nat) (c:circuit) (cuts:list cut) (nb:list lit)
         (rb:option (list lit)) (bound:option nat) : prop =
  xb.m == xa.m /\ wfs c nb /\ length nb == 64 /\ bval asg c nb == length xa.m /\
  orc_agrees asg fvk xa.orc /\ bound_rel asg c rb bound

let gctx_ext (asg:assignment) (xa xb:ctx) (fvk:nat -> nat -> nat) (c c':circuit) (cuts:list cut) (nb:list lit)
             (rb:option (list lit)) (bound:option nat)
  : Lemma (requires ext c c' /\ gctx asg xa xb fvk c cuts nb rb bound)
          (ensures gctx asg xa xb fvk c' cuts nb rb bound) =
  ext_wfs c c' nb; ext_bval asg c c' nb; bound_ext asg c c' rb bound

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
let pair_good_ok (asg:assignment) (xa xb:ctx) (fvk:nat -> nat -> nat) (c:circuit) (cuts:list cut) (ct:cut)
                 (nb:list lit) (rb:option (list lit)) (bound:option nat) (ih:ih_t xa xb cuts bound) (ea eb:entry)
  : Lemma (requires gctx asg xa xb fvk c cuts nb rb bound /\ memP ct cuts /\
                    entry_ok asg xa c ea /\ entry_ok asg xb c eb)
          (ensures (match pair_good fvk c ct nb rb ea eb with
                    | None -> True
                    | Some (c', g) -> ext c c' /\ wf c' g /\ (lval asg c' g ==> concl xa xb))) =
  if ea.blk <> ct.blk_a || eb.blk <> ct.blk_b || not (sargs_ok ea.env nb) || not (sargs_ok eb.env nb) then ()
  else begin
    sargs_val asg c ea.env nb (length xa.m);
    sargs_val asg c eb.env nb (length xa.m);
    slive_ok asg c ea.env ct.live_a;
    slive_ok asg c eb.env ct.live_b;
    match slive ea.env ct.live_a, slive eb.env ct.live_b with
    | Some va, Some vb ->
      sinv_ok asg xa.m xa.orc fvk c ct nb va vb;
      (match sinv fvk c ct nb va vb with
       | None -> ()
       | Some (c1, l, rv, ov) ->
         bound_ext asg c c1 rb bound;
         rank_below_ok asg c1 rb bound rv;
         let (c2, lt) = rank_below c1 rb rv in
         ext_trans c c1 c2;
         ext_wf c c2 ea.g; ext_lval asg c c2 ea.g;
         ext_wf c c2 eb.g; ext_lval asg c c2 eb.g;
         ext_wf c1 c2 l; ext_lval asg c1 c2 l;
         mk_and_ok asg c2 ea.g eb.g;
         let (c3, g1) = mk_and c2 ea.g eb.g in
         ext_wf c2 c3 l; ext_lval asg c2 c3 l;
         ext_wf c2 c3 lt; ext_lval asg c2 c3 lt;
         mk_and_ok asg c3 l lt;
         let (c4, g2) = mk_and c3 l lt in
         ext_trans c2 c3 c4;
         ext_wf c3 c4 g1; ext_lval asg c3 c4 g1;
         mk_and_ok asg c4 g1 g2;
         let (c5, g) = mk_and c4 g1 g2 in
         ext_trans c c2 c4; ext_trans c c4 c5;
         if lval asg c5 g then begin
           let ena = senv_val asg c ea.env in
           let enb = senv_val asg c eb.env in
           let r = bval asg c1 rv.bits in
           let p = bval asg c1 ov.bits in
           assert (lval asg c ea.g /\ lval asg c eb.g /\ lval asg c1 l /\ below bound r);
           assert (inv_vals xa.m ct (length xa.m) (svals asg c va) (svals asg c vb) r p);
           assert (inv_holds xa.m ct (length xa.m) ena enb r p);
           reach_pair xa xb cuts bound ih ct ena enb ea.k eb.k r p
         end)
    | _ -> ()
  end
#pop-options

(* ---- the fold over all pairs ---- *)

(* acc is true only when the conclusion holds. *)
let acc_ok (asg:assignment) (xa xb:ctx) (c:circuit) (acc:lit) : prop =
  wf c acc /\ (lval asg c acc ==> concl xa xb)

let add_ok (asg:assignment) (xa xb:ctx) (c:circuit) (acc g:lit)
  : Lemma (requires acc_ok asg xa xb c acc /\ acc_ok asg xa xb c g)
          (ensures (let (c', acc') = mk_or c acc g in ext c c' /\ acc_ok asg xa xb c' acc')) =
  mk_or_ok asg c acc g

let acc_ext (asg:assignment) (xa xb:ctx) (c c':circuit) (acc:lit)
  : Lemma (requires ext c c' /\ acc_ok asg xa xb c acc) (ensures acc_ok asg xa xb c' acc) =
  ext_wf c c' acc; ext_lval asg c c' acc

let rec good_b (fvk:nat -> nat -> nat) (c:circuit) (ct:cut) (nb:list lit) (rb:option (list lit))
               (ea:entry) (cb:list entry) (acc:lit) : Tot (circuit & lit) (decreases cb) =
  match cb with
  | [] -> (c, acc)
  | eb :: tl ->
    match pair_good fvk c ct nb rb ea eb with
    | None -> good_b fvk c ct nb rb ea tl acc
    | Some (c1, g) ->
      let (c2, acc') = mk_or c1 acc g in
      good_b fvk c2 ct nb rb ea tl acc'

let rec good_b_ok (asg:assignment) (xa xb:ctx) (fvk:nat -> nat -> nat) (c:circuit) (cuts:list cut) (ct:cut)
                  (nb:list lit) (rb:option (list lit)) (bound:option nat) (ih:ih_t xa xb cuts bound)
                  (ea:entry) (cb:list entry) (acc:lit)
  : Lemma (requires gctx asg xa xb fvk c cuts nb rb bound /\ memP ct cuts /\
                    entry_ok asg xa c ea /\ front_ok asg xb c cb /\ acc_ok asg xa xb c acc)
          (ensures (let (c', acc') = good_b fvk c ct nb rb ea cb acc in ext c c' /\ acc_ok asg xa xb c' acc'))
          (decreases cb) =
  match cb with
  | [] -> ()
  | eb :: tl ->
    pair_good_ok asg xa xb fvk c cuts ct nb rb bound ih ea eb;
    match pair_good fvk c ct nb rb ea eb with
    | None -> good_b_ok asg xa xb fvk c cuts ct nb rb bound ih ea tl acc
    | Some (c1, g) ->
      acc_ext asg xa xb c c1 acc;
      add_ok asg xa xb c1 acc g;
      let (c2, acc') = mk_or c1 acc g in
      ext_trans c c1 c2;
      gctx_ext asg xa xb fvk c c2 cuts nb rb bound;
      entry_ext asg xa c c2 ea;
      front_ext asg xb c c2 tl;
      good_b_ok asg xa xb fvk c2 cuts ct nb rb bound ih ea tl acc';
      let (c3, _) = good_b fvk c2 ct nb rb ea tl acc' in
      ext_trans c c2 c3

let rec good_a (fvk:nat -> nat -> nat) (c:circuit) (ct:cut) (nb:list lit) (rb:option (list lit))
               (ca cb:list entry) (acc:lit) : Tot (circuit & lit) (decreases ca) =
  match ca with
  | [] -> (c, acc)
  | ea :: tl ->
    let (c1, acc1) = good_b fvk c ct nb rb ea cb acc in
    good_a fvk c1 ct nb rb tl cb acc1

let rec good_a_ok (asg:assignment) (xa xb:ctx) (fvk:nat -> nat -> nat) (c:circuit) (cuts:list cut) (ct:cut)
                  (nb:list lit) (rb:option (list lit)) (bound:option nat) (ih:ih_t xa xb cuts bound)
                  (ca cb:list entry) (acc:lit)
  : Lemma (requires gctx asg xa xb fvk c cuts nb rb bound /\ memP ct cuts /\
                    front_ok asg xa c ca /\ front_ok asg xb c cb /\ acc_ok asg xa xb c acc)
          (ensures (let (c', acc') = good_a fvk c ct nb rb ca cb acc in ext c c' /\ acc_ok asg xa xb c' acc'))
          (decreases ca) =
  match ca with
  | [] -> ()
  | ea :: tl ->
    good_b_ok asg xa xb fvk c cuts ct nb rb bound ih ea cb acc;
    let (c1, acc1) = good_b fvk c ct nb rb ea cb acc in
    gctx_ext asg xa xb fvk c c1 cuts nb rb bound;
    front_ext asg xa c c1 tl;
    front_ext asg xb c c1 cb;
    good_a_ok asg xa xb fvk c1 cuts ct nb rb bound ih tl cb acc1;
    let (c2, _) = good_a fvk c1 ct nb rb tl cb acc1 in
    ext_trans c c1 c2

let rec good_cuts (fvk:nat -> nat -> nat) (c:circuit) (cs:list cut) (nb:list lit) (rb:option (list lit))
                  (ca cb:list entry) (acc:lit) : Tot (circuit & lit) (decreases cs) =
  match cs with
  | [] -> (c, acc)
  | ct :: tl ->
    let (c1, acc1) = good_a fvk c ct nb rb ca cb acc in
    good_cuts fvk c1 tl nb rb ca cb acc1

let rec good_cuts_ok (asg:assignment) (xa xb:ctx) (fvk:nat -> nat -> nat) (c:circuit) (cuts cs:list cut)
                     (nb:list lit) (rb:option (list lit)) (bound:option nat) (ih:ih_t xa xb cuts bound)
                     (ca cb:list entry) (acc:lit)
  : Lemma (requires gctx asg xa xb fvk c cuts nb rb bound /\ (forall (ct:cut). memP ct cs ==> memP ct cuts) /\
                    front_ok asg xa c ca /\ front_ok asg xb c cb /\ acc_ok asg xa xb c acc)
          (ensures (let (c', acc') = good_cuts fvk c cs nb rb ca cb acc in ext c c' /\ acc_ok asg xa xb c' acc'))
          (decreases cs) =
  match cs with
  | [] -> ()
  | ct :: tl ->
    good_a_ok asg xa xb fvk c cuts ct nb rb bound ih ca cb acc;
    let (c1, acc1) = good_a fvk c ct nb rb ca cb acc in
    gctx_ext asg xa xb fvk c c1 cuts nb rb bound;
    front_ext asg xa c c1 ca;
    front_ext asg xb c c1 cb;
    good_cuts_ok asg xa xb fvk c1 cuts tl nb rb bound ih ca cb acc1;
    let (c2, _) = good_cuts fvk c1 tl nb rb ca cb acc1 in
    ext_trans c c1 c2

(* ---- both return ---- *)

let ret_good (c:circuit) (la lb:list leaf) : option (circuit & lit) =
  let w = pair_width la lb in
  match leaves_fold w c la with
  | None -> None
  | Some (c1, anya, bitsa) ->
    match leaves_fold w c1 lb with
    | None -> None
    | Some (c2, anyb, bitsb) ->
      let (c3, same) = eq_bits c2 bitsa bitsb in
      let (c4, both) = mk_and c3 anya anyb in
      Some (mk_and c4 both same)

#push-options "--z3rlimit 150"
let ret_good_ok (asg:assignment) (xa xb:ctx) (c:circuit) (la lb:list leaf)
  : Lemma (requires leaves_ok asg xa c la /\ leaves_ok asg xb c lb)
          (ensures (match ret_good c la lb with
                    | None -> True
                    | Some (c', g) -> ext c c' /\ acc_ok asg xa xb c' g)) =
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
      let (c5, g) = mk_and c4 both same in
      ext_trans c1 c2 c3; ext_trans c c1 c3; ext_trans c c3 c4; ext_trans c c4 c5;
      if lval asg c5 g then begin
        let v = bval asg c2 bitsa in
        assert (lval asg c1 anya /\ lval asg c2 anyb);
        assert (bval asg c1 bitsa == v /\ bval asg c2 bitsb == v);
        assert (E.defined (S.Ret (S.VInt (Some v))))
      end
#pop-options

(* ---- all of it ---- *)

let goodness (fvk:nat -> nat -> nat) (c:circuit) (cuts:list cut) (nb:list lit) (rb:option (list lit))
             (la lb:list leaf) (ca cb:list entry) : option (circuit & lit) =
  match ret_good c la lb with
  | None -> None
  | Some (c1, g0) -> Some (good_cuts fvk c1 cuts nb rb ca cb g0)

let goodness_ok (asg:assignment) (xa xb:ctx) (fvk:nat -> nat -> nat) (c:circuit) (cuts:list cut)
                (nb:list lit) (rb:option (list lit)) (bound:option nat) (ih:ih_t xa xb cuts bound)
                (la lb:list leaf) (ca cb:list entry)
  : Lemma (requires gctx asg xa xb fvk c cuts nb rb bound /\
                    leaves_ok asg xa c la /\ leaves_ok asg xb c lb /\
                    front_ok asg xa c ca /\ front_ok asg xb c cb)
          (ensures (match goodness fvk c cuts nb rb la lb ca cb with
                    | None -> True
                    | Some (c', g) -> ext c c' /\ acc_ok asg xa xb c' g)) =
  ret_good_ok asg xa xb c la lb;
  match ret_good c la lb with
  | None -> ()
  | Some (c1, g0) ->
    gctx_ext asg xa xb fvk c c1 cuts nb rb bound;
    front_ext asg xa c c1 ca;
    front_ext asg xb c c1 cb;
    good_cuts_ok asg xa xb fvk c1 cuts cuts nb rb bound ih ca cb g0;
    let (c2, _) = good_cuts fvk c1 cuts nb rb ca cb g0 in
    ext_trans c c1 c2
