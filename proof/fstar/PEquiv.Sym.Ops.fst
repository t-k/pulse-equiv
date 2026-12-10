(* Symbolic comparison, casts, range checks, cttz and select, each proved
   against the corresponding scalar function of PEquiv.Sem. *)
module PEquiv.Sym.Ops

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Circuit.Word
open PEquiv.Circuit.Arith
open PEquiv.Sym.Scalar
module S = PEquiv.Sem
module M = FStar.Math.Lemmas

(* ---- icmp ---- *)

let cmp_bit (p:pred) (c:circuit) (xs ys:list lit) : circuit & lit =
  match p with
  | Eq -> eq_bits c xs ys
  | Ne -> let (c', r) = eq_bits c xs ys in (c', lnot r)
  | Ult -> ult_word c xs ys
  | Ugt -> ult_word c ys xs
  | Uge -> let (c', r) = ult_word c xs ys in (c', lnot r)
  | Ule -> let (c', r) = ult_word c ys xs in (c', lnot r)
  | Slt -> slt_word c xs ys
  | Sgt -> slt_word c ys xs
  | Sge -> let (c', r) = slt_word c xs ys in (c', lnot r)
  | Sle -> let (c', r) = slt_word c ys xs in (c', lnot r)

let pred_holds (p:pred) (w:pos) (a b:nat) : bool =
  let sa = S.to_signed w a in
  let sb = S.to_signed w b in
  match p with
  | Eq -> a = b | Ne -> a <> b
  | Ugt -> a > b | Uge -> a >= b | Ult -> a < b | Ule -> a <= b
  | Sgt -> sa > sb | Sge -> sa >= sb | Slt -> sa < sb | Sle -> sa <= sb

let cmp_bit_ok (asg:assignment) (p:pred) (w:pos) (c:circuit) (xs ys:list lit)
  : Lemma (requires wfs c xs /\ wfs c ys /\ length xs == w /\ length ys == w)
          (ensures (let (c', r) = cmp_bit p c xs ys in
                    ext c c' /\ wf c' r /\
                    lval asg c' r == pred_holds p w (bval asg c xs) (bval asg c ys))) =
  match p with
  | Eq -> eq_bits_ok asg c xs ys
  | Ne -> eq_bits_ok asg c xs ys; let (c', r) = eq_bits c xs ys in lnot_ok asg c' r
  | Ult -> ult_word_ok asg c xs ys
  | Ugt -> ult_word_ok asg c ys xs
  | Uge -> ult_word_ok asg c xs ys; let (c', r) = ult_word c xs ys in lnot_ok asg c' r
  | Ule -> ult_word_ok asg c ys xs; let (c', r) = ult_word c ys xs in lnot_ok asg c' r
  | Slt -> slt_word_ok asg c xs ys
  | Sgt -> slt_word_ok asg c ys xs
  | Sge -> slt_word_ok asg c xs ys; let (c', r) = slt_word c xs ys in lnot_ok asg c' r
  | Sle -> slt_word_ok asg c ys xs; let (c', r) = slt_word c ys xs in lnot_ok asg c' r

let scmp (p:pred) (fl:flags) (c:circuit) (x y:sscalar) : circuit & sscalar =
  let (c0, pin) = mk_or c x.poison y.poison in
  let (c1, r) = cmp_bit p c0 x.bits y.bits in
  let (c2, signs) = mk_xor c1 (msb x.bits) (msb y.bits) in
  finish c2 pin (flag fl.samesign signs) [r]

let scmp_ok (asg:assignment) (p:pred) (fl:flags) (w:pos) (c:circuit) (x y:sscalar)
  : Lemma (requires sc_wf c w x /\ sc_wf c w y)
          (ensures (let (c', r) = scmp p fl c x y in
                    ext c c' /\ sc_wf c' 1 r /\
                    sc_val asg c' r ==
                    S.lift2 (S.cmp_scalar p fl w) (sc_val asg c x) (sc_val asg c y))) =
  let (c0, pin) = mk_or c x.poison y.poison in
  mk_or_ok asg c x.poison y.poison;
  ext_sc asg c c0 w x; ext_sc asg c c0 w y;
  let (c1, r) = cmp_bit p c0 x.bits y.bits in
  cmp_bit_ok asg p w c0 x.bits y.bits;
  ext_sc asg c0 c1 w x; ext_sc asg c0 c1 w y;
  msb_ok asg c1 x.bits; msb_ok asg c1 y.bits;
  let (c2, signs) = mk_xor c1 (msb x.bits) (msb y.bits) in
  mk_xor_ok asg c1 (msb x.bits) (msb y.bits);
  ext_trans c c0 c1; ext_trans c c1 c2; ext_trans c0 c1 c2;
  ext_wf c0 c2 pin; ext_lval asg c0 c2 pin;
  ext_wf c1 c2 r; ext_lval asg c1 c2 r;
  finish_ok asg c2 1 pin (flag fl.samesign signs) [r];
  let (c3, _) = finish c2 pin (flag fl.samesign signs) [r] in
  ext_trans c c2 c3

(* ---- casts ---- *)

let wrap_signed (n:pos) (s:int)
  : Lemma (requires - (pow2 n) <= s /\ s < pow2 n)
          (ensures S.wrap n s == (if s >= 0 then s else s + pow2 n)) =
  if s >= 0 then M.small_mod s (pow2 n)
  else begin
    M.lemma_mod_plus (s + pow2 n) (-1) (pow2 n);
    M.small_mod (s + pow2 n) (pow2 n)
  end

(* trunc nsw: the value survives iff sign-extending the low part gives it back. *)
let trunc_nsw_arith (wf wt:pos) (a:nat)
  : Lemma (requires wt < wf /\ a < pow2 wf)
          (ensures (let r = S.wrap wt a in
                    (S.wrap wf (S.to_signed wt r) = a) == (S.to_signed wf a = S.to_signed wt r))) =
  let r = S.wrap wt a in
  M.small_mod r (pow2 wt);
  M.small_mod a (pow2 wf);
  M.pow2_double_mult (wt - 1);
  M.pow2_double_mult (wf - 1);
  M.pow2_le_compat (wf - 1) wt;
  wrap_signed wf (S.to_signed wt r)

let scast (op:castop) (fl:flags) (wt:pos) (c:circuit) (x:sscalar) : circuit & sscalar =
  match op with
  | ZExt -> finish c x.poison (flag fl.nneg (msb x.bits)) (zext_word wt x.bits)
  | SExt -> finish c x.poison (LConst false) (sext_word wt x.bits)
  | Trunc ->
    let lo = S.take wt x.bits in
    let hi = S.drop wt x.bits in
    let (c1, hi_zero) = eq_bits c hi (zeros (length hi)) in
    let (c2, same) = eq_bits c1 (sext_word (length x.bits) lo) x.bits in
    let (c3, viol) = mk_or c2 (flag fl.nuw (lnot hi_zero)) (flag fl.nsw (lnot same)) in
    finish c3 x.poison viol lo

#push-options "--z3rlimit 60"
let scast_ok (asg:assignment) (op:castop) (fl:flags) (wf wt:pos) (c:circuit) (x:sscalar)
  : Lemma (requires sc_wf c wf x /\ (match op with | Trunc -> wt < wf | _ -> wf < wt))
          (ensures (let (c', r) = scast op fl wt c x in
                    ext c c' /\ sc_wf c' wt r /\
                    sc_val asg c' r == S.lift1 (S.cast_scalar op fl wf wt) (sc_val asg c x))) =
  let a = bval asg c x.bits in
  bval_bound asg c x.bits;
  M.small_mod a (pow2 wf);
  match op with
  | ZExt ->
    msb_ok asg c x.bits;
    zext_word_ok asg c wt x.bits;
    finish_ok asg c wt x.poison (flag fl.nneg (msb x.bits)) (zext_word wt x.bits)
  | SExt ->
    sext_word_ok asg c wt x.bits;
    finish_ok asg c wt x.poison (LConst false) (sext_word wt x.bits)
  | Trunc ->
    let lo = S.take wt x.bits in
    let hi = S.drop wt x.bits in
    split_ok asg c wt x.bits;
    take_drop wt x.bits;
    zeros_ok asg c (length hi);
    let (c1, hi_zero) = eq_bits c hi (zeros (length hi)) in
    eq_bits_ok asg c hi (zeros (length hi));
    ext_wfs c c1 lo; ext_bval asg c c1 lo;
    ext_wfs c c1 x.bits; ext_bval asg c c1 x.bits;
    sext_word_ok asg c1 wf lo;
    let (c2, same) = eq_bits c1 (sext_word wf lo) x.bits in
    eq_bits_ok asg c1 (sext_word wf lo) x.bits;
    ext_wf c1 c2 hi_zero; ext_lval asg c1 c2 hi_zero;
    lnot_ok asg c2 hi_zero; lnot_ok asg c2 same;
    let (c3, viol) = mk_or c2 (flag fl.nuw (lnot hi_zero)) (flag fl.nsw (lnot same)) in
    mk_or_ok asg c2 (flag fl.nuw (lnot hi_zero)) (flag fl.nsw (lnot same));
    ext_trans c c1 c2; ext_trans c c2 c3;
    ext_wf c c3 x.poison; ext_lval asg c c3 x.poison;
    ext_wfs c c3 lo; ext_bval asg c c3 lo;
    trunc_nsw_arith wf wt a;
    (* a >= 2^wt exactly when the high part is non-zero *)
    M.euclidean_division_definition a (pow2 wt);
    finish_ok asg c3 wt x.poison viol lo;
    let (c4, _) = finish c3 x.poison viol lo in
    ext_trans c c3 c4
#pop-options

(* ---- range attributes ---- *)

(* A literal that holds when the word lies outside the range. *)
let range_viol (r:range) (c:circuit) (xs:list lit) : circuit & lit =
  match r with
  | None -> (c, LConst false)
  | Some (lo, hi) ->
    let w = length xs in
    let (c1, d, _) = sub_word c xs (const_bits w lo) in
    let (c2, inside) = ult_word c1 d (const_bits w (S.wrap w (hi - lo))) in
    (c2, lnot inside)

let range_viol_ok (asg:assignment) (r:range) (w:pos) (c:circuit) (xs:list lit)
  : Lemma (requires wfs c xs /\ length xs == w)
          (ensures (let (c', v) = range_viol r c xs in
                    ext c c' /\ wf c' v /\
                    lval asg c' v == not (S.in_range w r (bval asg c xs)))) =
  match r with
  | None -> ()
  | Some (lo, hi) ->
    let a = bval asg c xs in
    const_bits_ok asg c w lo;
    let (c1, d, _) = sub_word c xs (const_bits w lo) in
    sub_word_ok asg c xs (const_bits w lo);
    (* (a - lo % 2^w) % 2^w == (a - lo) % 2^w *)
    M.lemma_mod_sub_distr a lo (pow2 w);
    const_bits_ok asg c1 w (S.wrap w (hi - lo));
    M.small_mod (S.wrap w (hi - lo)) (pow2 w);
    let (c2, inside) = ult_word c1 d (const_bits w (S.wrap w (hi - lo))) in
    ult_word_ok asg c1 d (const_bits w (S.wrap w (hi - lo)));
    lnot_ok asg c2 inside;
    ext_trans c c1 c2

(* The range attribute of a call result on one lane: poison outside the range. *)
let srange (r:range) (c:circuit) (x:sscalar) : circuit & sscalar =
  let (c1, bad) = range_viol r c x.bits in
  finish c1 x.poison bad x.bits

let srange_ok (asg:assignment) (r:range) (w:pos) (c:circuit) (x:sscalar)
  : Lemma (requires sc_wf c w x)
          (ensures (let (c', y) = srange r c x in
                    ext c c' /\ sc_wf c' w y /\
                    sc_val asg c' y == S.lift1 (S.range_scalar w r) (sc_val asg c x))) =
  range_viol_ok asg r w c x.bits;
  let (c1, bad) = range_viol r c x.bits in
  ext_wf c c1 x.poison; ext_lval asg c c1 x.poison;
  ext_wfs c c1 x.bits; ext_bval asg c c1 x.bits;
  finish_ok asg c1 w x.poison bad x.bits;
  let (c2, _) = finish c1 x.poison bad x.bits in
  ext_trans c c1 c2

(* ---- cttz ---- *)

let scttz (zero_is_poison:bool) (arg_range res_range:range) (c:circuit) (x:sscalar) : circuit & sscalar =
  let w = length x.bits in
  let (c1, is_zero) = eq_bits c x.bits (zeros w) in
  let (c2, arg_bad) = range_viol arg_range c1 x.bits in
  let (c3, rs) = cttz_bits w c2 x.bits in
  let (c4, res_bad) = range_viol res_range c3 rs in
  let (c5, v1) = mk_or c4 (flag zero_is_poison is_zero) arg_bad in
  let (c6, v2) = mk_or c5 v1 res_bad in
  finish c6 x.poison v2 rs

#push-options "--z3rlimit 60"
let scttz_ok (asg:assignment) (zero_is_poison:bool) (arg_range res_range:range) (w:pos)
             (c:circuit) (x:sscalar)
  : Lemma (requires sc_wf c w x)
          (ensures (let (c', r) = scttz zero_is_poison arg_range res_range c x in
                    ext c c' /\ sc_wf c' w r /\
                    sc_val asg c' r ==
                    S.lift1 (S.cttz_scalar w zero_is_poison arg_range res_range) (sc_val asg c x))) =
  let xs = x.bits in
  let a = bval asg c xs in
  bval_bound asg c xs;
  M.small_mod a (pow2 w);
  zeros_ok asg c w;
  let (c1, is_zero) = eq_bits c xs (zeros w) in
  eq_bits_ok asg c xs (zeros w);
  ext_wfs c c1 xs; ext_bval asg c c1 xs;
  let (c2, arg_bad) = range_viol arg_range c1 xs in
  range_viol_ok asg arg_range w c1 xs;
  ext_trans c c1 c2;
  ext_wfs c c2 xs; ext_bval asg c c2 xs;
  lt_pow2 w;
  let (c3, rs) = cttz_bits w c2 xs in
  cttz_bits_ok asg w c2 xs;
  let (c4, res_bad) = range_viol res_range c3 rs in
  range_viol_ok asg res_range w c3 rs;
  ext_trans c2 c3 c4; ext_trans c1 c2 c4; ext_trans c c1 c4;
  ext_wf c1 c4 is_zero; ext_lval asg c1 c4 is_zero;
  ext_wf c2 c4 arg_bad; ext_lval asg c2 c4 arg_bad;
  let (c5, v1) = mk_or c4 (flag zero_is_poison is_zero) arg_bad in
  mk_or_ok asg c4 (flag zero_is_poison is_zero) arg_bad;
  ext_wf c4 c5 res_bad; ext_lval asg c4 c5 res_bad;
  let (c6, v2) = mk_or c5 v1 res_bad in
  mk_or_ok asg c5 v1 res_bad;
  ext_trans c4 c5 c6; ext_trans c c4 c6; ext_trans c3 c4 c6;
  ext_wf c c6 x.poison; ext_lval asg c c6 x.poison;
  ext_wfs c3 c6 rs; ext_bval asg c3 c6 rs;
  finish_ok asg c6 w x.poison v2 rs;
  let (c7, _) = finish c6 x.poison v2 rs in
  ext_trans c c6 c7
#pop-options

(* ---- select ---- *)

(* The condition is one bit wide. A poison condition poisons the result; an
   unselected poison arm does not. *)
let sselect (c:circuit) (cond x y:sscalar) : circuit & sscalar =
  match cond.bits with
  | [s] ->
    let (c1, rs) = mux_bits c s x.bits y.bits in
    let (c2, p) = mk_mux c1 s x.poison y.poison in
    finish c2 cond.poison p rs
  | _ -> (c, { bits = x.bits; poison = LConst true })

let sselect_ok (asg:assignment) (w:pos) (c:circuit) (cond x y:sscalar)
  : Lemma (requires sc_wf c 1 cond /\ sc_wf c w x /\ sc_wf c w y)
          (ensures (let (c', r) = sselect c cond x y in
                    ext c c' /\ sc_wf c' w r /\
                    sc_val asg c' r ==
                    (match sc_val asg c cond with
                     | None -> None
                     | Some cv -> if cv % 2 = 1 then sc_val asg c x else sc_val asg c y))) =
  match cond.bits with
  | [s] ->
    let (c1, rs) = mux_bits c s x.bits y.bits in
    mux_bits_ok asg c s x.bits y.bits;
    ext_wf c c1 s; ext_lval asg c c1 s;
    ext_sc asg c c1 w x; ext_sc asg c c1 w y;
    let (c2, p) = mk_mux c1 s x.poison y.poison in
    mk_mux_ok asg c1 s x.poison y.poison;
    ext_trans c c1 c2;
    ext_wf c c2 cond.poison; ext_lval asg c c2 cond.poison;
    ext_wfs c1 c2 rs; ext_bval asg c1 c2 rs;
    finish_ok asg c2 w cond.poison p rs;
    let (c3, _) = finish c2 cond.poison p rs in
    ext_trans c c2 c3
