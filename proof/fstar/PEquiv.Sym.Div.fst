(* Symbolic udiv, sdiv, urem and srem (PEquiv.Sem.div_scalar). The unsigned forms run the
   restoring divider of PEquiv.Circuit.Div on the operands; the signed forms run it on the
   magnitudes and negate the quotient when the signs differ and the remainder when the dividend
   is negative. Besides the result, the builder returns a literal that holds exactly when the
   instruction is defined (the divisor is not poison and not zero, and for the signed forms not
   -1 with a poison or smallest dividend), so a checker that needs the instruction to be defined
   gets neither more nor less than the semantics says. *)
module PEquiv.Sym.Div

open FStar.List.Tot
open PEquiv.Circuit
open PEquiv.Circuit.Word
open PEquiv.Circuit.Arith
open PEquiv.Circuit.Div
open PEquiv.Sym.Scalar
module S = PEquiv.Sem
module M = FStar.Math.Lemmas

(* ---- arithmetic ---- *)

let iabs (x:int) : nat = if x < 0 then - x else x (* tmt:ignore[infix-cmp-boundary] equivalent: - 0 is 0 *)

(* The quotient and remainder of truncating division in terms of those of the magnitudes. *)
#push-options "--z3rlimit 40"
let tdiv_arith (x:int) (y:int{y <> 0})
  : Lemma (let qm = iabs x / iabs y in
           let rm = iabs x % iabs y in
           S.tdiv x y == (if (x < 0) = (y < 0) then qm else - qm) /\
           x - y * S.tdiv x y == (if x < 0 then - rm else rm)) =
  let qm = iabs x / iabs y in
  let rm = iabs x % iabs y in
  M.euclidean_division_definition (iabs x) (iabs y);
  assert (iabs x == qm * iabs y + rm);
  if x < 0 then begin
    if y < 0 then M.neg_mul_left (iabs y) qm
    else M.neg_mul_left qm y
  end else begin
    if y < 0 then M.neg_mul_left (iabs y) qm
    else ()
  end
#pop-options

(* Negation modulo 2^w of a w-bit value. *)
let neg_mod (w:nat) (a:nat)
  : Lemma (requires a < pow2 w) (ensures (0 - a) % pow2 w == (if a = 0 then 0 else pow2 w - a)) =
  if a = 0 then ()
  else begin
    M.lemma_mod_plus (pow2 w - a) (-1) (pow2 w);
    M.small_mod (pow2 w - a) (pow2 w)
  end

(* The magnitude of a pattern read as signed is the pattern or its negation. *)
let smag_arith (w:pos) (a:nat)
  : Lemma (requires a < pow2 w)
          (ensures (let s = S.to_signed w a in
                    iabs s < pow2 w /\
                    iabs s == (if s < 0 then (0 - a) % pow2 w else a))) =
  M.small_mod a (pow2 w);
  M.pow2_double_mult (w - 1);
  neg_mod w a

(* The two signed values the undefined case looks at, as patterns. *)
let special_arith (w:pos) (a:nat)
  : Lemma (requires a < pow2 w)
          (ensures (S.to_signed w a = -1 <==> a == pow2 w - 1) /\
                   (S.to_signed w a = - (pow2 (w - 1)) <==> a == pow2 (w - 1)) /\
                   (S.to_signed w a = 0 <==> a == 0) /\
                   S.wrap w a == a) =
  M.small_mod a (pow2 w);
  M.pow2_double_mult (w - 1)

(* ---- conditional negation ---- *)

let cneg (c:circuit) (s:lit) (xs:list lit) : circuit & list lit =
  let (c1, ng, _) = sub_word c (zeros (length xs)) xs in
  mux_bits c1 s ng xs

let cneg_ok (asg:assignment) (c:circuit) (s:lit) (xs:list lit)
  : Lemma (requires wf c s /\ wfs c xs)
          (ensures (let (c', rs) = cneg c s xs in
                    ext c c' /\ wfs c' rs /\ length rs == length xs /\
                    bval asg c' rs ==
                    (if lval asg c s then (0 - bval asg c xs) % pow2 (length xs) else bval asg c xs))) =
  let w = length xs in
  zeros_ok asg c w;
  sub_word_ok asg c (zeros w) xs;
  let (c1, ng, _) = sub_word c (zeros w) xs in
  ext_wf c c1 s; ext_lval asg c c1 s;
  ext_wfs c c1 xs; ext_bval asg c c1 xs;
  mux_bits_ok asg c1 s ng xs;
  let (c2, _) = mux_bits c1 s ng xs in
  ext_trans c c1 c2

(* The magnitude of xs read as signed. *)
let smag_ok (asg:assignment) (c:circuit) (xs:list lit)
  : Lemma (requires wfs c xs /\ length xs > 0)
          (ensures (let (c', rs) = cneg c (msb xs) xs in
                    ext c c' /\ wfs c' rs /\ length rs == length xs /\
                    bval asg c' rs == iabs (S.to_signed (length xs) (bval asg c xs)))) =
  msb_ok asg c xs;
  cneg_ok asg c (msb xs) xs;
  bval_bound asg c xs;
  smag_arith (length xs) (bval asg c xs)

(* ---- the quotient or remainder, and whether the remainder is zero ---- *)

let div_core (signed rem:bool) (c:circuit) (xs ys:list lit) : circuit & list lit & lit =
  if signed then
    let sx = msb xs in
    let sy = msb ys in
    let (c1, ma) = cneg c sx xs in
    let (c2, mb) = cneg c1 sy ys in
    let (c3, q, r) = udiv_bits c2 ma mb in
    let (c4, rz) = eq_bits c3 r (zeros (length r)) in
    if rem then
      let (c5, rs) = cneg c4 sx r in
      (c5, rs, lnot rz)
    else
      let (c5, sq) = mk_xor c4 sx sy in
      let (c6, qs) = cneg c5 sq q in
      (c6, qs, lnot rz)
  else
    let (c1, q, r) = udiv_bits c xs ys in
    let (c2, rz) = eq_bits c1 r (zeros (length r)) in
    (c2, (if rem then r else q), lnot rz)

(* The operands as the semantics reads them. *)
let opnd (signed:bool) (w:pos) (a:nat) : int = if signed then S.to_signed w a else S.wrap w a

let core_spec (asg:assignment) (signed rem:bool) (w:pos) (c:circuit) (xs ys:list lit)
              (c':circuit) (rs:list lit) (rnz:lit) : prop =
  let x = opnd signed w (bval asg c xs) in
  let y = opnd signed w (bval asg c ys) in
  ext c c' /\ wfs c' rs /\ wf c' rnz /\ length rs == w /\
  (y <> 0 ==>
     (let q = S.tdiv x y in
      let r = x - y * q in
      bval asg c' rs == S.wrap w (if rem then r else q) /\
      lval asg c' rnz == (r <> 0)))

#push-options "--z3rlimit 80 --fuel 1 --ifuel 1"
let div_core_u_ok (asg:assignment) (rem:bool) (w:pos) (c:circuit) (xs ys:list lit)
  : Lemma (requires wfs c xs /\ wfs c ys /\ length xs == w /\ length ys == w)
          (ensures (let (c', rs, rnz) = div_core false rem c xs ys in
                    core_spec asg false rem w c xs ys c' rs rnz)) =
  let a = bval asg c xs in
  let b = bval asg c ys in
  bval_bound asg c xs; bval_bound asg c ys;
  special_arith w a; special_arith w b;
  udiv_bits_ok asg c xs ys;
  let (c1, q, r) = udiv_bits c xs ys in
  zeros_ok asg c1 w;
  eq_bits_ok asg c1 r (zeros w);
  let (c2, rz) = eq_bits c1 r (zeros w) in
  ext_trans c c1 c2;
  ext_wfs c1 c2 q; ext_bval asg c1 c2 q;
  ext_wfs c1 c2 r; ext_bval asg c1 c2 r;
  lnot_ok asg c2 rz;
  if b <> 0 then begin
    udiv_word_ok asg c xs ys;
    tdiv_arith a b;
    bval_bound asg c1 q; bval_bound asg c1 r;
    M.small_mod (bval asg c1 q) (pow2 w);
    M.small_mod (bval asg c1 r) (pow2 w)
  end
#pop-options

#push-options "--z3rlimit 160 --fuel 1 --ifuel 1"
let div_core_s_ok (asg:assignment) (rem:bool) (w:pos) (c:circuit) (xs ys:list lit)
  : Lemma (requires wfs c xs /\ wfs c ys /\ length xs == w /\ length ys == w)
          (ensures (let (c', rs, rnz) = div_core true rem c xs ys in
                    core_spec asg true rem w c xs ys c' rs rnz)) =
  let a = bval asg c xs in
  let b = bval asg c ys in
  let x = S.to_signed w a in
  let y = S.to_signed w b in
  bval_bound asg c xs; bval_bound asg c ys;
  special_arith w b;
  let sx = msb xs in
  let sy = msb ys in
  msb_ok asg c xs; msb_ok asg c ys;
  smag_ok asg c xs;
  let (c1, ma) = cneg c sx xs in
  ext_wfs c c1 ys; ext_bval asg c c1 ys;
  ext_wf c c1 sy; ext_lval asg c c1 sy;
  ext_wf c c1 sx; ext_lval asg c c1 sx;
  smag_ok asg c1 ys;
  let (c2, mb) = cneg c1 sy ys in
  ext_trans c c1 c2;
  ext_wfs c1 c2 ma; ext_bval asg c1 c2 ma;
  ext_wf c1 c2 sx; ext_lval asg c1 c2 sx;
  ext_wf c1 c2 sy; ext_lval asg c1 c2 sy;
  udiv_bits_ok asg c2 ma mb;
  let (c3, q, r) = udiv_bits c2 ma mb in
  ext_trans c c2 c3;
  ext_wf c2 c3 sx; ext_lval asg c2 c3 sx;
  ext_wf c2 c3 sy; ext_lval asg c2 c3 sy;
  zeros_ok asg c3 w;
  eq_bits_ok asg c3 r (zeros w);
  let (c4, rz) = eq_bits c3 r (zeros w) in
  ext_trans c c3 c4;
  ext_wfs c3 c4 q; ext_bval asg c3 c4 q;
  ext_wfs c3 c4 r; ext_bval asg c3 c4 r;
  ext_wf c3 c4 sx; ext_lval asg c3 c4 sx;
  ext_wf c3 c4 sy; ext_lval asg c3 c4 sy;
  lnot_ok asg c4 rz;
  bval_bound asg c3 q; bval_bound asg c3 r;
  if y <> 0 then begin
    udiv_word_ok asg c2 ma mb;
    tdiv_arith x y;
    M.small_mod (bval asg c3 q) (pow2 w);
    M.small_mod (bval asg c3 r) (pow2 w)
  end;
  if rem then begin
    cneg_ok asg c4 sx r;
    let (c5, _) = cneg c4 sx r in
    ext_trans c c4 c5;
    ext_wf c4 c5 rz; ext_lval asg c4 c5 rz;
    lnot_ok asg c5 rz
  end else begin
    mk_xor_ok asg c4 sx sy;
    let (c5, sq) = mk_xor c4 sx sy in
    ext_trans c c4 c5;
    ext_wfs c4 c5 q; ext_bval asg c4 c5 q;
    cneg_ok asg c5 sq q;
    let (c6, _) = cneg c5 sq q in
    ext_trans c c5 c6;
    ext_trans c4 c5 c6;
    ext_wf c4 c6 rz; ext_lval asg c4 c6 rz;
    lnot_ok asg c6 rz
  end
#pop-options

let div_core_ok (asg:assignment) (signed rem:bool) (w:pos) (c:circuit) (xs ys:list lit)
  : Lemma (requires wfs c xs /\ wfs c ys /\ length xs == w /\ length ys == w)
          (ensures (let (c', rs, rnz) = div_core signed rem c xs ys in
                    core_spec asg signed rem w c xs ys c' rs rnz)) =
  if signed then div_core_s_ok asg rem w c xs ys else div_core_u_ok asg rem w c xs ys

(* ---- undefined behaviour ---- *)

(* Holds exactly when the instruction is undefined. *)
let undef (signed:bool) (c:circuit) (x y:sscalar) : circuit & lit =
  let w = length x.bits in
  let (c1, yz) = eq_bits c y.bits (zeros w) in
  let (c2, bad) = mk_or c1 y.poison yz in
  if signed then
    let (c3, ym1) = eq_bits c2 y.bits (copies w (LConst true)) in
    let (c4, xmin) = eq_bits c3 x.bits (smin_bits w) in
    let (c5, xbad) = mk_or c4 x.poison xmin in
    let (c6, ovf) = mk_and c5 ym1 xbad in
    mk_or c6 bad ovf
  else (c2, bad)

#push-options "--z3rlimit 80 --fuel 1 --ifuel 1"
let undef_ok (asg:assignment) (signed:bool) (w:pos) (c:circuit) (x y:sscalar)
  : Lemma (requires sc_wf c w x /\ sc_wf c w y)
          (ensures (let (c', u) = undef signed c x y in
                    let a = bval asg c x.bits in
                    let b = bval asg c y.bits in
                    ext c c' /\ wf c' u /\
                    lval asg c' u ==
                    (lval asg c y.poison || b = 0 ||
                     (signed && b = pow2 w - 1 && (lval asg c x.poison || a = pow2 (w - 1)))))) =
  zeros_ok asg c w;
  eq_bits_ok asg c y.bits (zeros w);
  let (c1, yz) = eq_bits c y.bits (zeros w) in
  ext_wf c c1 y.poison; ext_lval asg c c1 y.poison;
  mk_or_ok asg c1 y.poison yz;
  let (c2, bad) = mk_or c1 y.poison yz in
  ext_trans c c1 c2;
  if signed then begin
    ext_wfs c c2 y.bits; ext_bval asg c c2 y.bits;
    ext_wfs c c2 x.bits; ext_bval asg c c2 x.bits;
    ext_wf c c2 x.poison; ext_lval asg c c2 x.poison;
    copies_ok asg c2 w (LConst true);
    eq_bits_ok asg c2 y.bits (copies w (LConst true));
    let (c3, ym1) = eq_bits c2 y.bits (copies w (LConst true)) in
    ext_trans c c2 c3;
    ext_wfs c2 c3 x.bits; ext_bval asg c2 c3 x.bits;
    ext_wf c2 c3 x.poison; ext_lval asg c2 c3 x.poison;
    limits_ok asg c3 w;
    eq_bits_ok asg c3 x.bits (smin_bits w);
    let (c4, xmin) = eq_bits c3 x.bits (smin_bits w) in
    ext_trans c c3 c4;
    ext_wf c2 c3 bad; ext_lval asg c2 c3 bad;
    ext_wf c3 c4 bad; ext_lval asg c3 c4 bad;
    ext_wf c3 c4 ym1; ext_lval asg c3 c4 ym1;
    ext_wf c3 c4 x.poison; ext_lval asg c3 c4 x.poison;
    mk_or_ok asg c4 x.poison xmin;
    let (c5, xbad) = mk_or c4 x.poison xmin in
    ext_trans c c4 c5;
    ext_wf c4 c5 ym1; ext_lval asg c4 c5 ym1;
    ext_wf c4 c5 bad; ext_lval asg c4 c5 bad;
    mk_and_ok asg c5 ym1 xbad;
    let (c6, ovf) = mk_and c5 ym1 xbad in
    ext_trans c c5 c6;
    ext_wf c5 c6 bad; ext_lval asg c5 c6 bad;
    mk_or_ok asg c6 bad ovf;
    let (c7, _) = mk_or c6 bad ovf in
    ext_trans c c6 c7
  end
#pop-options

(* ---- the instruction ---- *)

let sdiv (signed rem exact:bool) (c:circuit) (x y:sscalar) : circuit & sscalar & lit =
  let (c1, u) = undef signed c x y in
  let (c2, rs, rnz) = div_core signed rem c1 x.bits y.bits in
  let (c3, r) = finish c2 x.poison (flag (exact && not rem) rnz) rs in
  (c3, r, lnot u)

(* The semantics of one lane, given whether it is defined and what it computes. *)
let div_cases (signed rem exact:bool) (w:pos) (av bv:nat) (xp yp:bool)
  : Lemma (requires av < pow2 w /\ bv < pow2 w)
          (ensures (let x = opnd signed w av in
                    let y = opnd signed w bv in
                    let undefined = yp || bv = 0 ||
                                    (signed && bv = pow2 w - 1 && (xp || av = pow2 (w - 1))) in
                    S.div_scalar signed rem exact w (if xp then None else Some av) (if yp then None else Some bv) ==
                    (if undefined then S.Bad S.EUB
                     else if xp then S.Ok None
                     else
                       (let q = S.tdiv x y in
                        let r = x - y * q in
                        if rem then S.Ok (Some (S.wrap w r))
                        else if exact && r <> 0 then S.Ok None
                        else S.Ok (Some (S.wrap w q)))))) =
  special_arith w av; special_arith w bv

#push-options "--z3rlimit 80 --fuel 1 --ifuel 1"
let sdiv_ok (asg:assignment) (signed rem exact:bool) (w:pos) (c:circuit) (x y:sscalar)
  : Lemma (requires sc_wf c w x /\ sc_wf c w y)
          (ensures (let (c', r, g) = sdiv signed rem exact c x y in
                    ext c c' /\ sc_wf c' w r /\ wf c' g /\
                    S.div_scalar signed rem exact w (sc_val asg c x) (sc_val asg c y) ==
                    (if lval asg c' g then S.Ok (sc_val asg c' r) else S.Bad S.EUB))) =
  let a = bval asg c x.bits in
  let b = bval asg c y.bits in
  bval_bound asg c x.bits; bval_bound asg c y.bits;
  undef_ok asg signed w c x y;
  let (c1, u) = undef signed c x y in
  ext_wfs c c1 x.bits; ext_bval asg c c1 x.bits;
  ext_wfs c c1 y.bits; ext_bval asg c c1 y.bits;
  ext_wf c c1 x.poison; ext_lval asg c c1 x.poison;
  div_core_ok asg signed rem w c1 x.bits y.bits;
  let (c2, rs, rnz) = div_core signed rem c1 x.bits y.bits in
  ext_trans c c1 c2;
  ext_wf c1 c2 x.poison; ext_lval asg c1 c2 x.poison;
  ext_wf c1 c2 u; ext_lval asg c1 c2 u;
  finish_ok asg c2 w x.poison (flag (exact && not rem) rnz) rs;
  let (c3, _) = finish c2 x.poison (flag (exact && not rem) rnz) rs in
  ext_trans c c2 c3;
  ext_wf c2 c3 u; ext_lval asg c2 c3 u;
  lnot_ok asg c3 u;
  special_arith w a; special_arith w b;
  div_cases signed rem exact w a b (lval asg c x.poison) (lval asg c y.poison)
#pop-options
