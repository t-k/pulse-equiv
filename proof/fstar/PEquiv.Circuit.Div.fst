(* Unsigned division by restoring: the dividend's bits enter from the most significant end, and
   each step subtracts the divisor from twice the remainder plus the next bit when the divisor
   fits. The recursion runs on the dividend least significant bit first, so the step for a bit
   comes after the steps for all the bits above it, and the induction is the schoolbook one:
   x = 2 x' + bit, x' = q' b + r'. Each step costs one subtraction and one selection of the
   divisor's width plus one. *)
module PEquiv.Circuit.Div

open FStar.List.Tot
open PEquiv.Circuit
open PEquiv.Circuit.Word
module S = PEquiv.Sem
module M = FStar.Math.Lemmas

(* Quotient (as many bits as the dividend) and remainder (as many bits as the divisor). *)
let rec udiv_bits (c:circuit) (xs ys:list lit) : Tot (circuit & list lit & list lit) (decreases xs) =
  match xs with
  | [] -> (c, [], zeros (length ys))
  | x :: xt ->
    let (c1, q, r) = udiv_bits c xt ys in
    let t = x :: r in
    let (c2, d, ge) = sub_word c1 t (ys @ zeros 1) in
    let (c3, r') = mux_bits c2 ge (S.take (length ys) d) (S.take (length ys) t) in
    (c3, ge :: q, r')

(* One step in numbers: with r < b, t = bit + 2 r, the selected remainder is t - b when t >= b
   and t otherwise; it is below b, and the dividend's value splits accordingly. *)
let udiv_step_arith (w:nat) (b x' q r bit t r':nat) (ge:bool)
  : Lemma (requires b > 0 /\ b < pow2 w /\ r < b /\ x' == q * b + r /\ t == bit + 2 * r /\ bit <= 1 /\
                    ge == (t >= b) /\
                    r' == (if ge then ((t - b) % pow2 (w + 1)) % pow2 w else t % pow2 w))
          (ensures r' < b /\ bit + 2 * x' == (b2n ge + 2 * q) * b + r') =
  if ge then begin
    M.pow2_lt_compat (w + 1) w;
    M.small_mod (t - b) (pow2 (w + 1));
    M.small_mod (t - b) (pow2 w)
  end else
    M.small_mod t (pow2 w)

#push-options "--z3rlimit 80 --fuel 1 --ifuel 1"
let rec udiv_bits_ok (asg:assignment) (c:circuit) (xs ys:list lit)
  : Lemma (requires wfs c xs /\ wfs c ys)
          (ensures (let (c', q, r) = udiv_bits c xs ys in
                    ext c c' /\ wfs c' q /\ wfs c' r /\ length q == length xs /\ length r == length ys /\
                    (bval asg c ys > 0 ==>
                       bval asg c' r < bval asg c ys /\
                       bval asg c xs == bval asg c' q * bval asg c ys + bval asg c' r)))
          (decreases xs) =
  match xs with
  | [] -> zeros_ok asg c (length ys)
  | x :: xt ->
    let w = length ys in
    let (c1, q, r) = udiv_bits c xt ys in
    udiv_bits_ok asg c xt ys;
    ext_wf c c1 x; ext_lval asg c c1 x;
    ext_wfs c c1 ys; ext_bval asg c c1 ys;
    let t = x :: r in
    let ys0 = ys @ zeros 1 in
    zeros_ok asg c1 1;
    wfs_append c1 ys (zeros 1);
    bval_append asg c1 ys (zeros 1);
    append_length ys (zeros 1);
    sub_word_ok asg c1 t ys0;
    let (c2, d, ge) = sub_word c1 t ys0 in
    ext_wfs c1 c2 t; ext_bval asg c1 c2 t;
    split_ok asg c2 w d;
    split_ok asg c2 w t;
    take_drop w d; take_drop w t;
    mux_bits_ok asg c2 ge (S.take w d) (S.take w t);
    let (c3, r') = mux_bits c2 ge (S.take w d) (S.take w t) in
    ext_trans c c1 c2; ext_trans c c2 c3;
    ext_wf c2 c3 ge; ext_lval asg c2 c3 ge;
    ext_trans c1 c2 c3;
    ext_wfs c1 c3 q; ext_bval asg c1 c3 q;
    let b = bval asg c ys in
    if b > 0 then begin
      bval_bound asg c ys;
      udiv_step_arith w b (bval asg c xt) (bval asg c1 q) (bval asg c1 r) (b2n (lval asg c x))
        (bval asg c1 t) (bval asg c3 r') (lval asg c2 ge)
    end
#pop-options

(* The quotient and remainder of naturals, as the semantics computes them for unsigned operands
   (PEquiv.Sem.tdiv on nonnegative numbers is the quotient). *)
let udiv_word_ok (asg:assignment) (c:circuit) (xs ys:list lit)
  : Lemma (requires wfs c xs /\ wfs c ys /\ bval asg c ys > 0)
          (ensures (let (c', q, r) = udiv_bits c xs ys in
                    let a = bval asg c xs in
                    let b = bval asg c ys in
                    ext c c' /\ wfs c' q /\ wfs c' r /\ length q == length xs /\ length r == length ys /\
                    bval asg c' q == a / b /\ bval asg c' r == a % b)) =
  udiv_bits_ok asg c xs ys;
  let (c', q, r) = udiv_bits c xs ys in
  let a = bval asg c xs in
  let b = bval asg c ys in
  M.lemma_div_plus (bval asg c' r) (bval asg c' q) b;
  M.small_div (bval asg c' r) b;
  M.lemma_mod_plus (bval asg c' r) (bval asg c' q) b;
  M.small_mod (bval asg c' r) b
