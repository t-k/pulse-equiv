(* Multiplication of words: shift and add over the bits of the second operand.

   mul_word gives the product modulo 2^w. A constant operand costs little: a constant 0 bit makes
   its partial product constant 0, and the adder folds constant inputs away. *)
module PEquiv.Circuit.Mul

open FStar.List.Tot
open PEquiv.Circuit
open PEquiv.Circuit.Word
module S = PEquiv.Sem
module M = FStar.Math.Lemmas

(* Each bit of xs and-ed with l: the word xs when l holds, 0 otherwise. *)
let rec and_bits (c:circuit) (xs:list lit) (l:lit) : Tot (circuit & list lit) (decreases xs) =
  match xs with
  | [] -> (c, [])
  | x :: xt ->
    let (c1, b) = mk_and c x l in
    let (c2, rest) = and_bits c1 xt l in
    (c2, b :: rest)

let rec and_bits_ok (asg:assignment) (c:circuit) (xs:list lit) (l:lit)
  : Lemma (requires wfs c xs /\ wf c l)
          (ensures (let (c', rs) = and_bits c xs l in
                    ext c c' /\ wfs c' rs /\ length rs == length xs /\
                    bval asg c' rs == (if lval asg c l then bval asg c xs else 0)))
          (decreases xs) =
  match xs with
  | [] -> ()
  | x :: xt ->
    let (c1, b) = mk_and c x l in
    mk_and_ok asg c x l;
    ext_wfs c c1 xt; ext_bval asg c c1 xt;
    ext_wf c c1 l; ext_lval asg c c1 l;
    let (c2, rest) = and_bits c1 xt l in
    and_bits_ok asg c1 xt l;
    ext_trans c c1 c2;
    ext_wf c1 c2 b; ext_lval asg c1 c2 b

(* acc + xs * ys modulo 2^w, where w is the length of acc and xs. *)
let rec mul_acc (c:circuit) (acc xs ys:list lit) : Tot (circuit & list lit) (decreases ys) =
  match ys with
  | [] -> (c, acc)
  | y :: yt ->
    let (c1, pp) = and_bits c xs y in
    let (c2, s, _) = add_word c1 acc pp in
    mul_acc c2 s (shl_const 1 xs) yt

let mul_step_arith (p:pos) (a x y0 y':nat)
  : Lemma (((a + x * y0) % p + ((x * 2) % p) * y') % p == (a + x * (y0 + 2 * y')) % p) =
  M.lemma_mod_plus_distr_l (a + x * y0) (((x * 2) % p) * y') p;
  M.lemma_mod_mul_distr_l (x * 2) y' p;
  M.lemma_mod_plus_distr_r (a + x * y0) (((x * 2) % p) * y') p;
  M.lemma_mod_plus_distr_r (a + x * y0) ((x * 2) * y') p;
  M.distributivity_add_right x y0 (2 * y');
  M.paren_mul_right x 2 y'

#push-options "--z3rlimit 40"
let rec mul_acc_ok (asg:assignment) (c:circuit) (acc xs ys:list lit)
  : Lemma (requires wfs c acc /\ wfs c xs /\ wfs c ys /\ length acc == length xs)
          (ensures (let (c', rs) = mul_acc c acc xs ys in
                    ext c c' /\ wfs c' rs /\ length rs == length xs /\
                    bval asg c' rs == (bval asg c acc + bval asg c xs * bval asg c ys) % pow2 (length xs)))
          (decreases ys) =
  let w = length xs in
  match ys with
  | [] -> bval_bound asg c acc; M.small_mod (bval asg c acc) (pow2 w)
  | y :: yt ->
    let a = bval asg c acc in
    let x = bval asg c xs in
    let (c1, pp) = and_bits c xs y in
    and_bits_ok asg c xs y;
    ext_wfs c c1 acc; ext_bval asg c c1 acc;
    ext_wfs c c1 xs; ext_bval asg c c1 xs;
    ext_wfs c c1 yt; ext_bval asg c c1 yt;
    let (c2, s, _) = add_word c1 acc pp in
    add_word_ok asg c1 acc pp;
    ext_wfs c1 c2 xs; ext_bval asg c1 c2 xs;
    ext_wfs c1 c2 yt; ext_bval asg c1 c2 yt;
    shl_const_ok asg c2 1 xs;
    let (c3, rs) = mul_acc c2 s (shl_const 1 xs) yt in
    mul_acc_ok asg c2 s (shl_const 1 xs) yt;
    ext_trans c c1 c2; ext_trans c c2 c3;
    let y0 = b2n (lval asg c y) in
    assert (bval asg c1 pp == x * y0);
    assert (bval asg c ys == y0 + 2 * bval asg c yt);
    mul_step_arith (pow2 w) a x y0 (bval asg c yt)
#pop-options

let mul_word (c:circuit) (xs ys:list lit) : circuit & list lit = mul_acc c (zeros (length xs)) xs ys

let mul_word_ok (asg:assignment) (c:circuit) (xs ys:list lit)
  : Lemma (requires wfs c xs /\ wfs c ys)
          (ensures (let (c', rs) = mul_word c xs ys in
                    ext c c' /\ wfs c' rs /\ length rs == length xs /\
                    bval asg c' rs == (bval asg c xs * bval asg c ys) % pow2 (length xs))) =
  zeros_ok asg c (length xs);
  mul_acc_ok asg c (zeros (length xs)) xs ys

(* Two words of width w multiply to less than 2^(2w). *)
let mul_lt_square (w:nat) (a b:nat)
  : Lemma (requires a < pow2 w /\ b < pow2 w) (ensures a * b < pow2 (w + w)) =
  M.pow2_plus w w;
  M.lemma_mult_le_right b a (pow2 w - 1);
  M.lemma_mult_le_left (pow2 w - 1) b (pow2 w - 1)

(* The exact unsigned product of two words of width w, as a word of width 2w. *)
let mul_wide_u (c:circuit) (xs ys:list lit) : circuit & list lit =
  let w = length xs in
  mul_word c (zext_word (w + w) xs) (zext_word (w + w) ys)

let mul_wide_u_ok (asg:assignment) (c:circuit) (xs ys:list lit)
  : Lemma (requires wfs c xs /\ wfs c ys /\ length xs == length ys)
          (ensures (let (c', rs) = mul_wide_u c xs ys in
                    let w = length xs in
                    ext c c' /\ wfs c' rs /\ length rs == w + w /\
                    bval asg c' rs == bval asg c xs * bval asg c ys)) =
  let w = length xs in
  zext_word_ok asg c (w + w) xs;
  zext_word_ok asg c (w + w) ys;
  mul_word_ok asg c (zext_word (w + w) xs) (zext_word (w + w) ys);
  bval_bound asg c xs; bval_bound asg c ys;
  mul_lt_square w (bval asg c xs) (bval asg c ys);
  M.small_mod (bval asg c xs * bval asg c ys) (pow2 (w + w))
