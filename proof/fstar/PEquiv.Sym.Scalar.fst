(* Symbolic scalars: a word of literals plus one poison literal, and the binary
   operators of PEquiv.Sem on them. Each operator is proved to compute, under
   every assignment, exactly what PEquiv.Sem.bin_scalar computes.

   An operator or flag that has no circuit yet returns None. The checker then
   refuses the function; it never guesses. *)
module PEquiv.Sym.Scalar

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Circuit.Word
open PEquiv.Circuit.Arith
open PEquiv.Circuit.Shift
open PEquiv.Circuit.Mul
module S = PEquiv.Sem
module M = FStar.Math.Lemmas

type sscalar = { bits : list lit; poison : lit }

let sc_wf (c:circuit) (w:nat) (x:sscalar) : bool =
  wfs c x.bits && wf c x.poison && length x.bits = w

let sc_val (asg:assignment) (c:circuit) (x:sscalar) : S.sval =
  if lval asg c x.poison then None else Some (bval asg c x.bits)

let ext_sc (asg:assignment) (c c':circuit) (w:nat) (x:sscalar)
  : Lemma (requires ext c c' /\ sc_wf c w x)
          (ensures sc_wf c' w x /\ sc_val asg c' x == sc_val asg c x) =
  ext_wfs c c' x.bits; ext_bval asg c c' x.bits;
  ext_wf c c' x.poison; ext_lval asg c c' x.poison

(* ---- constants ---- *)

let rec const_bits (w:nat) (n:nat) : Tot (list lit) (decreases w) =
  if w = 0 then [] else LConst (n % 2 = 1) :: const_bits (w - 1) (n / 2)

let mod_double (p:pos) (n:nat) : Lemma (n % (2 * p) == n % 2 + 2 * ((n / 2) % p)) =
  let q = n / 2 in
  M.euclidean_division_definition q p;
  M.paren_mul_right 2 p (q / p);
  M.lemma_mod_plus (n % 2 + 2 * (q % p)) (q / p) (2 * p);
  M.small_mod (n % 2 + 2 * (q % p)) (2 * p)

let rec const_bits_ok (asg:assignment) (c:circuit) (w:nat) (n:nat)
  : Lemma (ensures wfs c (const_bits w n) /\ length (const_bits w n) == w /\
                   bval asg c (const_bits w n) == n % pow2 w)
          (decreases w) =
  if w = 0 then ()
  else begin
    const_bits_ok asg c (w - 1) (n / 2);
    M.pow2_double_mult (w - 1);
    mod_double (pow2 (w - 1)) n
  end

(* ---- shared pieces ---- *)

(* A violation literal that only counts when its flag is present. *)
let flag (present:bool) (l:lit) : lit = if present then l else LConst false

let finish (c:circuit) (pin viol:lit) (rs:list lit) : circuit & sscalar =
  let (c', p) = mk_or c pin viol in
  (c', { bits = rs; poison = p })

let finish_ok (asg:assignment) (c:circuit) (w:nat) (pin viol:lit) (rs:list lit)
  : Lemma (requires wf c pin /\ wf c viol /\ wfs c rs /\ length rs == w)
          (ensures (let (c', r) = finish c pin viol rs in
                    ext c c' /\ sc_wf c' w r /\
                    sc_val asg c' r ==
                    (if lval asg c pin || lval asg c viol then None else Some (bval asg c rs)))) =
  mk_or_ok asg c pin viol;
  let (c', _) = mk_or c pin viol in
  ext_wfs c c' rs; ext_bval asg c c' rs

let rec bitwise_ext (f g:bool -> bool -> bool) (w:nat) (a b:nat)
  : Lemma (requires forall x y. f x y == g x y)
          (ensures S.bitwise f w a b == S.bitwise g w a b) (decreases w) =
  if w = 0 then () else bitwise_ext f g (w - 1) (a / 2) (b / 2)

(* What each operator must establish: given the incoming poison `pin`, the
   result is poison when pin holds, and otherwise is bin_scalar of the values. *)
let op_spec (asg:assignment) (op:binop) (fl:flags) (w:pos) (c:circuit) (pin:lit) (xs ys:list lit)
            (out:circuit & sscalar) : prop =
  let (c', r) = out in
  ext c c' /\ sc_wf c' w r /\
  sc_val asg c' r ==
  (if lval asg c pin then None else S.bin_scalar op fl w (bval asg c xs) (bval asg c ys))

(* ---- add, sub ---- *)

let sbin_add (fl:flags) (c:circuit) (pin:lit) (xs ys:list lit) : circuit & sscalar =
  let (c1, rs, uov, sov) = add_flags c xs ys in
  let (c2, viol) = mk_or c1 (flag fl.nuw uov) (flag fl.nsw sov) in
  finish c2 pin viol rs

let sbin_add_ok (asg:assignment) (fl:flags) (w:pos) (c:circuit) (pin:lit) (xs ys:list lit)
  : Lemma (requires wf c pin /\ wfs c xs /\ wfs c ys /\ length xs == w /\ length ys == w)
          (ensures op_spec asg Add fl w c pin xs ys (sbin_add fl c pin xs ys)) =
  let (c1, rs, uov, sov) = add_flags c xs ys in
  add_flags_ok asg c xs ys;
  let (c2, viol) = mk_or c1 (flag fl.nuw uov) (flag fl.nsw sov) in
  mk_or_ok asg c1 (flag fl.nuw uov) (flag fl.nsw sov);
  ext_trans c c1 c2;
  ext_wf c c2 pin; ext_lval asg c c2 pin;
  ext_wfs c1 c2 rs; ext_bval asg c1 c2 rs;
  finish_ok asg c2 w pin viol rs;
  let (c3, _) = finish c2 pin viol rs in
  ext_trans c c2 c3

let sbin_sub (fl:flags) (c:circuit) (pin:lit) (xs ys:list lit) : circuit & sscalar =
  let (c1, rs, uov, sov) = sub_flags c xs ys in
  let (c2, viol) = mk_or c1 (flag fl.nuw uov) (flag fl.nsw sov) in
  finish c2 pin viol rs

let sbin_sub_ok (asg:assignment) (fl:flags) (w:pos) (c:circuit) (pin:lit) (xs ys:list lit)
  : Lemma (requires wf c pin /\ wfs c xs /\ wfs c ys /\ length xs == w /\ length ys == w)
          (ensures op_spec asg Sub fl w c pin xs ys (sbin_sub fl c pin xs ys)) =
  let (c1, rs, uov, sov) = sub_flags c xs ys in
  sub_flags_ok asg c xs ys;
  let (c2, viol) = mk_or c1 (flag fl.nuw uov) (flag fl.nsw sov) in
  mk_or_ok asg c1 (flag fl.nuw uov) (flag fl.nsw sov);
  ext_trans c c1 c2;
  ext_wf c c2 pin; ext_lval asg c c2 pin;
  ext_wfs c1 c2 rs; ext_bval asg c1 c2 rs;
  finish_ok asg c2 w pin viol rs;
  let (c3, _) = finish c2 pin viol rs in
  ext_trans c c2 c3

(* ---- and, or, xor ---- *)

let sbin_and (c:circuit) (pin:lit) (xs ys:list lit) : circuit & sscalar =
  let (c1, rs) = bop_bits BAnd c xs ys in
  finish c1 pin (LConst false) rs

let sbin_and_ok (asg:assignment) (fl:flags) (w:pos) (c:circuit) (pin:lit) (xs ys:list lit)
  : Lemma (requires wf c pin /\ wfs c xs /\ wfs c ys /\ length xs == w /\ length ys == w)
          (ensures op_spec asg And fl w c pin xs ys (sbin_and c pin xs ys)) =
  let (c1, rs) = bop_bits BAnd c xs ys in
  bop_bits_ok asg BAnd c xs ys;
  bitwise_ext (bop_fn BAnd) (fun x y -> x && y) w (bval asg c xs) (bval asg c ys);
  ext_wf c c1 pin; ext_lval asg c c1 pin;
  finish_ok asg c1 w pin (LConst false) rs;
  let (c2, _) = finish c1 pin (LConst false) rs in
  ext_trans c c1 c2

let sbin_xor (c:circuit) (pin:lit) (xs ys:list lit) : circuit & sscalar =
  let (c1, rs) = bop_bits BXor c xs ys in
  finish c1 pin (LConst false) rs

let sbin_xor_ok (asg:assignment) (fl:flags) (w:pos) (c:circuit) (pin:lit) (xs ys:list lit)
  : Lemma (requires wf c pin /\ wfs c xs /\ wfs c ys /\ length xs == w /\ length ys == w)
          (ensures op_spec asg Xor fl w c pin xs ys (sbin_xor c pin xs ys)) =
  let (c1, rs) = bop_bits BXor c xs ys in
  bop_bits_ok asg BXor c xs ys;
  bitwise_ext (bop_fn BXor) (fun x y -> x <> y) w (bval asg c xs) (bval asg c ys);
  ext_wf c c1 pin; ext_lval asg c c1 pin;
  finish_ok asg c1 w pin (LConst false) rs;
  let (c2, _) = finish c1 pin (LConst false) rs in
  ext_trans c c1 c2

(* `or disjoint` is poison when the operands share a set bit. *)
let sbin_or (fl:flags) (c:circuit) (pin:lit) (xs ys:list lit) : circuit & sscalar =
  let (c1, rs) = bop_bits BOr c xs ys in
  let (c2, common) = bop_bits BAnd c1 xs ys in
  let (c3, none) = eq_bits c2 common (zeros (length xs)) in
  finish c3 pin (flag fl.disjoint (lnot none)) rs

let sbin_or_ok (asg:assignment) (fl:flags) (w:pos) (c:circuit) (pin:lit) (xs ys:list lit)
  : Lemma (requires wf c pin /\ wfs c xs /\ wfs c ys /\ length xs == w /\ length ys == w)
          (ensures op_spec asg Or fl w c pin xs ys (sbin_or fl c pin xs ys)) =
  let a = bval asg c xs in
  let b = bval asg c ys in
  let (c1, rs) = bop_bits BOr c xs ys in
  bop_bits_ok asg BOr c xs ys;
  bitwise_ext (bop_fn BOr) (fun x y -> x || y) w a b;
  ext_wfs c c1 xs; ext_wfs c c1 ys; ext_bval asg c c1 xs; ext_bval asg c c1 ys;
  let (c2, common) = bop_bits BAnd c1 xs ys in
  bop_bits_ok asg BAnd c1 xs ys;
  bitwise_ext (bop_fn BAnd) (fun x y -> x && y) w a b;
  zeros_ok asg c2 w;
  let (c3, none) = eq_bits c2 common (zeros w) in
  eq_bits_ok asg c2 common (zeros w);
  lnot_ok asg c3 none;
  ext_trans c c1 c2; ext_trans c c2 c3; ext_trans c1 c2 c3;
  ext_wf c c3 pin; ext_lval asg c c3 pin;
  ext_wfs c1 c3 rs; ext_bval asg c1 c3 rs;
  finish_ok asg c3 w pin (flag fl.disjoint (lnot none)) rs;
  let (c4, _) = finish c3 pin (flag fl.disjoint (lnot none)) rs in
  ext_trans c c3 c4

(* ---- shifts: poison when the amount is not below the width ---- *)

let sbin_lshr (c:circuit) (pin:lit) (xs ys:list lit) : circuit & sscalar =
  let w = length xs in
  let (c1, small) = ult_word c ys (const_bits w w) in
  let (c2, rs) = lshr_var c1 xs ys 0 in
  finish c2 pin (lnot small) rs

let sbin_lshr_ok (asg:assignment) (fl:flags) (w:pos) (c:circuit) (pin:lit) (xs ys:list lit)
  : Lemma (requires wf c pin /\ wfs c xs /\ wfs c ys /\ length xs == w /\ length ys == w /\ not fl.exact)
          (ensures op_spec asg LShr fl w c pin xs ys (sbin_lshr c pin xs ys)) =
  let a = bval asg c xs in
  const_bits_ok asg c w w;
  lt_pow2 w;
  M.small_mod w (pow2 w);
  let (c1, small) = ult_word c ys (const_bits w w) in
  ult_word_ok asg c ys (const_bits w w);
  ext_wfs c c1 xs; ext_wfs c c1 ys; ext_bval asg c c1 xs; ext_bval asg c c1 ys;
  let (c2, rs) = lshr_var c1 xs ys 0 in
  lshr_var_ok asg c1 xs ys 0;
  assert_norm (pow2 0 == 1);
  ext_trans c c1 c2;
  ext_wf c c2 pin; ext_lval asg c c2 pin;
  ext_wf c1 c2 small; ext_lval asg c1 c2 small;
  lnot_ok asg c2 small;
  bval_bound asg c xs;
  M.small_mod a (pow2 w);
  finish_ok asg c2 w pin (lnot small) rs;
  let (c3, _) = finish c2 pin (lnot small) rs in
  ext_trans c c2 c3

let sbin_shl (c:circuit) (pin:lit) (xs ys:list lit) : circuit & sscalar =
  let w = length xs in
  let (c1, small) = ult_word c ys (const_bits w w) in
  let (c2, rs) = shl_var c1 xs ys 0 in
  finish c2 pin (lnot small) rs

let sbin_shl_ok (asg:assignment) (fl:flags) (w:pos) (c:circuit) (pin:lit) (xs ys:list lit)
  : Lemma (requires wf c pin /\ wfs c xs /\ wfs c ys /\ length xs == w /\ length ys == w /\
                    not fl.nuw /\ not fl.nsw)
          (ensures op_spec asg Shl fl w c pin xs ys (sbin_shl c pin xs ys)) =
  const_bits_ok asg c w w;
  lt_pow2 w;
  M.small_mod w (pow2 w);
  let (c1, small) = ult_word c ys (const_bits w w) in
  ult_word_ok asg c ys (const_bits w w);
  ext_wfs c c1 xs; ext_wfs c c1 ys; ext_bval asg c c1 xs; ext_bval asg c c1 ys;
  let (c2, rs) = shl_var c1 xs ys 0 in
  shl_var_ok asg c1 xs ys 0;
  assert_norm (pow2 0 == 1);
  ext_trans c c1 c2;
  ext_wf c c2 pin; ext_lval asg c c2 pin;
  ext_wf c1 c2 small; ext_lval asg c1 c2 small;
  lnot_ok asg c2 small;
  finish_ok asg c2 w pin (lnot small) rs;
  let (c3, _) = finish c2 pin (lnot small) rs in
  ext_trans c c2 c3

(* ---- the dispatcher ---- *)

(* ---- ashr: shift the complement when the sign bit is set ---- *)

let neg_div (n:nat) (d:pos) : Lemma ((- n - 1) / d == - (n / d) - 1) =
  let q = n / d in
  let r = n % d in
  M.euclidean_division_definition n d;
  M.distributivity_add_left (- q - 1) 0 d;
  assert ((- q - 1) * d == - (q * d) - d);
  assert (- n - 1 == (d - 1 - r) + (- q - 1) * d);
  M.lemma_div_plus (d - 1 - r) (- q - 1) d;
  M.small_div (d - 1 - r) d

(* The arithmetic shift as the circuit computes it: through the complement when the sign bit is
   set. Kept apart from sbin_ashr_ok, whose query timed out when the context grew. *)
let ashr_arith (w:pos) (a:nat) (d:pos)
  : Lemma (requires a < pow2 w)
          (ensures S.wrap w (S.to_signed w a / d) ==
                   (if a >= pow2 (w - 1) then pow2 w - 1 - (pow2 w - 1 - a) / d else a / d)) =
  let sa = S.to_signed w a in
  M.small_mod a (pow2 w);
  if a >= pow2 (w - 1) then begin
    let n = pow2 w - 1 - a in
    assert (sa == - n - 1);
    neg_div n d;
    M.lemma_div_le n (pow2 w - 1) d;
    M.small_div 0 d;
    assert (n / d >= 0 /\ n / d < pow2 w);
    M.lemma_mod_plus (pow2 w - 1 - n / d) (- 1) (pow2 w);
    M.small_mod (pow2 w - 1 - n / d) (pow2 w)
  end else begin
    assert (sa == a);
    M.lemma_div_le a (pow2 w - 1) d;
    M.small_mod (a / d) (pow2 w)
  end

let sbin_ashr (c:circuit) (pin:lit) (xs ys:list lit) : circuit & sscalar =
  let w = length xs in
  let (c1, small) = ult_word c ys (const_bits w w) in
  let m = msb xs in
  let (c2, fx) = mux_bits c1 m (not_bits xs) xs in
  let (c3, sh) = lshr_var c2 fx ys 0 in
  let (c4, rs) = mux_bits c3 m (not_bits sh) sh in
  finish c4 pin (lnot small) rs

#push-options "--z3rlimit 120"
let sbin_ashr_ok (asg:assignment) (fl:flags) (w:pos) (c:circuit) (pin:lit) (xs ys:list lit)
  : Lemma (requires wf c pin /\ wfs c xs /\ wfs c ys /\ length xs == w /\ length ys == w /\ not fl.exact)
          (ensures op_spec asg AShr fl w c pin xs ys (sbin_ashr c pin xs ys)) =
  let a = bval asg c xs in
  let b = bval asg c ys in
  const_bits_ok asg c w w;
  lt_pow2 w;
  M.small_mod w (pow2 w);
  let (c1, small) = ult_word c ys (const_bits w w) in
  ult_word_ok asg c ys (const_bits w w);
  ext_wfs c c1 xs; ext_wfs c c1 ys; ext_bval asg c c1 xs; ext_bval asg c c1 ys;
  let m = msb xs in
  msb_ok asg c1 xs;
  not_bits_ok asg c1 xs;
  let (c2, fx) = mux_bits c1 m (not_bits xs) xs in
  mux_bits_ok asg c1 m (not_bits xs) xs;
  ext_wfs c1 c2 ys; ext_bval asg c1 c2 ys;
  let (c3, sh) = lshr_var c2 fx ys 0 in
  lshr_var_ok asg c2 fx ys 0;
  assert_norm (pow2 0 == 1);
  ext_trans c1 c2 c3;
  ext_wf c1 c3 m; ext_lval asg c1 c3 m;
  not_bits_ok asg c3 sh;
  let (c4, rs) = mux_bits c3 m (not_bits sh) sh in
  mux_bits_ok asg c3 m (not_bits sh) sh;
  ext_trans c c1 c3; ext_trans c c3 c4; ext_trans c1 c3 c4;
  ext_wf c c4 pin; ext_lval asg c c4 pin;
  ext_wf c1 c4 small; ext_lval asg c1 c4 small;
  lnot_ok asg c4 small;
  bval_bound asg c xs;
  ashr_arith w a (pow2 b);
  let neg = a >= pow2 (w - 1) in
  assert (lval asg c1 m == neg);
  assert (bval asg c2 fx == (if neg then pow2 w - 1 - a else a));
  assert (bval asg c3 sh == bval asg c2 fx / pow2 b);
  assert (bval asg c4 rs == (if neg then pow2 w - 1 - bval asg c3 sh else bval asg c3 sh));
  assert (lval asg c4 small == (b < w));
  finish_ok asg c4 w pin (lnot small) rs;
  let (c5, _) = finish c4 pin (lnot small) rs in
  ext_trans c c4 c5
#pop-options

(* ---- shl nuw / nsw: shifting the result back must give the operand ---- *)

(* nuw: the logical shift back loses nothing exactly when no set bit was shifted out. *)
let shl_nuw_arith (w:pos) (a b:nat)
  : Lemma (requires a < pow2 w /\ b < w)
          (ensures (((a * pow2 b) % pow2 w) / pow2 b == a) <==> a * pow2 b < pow2 w) =
  let p = pow2 (w - b) in
  M.pow2_multiplication_modulo_lemma_2 a w b;
  M.cancel_mul_div (a % p) (pow2 b);
  M.pow2_plus (w - b) b;
  if a < p then begin
    M.small_mod a p;
    M.lemma_mult_lt_right (pow2 b) a p
  end else
    M.lemma_mult_le_right (pow2 b) p a

(* nsw: the same with the arithmetic shift and the signed product. *)
let pow2_half (w:pos) : Lemma (pow2 w == 2 * pow2 (w - 1)) = M.pow2_double_mult (w - 1)

(* Two values in the signed range with the same residue are equal. *)
let srange_inj (w:pos) (x y:int)
  : Lemma (requires S.in_srange w x /\ S.in_srange w y /\ x % pow2 w == y % pow2 w)
          (ensures x == y) =
  let p = pow2 w in
  pow2_half w;
  M.euclidean_division_definition x p;
  M.euclidean_division_definition y p;
  let k = x / p - y / p in
  assert (x - y == k * p);
  if k >= 1 then M.lemma_mult_le_right p 1 k
  else if k <= -1 then M.lemma_mult_le_right p k (-1)

let to_signed_ok (w:pos) (x:nat)
  : Lemma (S.in_srange w (S.to_signed w x) /\ S.to_signed w x % pow2 w == x % pow2 w) =
  pow2_half w;
  let p = pow2 w in
  let m = x % p in
  M.lemma_mod_lt x p;
  if m >= pow2 (w - 1) then begin
    M.lemma_mod_plus m (-1) p;
    M.small_mod m p;
    M.lemma_mod_mod m x p
  end else begin
    M.small_mod m p;
    M.lemma_mod_mod m x p
  end

(* Shifting a value back arithmetically gives it again exactly when the signed product
   a * 2^b fits: the condition of shl nsw. *)
#push-options "--z3rlimit 80"
let shl_nsw_arith (w:pos) (a b:nat)
  : Lemma (requires a < pow2 w /\ b < w)
          (ensures (S.wrap w (S.to_signed w ((a * pow2 b) % pow2 w) / pow2 b) == a) <==>
                   S.in_srange w (S.to_signed w a * pow2 b)) =
  let p = pow2 w in
  let d = pow2 b in
  let h = pow2 (w - 1) in
  let sa = S.to_signed w a in
  let r = (a * d) % p in
  let s = S.to_signed w r in
  let q = s / d in
  pow2_half w;
  to_signed_ok w a;
  to_signed_ok w r;
  M.small_mod a p;
  M.lemma_mod_lt (a * d) p;
  M.small_mod r p;
  (* sa * d and a * d have the same residue: a = sa + k p *)
  M.lemma_mod_mul_distr_l a d p;
  M.lemma_mod_mul_distr_l sa d p;
  assert ((sa * d) % p == r);
  (* the bounds of q: -2^(w-1-b) <= q < 2^(w-1-b) <= 2^(w-1) *)
  M.pow2_plus (w - 1 - b) b;
  let e = pow2 (w - 1 - b) in
  assert (h == e * d);
  M.pow2_le_compat (w - 1) (w - 1 - b);
  M.euclidean_division_definition s d;
  M.lemma_mod_lt s d;
  assert (q * d <= s /\ s < q * d + d);
  M.neg_mul_left e d;
  (if q >= e then M.lemma_mult_le_right d e q);
  (if q + 1 <= - e then begin
     M.lemma_mult_le_right d (q + 1) (- e);
     M.distributivity_add_left q 1 d
   end);
  assert (- e <= q /\ q < e);
  (if S.wrap w q = a then begin
     srange_inj w q sa;
     M.lemma_mult_le_right d (- e) q
   end);
  (if S.in_srange w (sa * d) then begin
     srange_inj w s (sa * d);
     M.cancel_mul_div sa d
   end)
#pop-options

(* ---- lshr exact, ashr exact: poison when a set bit is shifted out ---- *)

(* Holds when xs has a set bit below position ys: shifting right and back does not restore it. *)
let shr_lost (c:circuit) (xs ys:list lit) : circuit & lit =
  let (c1, q) = lshr_var c xs ys 0 in
  let (c2, back) = shl_var c1 q ys 0 in
  let (c3, same) = eq_bits c2 back xs in
  (c3, lnot same)

let shr_lost_arith (w:nat) (a:nat) (b:nat)
  : Lemma (requires a < pow2 w)
          (ensures ((a / pow2 b) * pow2 b) % pow2 w == (a / pow2 b) * pow2 b /\
                   (((a / pow2 b) * pow2 b == a) <==> (a % pow2 b == 0))) =
  M.euclidean_division_definition a (pow2 b);
  M.small_mod ((a / pow2 b) * pow2 b) (pow2 w)

let shr_lost_ok (asg:assignment) (c:circuit) (xs ys:list lit)
  : Lemma (requires wfs c xs /\ wfs c ys)
          (ensures (let (c', l) = shr_lost c xs ys in
                    ext c c' /\ wf c' l /\
                    lval asg c' l == (bval asg c xs % pow2 (bval asg c ys) <> 0))) =
  let a = bval asg c xs in
  let b = bval asg c ys in
  assert_norm (pow2 0 == 1);
  lshr_var_ok asg c xs ys 0;
  let (c1, q) = lshr_var c xs ys 0 in
  ext_wfs c c1 xs; ext_bval asg c c1 xs;
  ext_wfs c c1 ys; ext_bval asg c c1 ys;
  shl_var_ok asg c1 q ys 0;
  let (c2, back) = shl_var c1 q ys 0 in
  ext_trans c c1 c2;
  ext_wfs c1 c2 xs; ext_bval asg c1 c2 xs;
  eq_bits_ok asg c2 back xs;
  let (c3, same) = eq_bits c2 back xs in
  ext_trans c c2 c3;
  lnot_ok asg c3 same;
  bval_bound asg c xs;
  shr_lost_arith (length xs) a b

(* The shift without the flag, on an operand that is also poison where a set bit is lost. *)
let sbin_shr_exact (arith:bool) (c:circuit) (pin:lit) (xs ys:list lit) : circuit & sscalar =
  let (c1, lost) = shr_lost c xs ys in
  let (c2, pin') = mk_or c1 pin lost in
  if arith then sbin_ashr c2 pin' xs ys else sbin_lshr c2 pin' xs ys

#push-options "--z3rlimit 80"
let sbin_shr_exact_ok (asg:assignment) (arith:bool) (fl:flags) (w:pos) (c:circuit) (pin:lit) (xs ys:list lit)
  : Lemma (requires wf c pin /\ wfs c xs /\ wfs c ys /\ length xs == w /\ length ys == w /\ fl.exact)
          (ensures op_spec asg (if arith then AShr else LShr) fl w c pin xs ys (sbin_shr_exact arith c pin xs ys)) =
  shr_lost_ok asg c xs ys;
  let (c1, lost) = shr_lost c xs ys in
  ext_wf c c1 pin; ext_lval asg c c1 pin;
  mk_or_ok asg c1 pin lost;
  let (c2, pin') = mk_or c1 pin lost in
  ext_trans c c1 c2;
  ext_wfs c c2 xs; ext_wfs c c2 ys; ext_bval asg c c2 xs; ext_bval asg c c2 ys;
  let nf = { fl with exact = false } in
  if arith then begin
    sbin_ashr_ok asg nf w c2 pin' xs ys;
    let (c3, _) = sbin_ashr c2 pin' xs ys in
    ext_trans c c2 c3
  end else begin
    sbin_lshr_ok asg nf w c2 pin' xs ys;
    let (c3, _) = sbin_lshr c2 pin' xs ys in
    ext_trans c c2 c3
  end
#pop-options

(* The literal that holds when the shift lost information (for amounts below the width). *)
let shl_lost (signed:bool) (c:circuit) (xs ys rs:list lit) : circuit & lit =
  let (c1, back) = if signed then sbin_ashr c (LConst false) rs ys else sbin_lshr c (LConst false) rs ys in
  let (c2, same) = eq_bits c1 back.bits xs in
  (c2, lnot same)

#push-options "--z3rlimit 120"
let shl_lost_ok (asg:assignment) (signed:bool) (w:pos) (c:circuit) (xs ys rs:list lit)
  : Lemma (requires wfs c xs /\ wfs c ys /\ wfs c rs /\
                    length xs == w /\ length ys == w /\ length rs == w /\
                    bval asg c rs == (bval asg c xs * pow2 (bval asg c ys)) % pow2 w)
          (ensures (let (c', l) = shl_lost signed c xs ys rs in
                    ext c c' /\ wf c' l /\
                    (bval asg c ys < w ==>
                     lval asg c' l ==
                     (if signed then not (S.in_srange w (S.to_signed w (bval asg c xs) * pow2 (bval asg c ys)))
                      else bval asg c xs * pow2 (bval asg c ys) >= pow2 w)))) =
  let a = bval asg c xs in
  let b = bval asg c ys in
  bval_bound asg c xs;
  bval_bound asg c rs;
  (if signed then sbin_ashr_ok asg no_flags w c (LConst false) rs ys
   else sbin_lshr_ok asg no_flags w c (LConst false) rs ys);
  let (c1, back) = if signed then sbin_ashr c (LConst false) rs ys else sbin_lshr c (LConst false) rs ys in
  ext_wfs c c1 xs; ext_bval asg c c1 xs;
  eq_bits_ok asg c1 back.bits xs;
  let (c2, same) = eq_bits c1 back.bits xs in
  ext_trans c c1 c2;
  lnot_ok asg c2 same;
  if b < w then begin
    M.small_mod (bval asg c rs) (pow2 w);
    if signed then shl_nsw_arith w a b else shl_nuw_arith w a b
  end
#pop-options

let sbin_shl_fl (fl:flags) (c:circuit) (pin:lit) (xs ys:list lit) : circuit & sscalar =
  let w = length xs in
  let (c1, small) = ult_word c ys (const_bits w w) in
  let (c2, rs) = shl_var c1 xs ys 0 in
  let (c3, lu) = if fl.nuw then shl_lost false c2 xs ys rs else (c2, LConst false) in
  let (c4, ls) = if fl.nsw then shl_lost true c3 xs ys rs else (c3, LConst false) in
  let (c5, v) = mk_or c4 lu ls in
  let (c6, viol) = mk_or c5 (lnot small) v in
  finish c6 pin viol rs

#push-options "--z3rlimit 160"
let sbin_shl_fl_ok (asg:assignment) (fl:flags) (w:pos) (c:circuit) (pin:lit) (xs ys:list lit)
  : Lemma (requires wf c pin /\ wfs c xs /\ wfs c ys /\ length xs == w /\ length ys == w)
          (ensures op_spec asg Shl fl w c pin xs ys (sbin_shl_fl fl c pin xs ys)) =
  let a = bval asg c xs in
  let b = bval asg c ys in
  bval_bound asg c xs;
  const_bits_ok asg c w w;
  lt_pow2 w;
  M.small_mod w (pow2 w);
  let (c1, small) = ult_word c ys (const_bits w w) in
  ult_word_ok asg c ys (const_bits w w);
  ext_wfs c c1 xs; ext_wfs c c1 ys; ext_bval asg c c1 xs; ext_bval asg c c1 ys;
  let (c2, rs) = shl_var c1 xs ys 0 in
  shl_var_ok asg c1 xs ys 0;
  assert_norm (pow2 0 == 1);
  ext_trans c c1 c2;
  ext_wfs c1 c2 xs; ext_wfs c1 c2 ys; ext_bval asg c1 c2 xs; ext_bval asg c1 c2 ys;
  (if fl.nuw then shl_lost_ok asg false w c2 xs ys rs);
  let (c3, lu) = if fl.nuw then shl_lost false c2 xs ys rs else (c2, LConst false) in
  ext_wfs c2 c3 xs; ext_wfs c2 c3 ys; ext_wfs c2 c3 rs;
  ext_bval asg c2 c3 xs; ext_bval asg c2 c3 ys; ext_bval asg c2 c3 rs;
  (if fl.nsw then shl_lost_ok asg true w c3 xs ys rs);
  let (c4, ls) = if fl.nsw then shl_lost true c3 xs ys rs else (c3, LConst false) in
  ext_wf c3 c4 lu; ext_lval asg c3 c4 lu;
  mk_or_ok asg c4 lu ls;
  let (c5, v) = mk_or c4 lu ls in
  ext_trans c1 c2 c3; ext_trans c1 c3 c4; ext_trans c1 c4 c5;
  ext_wf c1 c5 small; ext_lval asg c1 c5 small;
  lnot_ok asg c5 small;
  mk_or_ok asg c5 (lnot small) v;
  let (c6, viol) = mk_or c5 (lnot small) v in
  ext_trans c c2 c3; ext_trans c c3 c4; ext_trans c c4 c5; ext_trans c c5 c6;
  ext_trans c2 c3 c4; ext_trans c2 c4 c5; ext_trans c2 c5 c6;
  ext_wfs c2 c6 rs; ext_bval asg c2 c6 rs;
  ext_wf c c6 pin; ext_lval asg c c6 pin;
  bval_bound asg c2 rs;
  M.small_mod (bval asg c2 rs) (pow2 w);
  finish_ok asg c6 w pin viol rs;
  let (c7, _) = finish c6 pin viol rs in
  ext_trans c c6 c7
#pop-options

(* ---- mul ---- *)

(* Signed values of width w multiply to a signed value of width 2w. *)
let mul_srange_wide (w:pos) (x y:int)
  : Lemma (requires S.in_srange w x /\ S.in_srange w y) (ensures S.in_srange (w + w) (x * y)) =
  let h = pow2 (w - 1) in
  M.lemma_abs_mul x y;
  assert (abs x <= h /\ abs y <= h);
  M.lemma_mult_le_right (abs y) (abs x) h;
  M.lemma_mult_le_left h (abs y) h;
  M.pow2_plus (w - 1) (w - 1);
  M.pow2_double_mult (w - 1 + (w - 1));
  assert (abs (x * y) <= pow2 (w + w - 2));
  assert (pow2 (w + w - 1) == 2 * pow2 (w + w - 2))

let srange_wider (w:pos) (x:int)
  : Lemma (requires S.in_srange w x) (ensures S.in_srange (w + w) x) =
  M.pow2_le_compat (w + w - 1) (w - 1)

let mul_nsw_back (w:pos) (p t:int)
  : Lemma (requires S.in_srange (w + w) p /\ S.in_srange w t /\ S.wrap (w + w) t == S.wrap (w + w) p)
          (ensures S.in_srange w p) =
  srange_wider w t;
  srange_inj (w + w) t p

let mul_nsw_fwd (w:pos) (p t:int)
  : Lemma (requires S.in_srange w p /\ S.in_srange w t /\ t % pow2 w == p % pow2 w)
          (ensures S.wrap (w + w) t == S.wrap (w + w) p) =
  srange_inj w t p

(* The wide signed product equals the sign extension of its low half exactly when the product
   fits in width w. *)
let mul_nsw_arith (w:pos) (a b:nat)
  : Lemma (let p = S.to_signed w a * S.to_signed w b in
           (S.wrap (w + w) (S.to_signed w (S.wrap w p)) == S.wrap (w + w) p) <==> S.in_srange w p) =
  let sa = S.to_signed w a in
  let sb = S.to_signed w b in
  let p = sa * sb in
  to_signed_ok w a; to_signed_ok w b;
  mul_srange_wide w sa sb;
  let t = S.to_signed w (S.wrap w p) in
  to_signed_ok w (S.wrap w p);
  M.lemma_mod_twice p (pow2 w);
  FStar.Classical.move_requires (mul_nsw_back w p) t;
  FStar.Classical.move_requires (mul_nsw_fwd w p) t

(* The exact signed product of two words of width w, as a word of width 2w. *)
let mul_wide_s (c:circuit) (xs ys:list lit) : circuit & list lit =
  let w = length xs in
  mul_word c (sext_word (w + w) xs) (sext_word (w + w) ys)

let mul_wide_s_ok (asg:assignment) (c:circuit) (xs ys:list lit)
  : Lemma (requires wfs c xs /\ wfs c ys /\ length xs == length ys /\ length xs > 0)
          (ensures (let (c', rs) = mul_wide_s c xs ys in
                    let w = length xs in
                    ext c c' /\ wfs c' rs /\ length rs == w + w /\
                    bval asg c' rs ==
                    S.wrap (w + w) (S.to_signed w (bval asg c xs) * S.to_signed w (bval asg c ys)))) =
  let w = length xs in
  let sa = S.to_signed w (bval asg c xs) in
  let sb = S.to_signed w (bval asg c ys) in
  sext_word_ok asg c (w + w) xs;
  sext_word_ok asg c (w + w) ys;
  mul_word_ok asg c (sext_word (w + w) xs) (sext_word (w + w) ys);
  M.lemma_mod_mul_distr_l sa (S.wrap (w + w) sb) (pow2 (w + w));
  M.lemma_mod_mul_distr_r sa sb (pow2 (w + w))

(* nuw: the high half of the wide unsigned product is not zero. nsw: the wide signed product is
   not the sign extension of its low half. *)
let mul_nuw_lost (c:circuit) (xs ys:list lit) : circuit & lit =
  let w = length xs in
  let (c1, wide) = mul_wide_u c xs ys in
  let (c2, zero) = eq_bits c1 (S.drop w wide) (zeros w) in
  (c2, lnot zero)

let mul_nuw_lost_ok (asg:assignment) (c:circuit) (xs ys:list lit)
  : Lemma (requires wfs c xs /\ wfs c ys /\ length xs == length ys)
          (ensures (let (c', l) = mul_nuw_lost c xs ys in
                    ext c c' /\ wf c' l /\
                    lval asg c' l == (bval asg c xs * bval asg c ys >= pow2 (length xs)))) =
  let w = length xs in
  let (c1, wide) = mul_wide_u c xs ys in
  mul_wide_u_ok asg c xs ys;
  split_ok asg c1 w wide;
  take_drop w wide;
  zeros_ok asg c1 w;
  eq_bits_ok asg c1 (S.drop w wide) (zeros w);
  let (c2, zero) = eq_bits c1 (S.drop w wide) (zeros w) in
  ext_trans c c1 c2;
  lnot_ok asg c2 zero;
  let v = bval asg c xs * bval asg c ys in
  if v >= pow2 w then M.lemma_div_le (pow2 w) v (pow2 w) else M.small_div v (pow2 w)

let mul_nsw_lost (c:circuit) (xs ys:list lit) : circuit & lit =
  let w = length xs in
  let (c1, wide) = mul_wide_s c xs ys in
  let (c2, same) = eq_bits c1 (sext_word (w + w) (S.take w wide)) wide in
  (c2, lnot same)

#push-options "--z3rlimit 40"
let mul_nsw_lost_ok (asg:assignment) (c:circuit) (xs ys:list lit)
  : Lemma (requires wfs c xs /\ wfs c ys /\ length xs == length ys /\ length xs > 0)
          (ensures (let (c', l) = mul_nsw_lost c xs ys in
                    let w = length xs in
                    ext c c' /\ wf c' l /\
                    lval asg c' l ==
                    not (S.in_srange w (S.to_signed w (bval asg c xs) * S.to_signed w (bval asg c ys))))) =
  let w = length xs in
  let p = S.to_signed w (bval asg c xs) * S.to_signed w (bval asg c ys) in
  let (c1, wide) = mul_wide_s c xs ys in
  mul_wide_s_ok asg c xs ys;
  split_ok asg c1 w wide;
  take_drop w wide;
  let low = S.take w wide in
  M.pow2_modulo_modulo_lemma_1 p w (w + w);
  assert (bval asg c1 low == S.wrap w p);
  sext_word_ok asg c1 (w + w) low;
  eq_bits_ok asg c1 (sext_word (w + w) low) wide;
  let (c2, same) = eq_bits c1 (sext_word (w + w) low) wide in
  ext_trans c c1 c2;
  lnot_ok asg c2 same;
  mul_nsw_arith w (bval asg c xs) (bval asg c ys)
#pop-options

let sbin_mul (fl:flags) (c:circuit) (pin:lit) (xs ys:list lit) : circuit & sscalar =
  let (c1, rs) = mul_word c xs ys in
  let (c2, lu) = if fl.nuw then mul_nuw_lost c1 xs ys else (c1, LConst false) in
  let (c3, ls) = if fl.nsw then mul_nsw_lost c2 xs ys else (c2, LConst false) in
  let (c4, viol) = mk_or c3 lu ls in
  finish c4 pin viol rs

#push-options "--z3rlimit 60"
let sbin_mul_ok (asg:assignment) (fl:flags) (w:pos) (c:circuit) (pin:lit) (xs ys:list lit)
  : Lemma (requires wf c pin /\ wfs c xs /\ wfs c ys /\ length xs == w /\ length ys == w)
          (ensures op_spec asg Mul fl w c pin xs ys (sbin_mul fl c pin xs ys)) =
  let a = bval asg c xs in
  let b = bval asg c ys in
  let (c1, rs) = mul_word c xs ys in
  mul_word_ok asg c xs ys;
  ext_wfs c c1 xs; ext_bval asg c c1 xs;
  ext_wfs c c1 ys; ext_bval asg c c1 ys;
  let (c2, lu) = if fl.nuw then mul_nuw_lost c1 xs ys else (c1, LConst false) in
  (if fl.nuw then mul_nuw_lost_ok asg c1 xs ys);
  ext_wfs c1 c2 xs; ext_bval asg c1 c2 xs;
  ext_wfs c1 c2 ys; ext_bval asg c1 c2 ys;
  ext_wfs c1 c2 rs; ext_bval asg c1 c2 rs;
  let (c3, ls) = if fl.nsw then mul_nsw_lost c2 xs ys else (c2, LConst false) in
  (if fl.nsw then mul_nsw_lost_ok asg c2 xs ys);
  ext_wf c2 c3 lu; ext_lval asg c2 c3 lu;
  ext_wfs c2 c3 rs; ext_bval asg c2 c3 rs;
  let (c4, viol) = mk_or c3 lu ls in
  mk_or_ok asg c3 lu ls;
  ext_trans c c1 c2; ext_trans c c2 c3; ext_trans c c3 c4;
  ext_wf c c4 pin; ext_lval asg c c4 pin;
  ext_wfs c3 c4 rs; ext_bval asg c3 c4 rs;
  finish_ok asg c4 w pin viol rs;
  let (c5, _) = finish c4 pin viol rs in
  ext_trans c c4 c5
#pop-options

(* ---- the intrinsics: min, max, saturating add and sub ---- *)

(* Shared tail: a mux on the word level, then the incoming poison. *)
let pick_finish (c:circuit) (pin s:lit) (xs ys:list lit) : circuit & sscalar =
  let (c1, rs) = mux_bits c s xs ys in
  finish c1 pin (LConst false) rs

let pick_finish_ok (asg:assignment) (w:nat) (c:circuit) (pin s:lit) (xs ys:list lit)
  : Lemma (requires wf c pin /\ wf c s /\ wfs c xs /\ wfs c ys /\ length xs == w /\ length ys == w)
          (ensures (let (c', r) = pick_finish c pin s xs ys in
                    ext c c' /\ sc_wf c' w r /\
                    sc_val asg c' r ==
                    (if lval asg c pin then None
                     else Some (if lval asg c s then bval asg c xs else bval asg c ys)))) =
  mux_bits_ok asg c s xs ys;
  let (c1, rs) = mux_bits c s xs ys in
  ext_wf c c1 pin; ext_lval asg c c1 pin;
  finish_ok asg c1 w pin (LConst false) rs;
  let (c2, _) = finish c1 pin (LConst false) rs in
  ext_trans c c1 c2

let is_minmax (op:binop) : bool = op = UMax || op = UMin || op = SMax || op = SMin

(* lt is a < b, unsigned or signed; max takes b when it holds, min takes a. *)
let sbin_minmax (op:binop) (c:circuit) (pin:lit) (xs ys:list lit) : circuit & sscalar =
  let (c1, lt) = if op = UMax || op = UMin then ult_word c xs ys else slt_word c xs ys in
  if op = UMax || op = SMax then pick_finish c1 pin lt ys xs else pick_finish c1 pin lt xs ys

let sbin_minmax_ok (asg:assignment) (op:binop) (fl:flags) (w:pos) (c:circuit) (pin:lit) (xs ys:list lit)
  : Lemma (requires is_minmax op /\ wf c pin /\ wfs c xs /\ wfs c ys /\ length xs == w /\ length ys == w)
          (ensures op_spec asg op fl w c pin xs ys (sbin_minmax op c pin xs ys)) =
  let uns = op = UMax || op = UMin in
  (if uns then ult_word_ok asg c xs ys else slt_word_ok asg c xs ys);
  let (c1, lt) = if uns then ult_word c xs ys else slt_word c xs ys in
  ext_wfs c c1 xs; ext_wfs c c1 ys; ext_bval asg c c1 xs; ext_bval asg c c1 ys;
  ext_wf c c1 pin; ext_lval asg c c1 pin;
  (if op = UMax || op = SMax then pick_finish_ok asg w c1 pin lt ys xs
   else pick_finish_ok asg w c1 pin lt xs ys);
  let (c2, _) = sbin_minmax op c pin xs ys in
  ext_trans c c1 c2;
  bval_bound asg c xs; bval_bound asg c ys;
  M.small_mod (bval asg c xs) (pow2 w); M.small_mod (bval asg c ys) (pow2 w)

let sbin_uaddsat (c:circuit) (pin:lit) (xs ys:list lit) : circuit & sscalar =
  let (c1, rs, co) = add_word c xs ys in
  pick_finish c1 pin co (const_bits (length xs) (pow2 (length xs) - 1)) rs

let sbin_uaddsat_ok (asg:assignment) (fl:flags) (w:pos) (c:circuit) (pin:lit) (xs ys:list lit)
  : Lemma (requires wf c pin /\ wfs c xs /\ wfs c ys /\ length xs == w /\ length ys == w)
          (ensures op_spec asg UAddSat fl w c pin xs ys (sbin_uaddsat c pin xs ys)) =
  add_word_ok asg c xs ys;
  let (c1, rs, co) = add_word c xs ys in
  ext_wf c c1 pin; ext_lval asg c c1 pin;
  const_bits_ok asg c1 w (pow2 w - 1);
  pick_finish_ok asg w c1 pin co (const_bits w (pow2 w - 1)) rs;
  let (c2, _) = sbin_uaddsat c pin xs ys in
  ext_trans c c1 c2;
  bval_bound asg c xs; bval_bound asg c ys;
  let a = bval asg c xs in
  let b = bval asg c ys in
  M.small_mod a (pow2 w); M.small_mod b (pow2 w);
  M.small_mod (pow2 w - 1) (pow2 w);
  if a + b < pow2 w then M.small_mod (a + b) (pow2 w)

let sbin_usubsat (c:circuit) (pin:lit) (xs ys:list lit) : circuit & sscalar =
  let (c1, rs, uov, _) = sub_flags c xs ys in
  pick_finish c1 pin uov (zeros (length xs)) rs

let sbin_usubsat_ok (asg:assignment) (fl:flags) (w:pos) (c:circuit) (pin:lit) (xs ys:list lit)
  : Lemma (requires wf c pin /\ wfs c xs /\ wfs c ys /\ length xs == w /\ length ys == w)
          (ensures op_spec asg USubSat fl w c pin xs ys (sbin_usubsat c pin xs ys)) =
  sub_flags_ok asg c xs ys;
  let (c1, rs, uov, _) = sub_flags c xs ys in
  ext_wf c c1 pin; ext_lval asg c c1 pin;
  zeros_ok asg c1 w;
  pick_finish_ok asg w c1 pin uov (zeros w) rs;
  let (c2, _) = sbin_usubsat c pin xs ys in
  ext_trans c c1 c2;
  bval_bound asg c xs; bval_bound asg c ys;
  let a = bval asg c xs in
  let b = bval asg c ys in
  M.small_mod a (pow2 w); M.small_mod b (pow2 w);
  if a >= b then M.small_mod (a - b) (pow2 w)

(* The two limits of a signed word, as values of the word. *)
let smax_bits (w:nat) : list lit = if w = 0 then [] else const_bits w (pow2 (w - 1) - 1)
let smin_bits (w:nat) : list lit = if w = 0 then [] else const_bits w (pow2 (w - 1))

let limits_ok (asg:assignment) (c:circuit) (w:pos)
  : Lemma (wfs c (smax_bits w) /\ length (smax_bits w) == w /\ bval asg c (smax_bits w) == pow2 (w - 1) - 1 /\
           wfs c (smin_bits w) /\ length (smin_bits w) == w /\ bval asg c (smin_bits w) == pow2 (w - 1)) =
  const_bits_ok asg c w (pow2 (w - 1) - 1);
  const_bits_ok asg c w (pow2 (w - 1));
  M.pow2_double_mult (w - 1);
  M.small_mod (pow2 (w - 1) - 1) (pow2 w);
  M.small_mod (pow2 (w - 1)) (pow2 w)

(* Signed saturation from the wrapped result and the overflow flag: on
   overflow the operand a has the sign of the true result. *)
let ssat_arith (w:pos) (add:bool) (a b:nat)
  : Lemma (requires a < pow2 w /\ b < pow2 w)
          (ensures (let sa = S.to_signed w a in
                    let sb = S.to_signed w b in
                    let v = if add then sa + sb else sa - sb in
                    S.sat w v ==
                    (if S.in_srange w v then S.wrap w (if add then a + b else a - b)
                     else if a >= pow2 (w - 1) then pow2 (w - 1) else pow2 (w - 1) - 1))) =
  let p = pow2 (w - 1) in
  M.pow2_double_mult (w - 1);
  M.small_mod a (pow2 w); M.small_mod b (pow2 w);
  let ka : int = if a >= p then -1 else 0 in
  let kb : int = if b >= p then -1 else 0 in
  let k : int = if add then ka + kb else ka - kb in
  let r : int = if add then a + b else a - b in
  assert ((if add then S.to_signed w a + S.to_signed w b else S.to_signed w a - S.to_signed w b) == r + k * pow2 w);
  M.lemma_mod_plus r k (pow2 w)

let sbin_ssat (add:bool) (c:circuit) (pin:lit) (xs ys:list lit) : circuit & sscalar =
  let (c1, rs, _, sov) = if add then add_flags c xs ys else sub_flags c xs ys in
  let w = length xs in
  let (c2, lim) = mux_bits c1 (msb xs) (smin_bits w) (smax_bits w) in
  pick_finish c2 pin sov lim rs

#push-options "--z3rlimit 40"
let sbin_ssat_ok (asg:assignment) (add:bool) (fl:flags) (w:pos) (c:circuit) (pin:lit) (xs ys:list lit)
  : Lemma (requires wf c pin /\ wfs c xs /\ wfs c ys /\ length xs == w /\ length ys == w)
          (ensures op_spec asg (if add then SAddSat else SSubSat) fl w c pin xs ys (sbin_ssat add c pin xs ys)) =
  (if add then add_flags_ok asg c xs ys else sub_flags_ok asg c xs ys);
  let (c1, rs, _, sov) = if add then add_flags c xs ys else sub_flags c xs ys in
  ext_wf c c1 pin; ext_lval asg c c1 pin;
  ext_wfs c c1 xs; ext_bval asg c c1 xs;
  msb_ok asg c1 xs;
  limits_ok asg c1 w;
  mux_bits_ok asg c1 (msb xs) (smin_bits w) (smax_bits w);
  let (c2, lim) = mux_bits c1 (msb xs) (smin_bits w) (smax_bits w) in
  ext_trans c c1 c2;
  ext_wf c c2 pin; ext_lval asg c c2 pin;
  ext_wf c1 c2 sov; ext_lval asg c1 c2 sov;
  ext_wfs c1 c2 rs; ext_bval asg c1 c2 rs;
  pick_finish_ok asg w c2 pin sov lim rs;
  let (c3, _) = sbin_ssat add c pin xs ys in
  ext_trans c c2 c3;
  bval_bound asg c xs; bval_bound asg c ys;
  ssat_arith w add (bval asg c xs) (bval asg c ys)
#pop-options

let sbin_core (op:binop) (fl:flags) (c:circuit) (pin:lit) (xs ys:list lit) : option (circuit & sscalar) =
  match op with
  | Add -> Some (sbin_add fl c pin xs ys)
  | Sub -> Some (sbin_sub fl c pin xs ys)
  | And -> Some (sbin_and c pin xs ys)
  | Or -> Some (sbin_or fl c pin xs ys)
  | Xor -> Some (sbin_xor c pin xs ys)
  | Shl -> if fl.nuw || fl.nsw then Some (sbin_shl_fl fl c pin xs ys) else Some (sbin_shl c pin xs ys)
  | LShr -> if fl.exact then Some (sbin_shr_exact false c pin xs ys) else Some (sbin_lshr c pin xs ys)
  | AShr -> if fl.exact then Some (sbin_shr_exact true c pin xs ys) else Some (sbin_ashr c pin xs ys)
  | Mul -> Some (sbin_mul fl c pin xs ys)
  | UMax | UMin | SMax | SMin -> Some (sbin_minmax op c pin xs ys)
  | UAddSat -> Some (sbin_uaddsat c pin xs ys)
  | USubSat -> Some (sbin_usubsat c pin xs ys)
  | SAddSat -> Some (sbin_ssat true c pin xs ys)
  | SSubSat -> Some (sbin_ssat false c pin xs ys)

let sbin (op:binop) (fl:flags) (c:circuit) (x y:sscalar) : option (circuit & sscalar) =
  let (c0, pin) = mk_or c x.poison y.poison in
  sbin_core op fl c0 pin x.bits y.bits

let sbin_ok (asg:assignment) (op:binop) (fl:flags) (w:pos) (c:circuit) (x y:sscalar)
  : Lemma (requires sc_wf c w x /\ sc_wf c w y)
          (ensures (match sbin op fl c x y with
                    | None -> True
                    | Some (c', r) ->
                      ext c c' /\ sc_wf c' w r /\
                      sc_val asg c' r ==
                      S.lift2 (S.bin_scalar op fl w) (sc_val asg c x) (sc_val asg c y))) =
  let (c0, pin) = mk_or c x.poison y.poison in
  mk_or_ok asg c x.poison y.poison;
  ext_sc asg c c0 w x; ext_sc asg c c0 w y;
  let xs = x.bits in
  let ys = y.bits in
  (match op with
   | Add -> sbin_add_ok asg fl w c0 pin xs ys
   | Sub -> sbin_sub_ok asg fl w c0 pin xs ys
   | And -> sbin_and_ok asg fl w c0 pin xs ys
   | Or -> sbin_or_ok asg fl w c0 pin xs ys
   | Xor -> sbin_xor_ok asg fl w c0 pin xs ys
   | Shl -> if fl.nuw || fl.nsw then sbin_shl_fl_ok asg fl w c0 pin xs ys else sbin_shl_ok asg fl w c0 pin xs ys
   | LShr -> if fl.exact then sbin_shr_exact_ok asg false fl w c0 pin xs ys else sbin_lshr_ok asg fl w c0 pin xs ys
   | AShr -> if fl.exact then sbin_shr_exact_ok asg true fl w c0 pin xs ys else sbin_ashr_ok asg fl w c0 pin xs ys
   | Mul -> sbin_mul_ok asg fl w c0 pin xs ys
   | UMax | UMin | SMax | SMin -> sbin_minmax_ok asg op fl w c0 pin xs ys
   | UAddSat -> sbin_uaddsat_ok asg fl w c0 pin xs ys
   | USubSat -> sbin_usubsat_ok asg fl w c0 pin xs ys
   | SAddSat -> sbin_ssat_ok asg true fl w c0 pin xs ys
   | SSubSat -> sbin_ssat_ok asg false fl w c0 pin xs ys);
  match sbin_core op fl c0 pin xs ys with
  | None -> ()
  | Some (c', _) -> ext_trans c c0 c'

(* Every operator is built with every combination of flags: refusing one would be sound, but the
   checked path would then refuse every function that uses it. *)
let sbin_some (op:binop) (fl:flags) (c:circuit) (x y:sscalar)
  : Lemma (Some? (sbin op fl c x y)) = ()
