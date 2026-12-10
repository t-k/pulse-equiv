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

(* ---- shl nuw: the shift lost a set bit when shifting back does not give a ---- *)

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

let sbin_shl_nuw (c:circuit) (pin:lit) (xs ys:list lit) : circuit & sscalar =
  let w = length xs in
  let (c1, small) = ult_word c ys (const_bits w w) in
  let (c2, rs) = shl_var c1 xs ys 0 in
  let (c3, back) = sbin_lshr c2 (LConst false) rs ys in
  let (c4, same) = eq_bits c3 back.bits xs in
  let (c5, viol) = mk_or c4 (lnot small) (lnot same) in
  finish c5 pin viol rs

#push-options "--z3rlimit 120"
let sbin_shl_nuw_ok (asg:assignment) (fl:flags) (w:pos) (c:circuit) (pin:lit) (xs ys:list lit)
  : Lemma (requires wf c pin /\ wfs c xs /\ wfs c ys /\ length xs == w /\ length ys == w /\
                    fl.nuw /\ not fl.nsw)
          (ensures op_spec asg Shl fl w c pin xs ys (sbin_shl_nuw c pin xs ys)) =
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
  let r = bval asg c2 rs in
  assert (r == (a * pow2 b) % pow2 w);
  sbin_lshr_ok asg no_flags w c2 (LConst false) rs ys;
  let (c3, back) = sbin_lshr c2 (LConst false) rs ys in
  ext_trans c c2 c3;
  ext_wfs c2 c3 xs; ext_bval asg c2 c3 xs;
  ext_wfs c2 c3 rs; ext_bval asg c2 c3 rs;
  eq_bits_ok asg c3 back.bits xs;
  let (c4, same) = eq_bits c3 back.bits xs in
  ext_trans c1 c2 c3; ext_trans c c3 c4; ext_trans c1 c3 c4;
  ext_wfs c3 c4 rs; ext_bval asg c3 c4 rs;
  ext_wf c1 c4 small; ext_lval asg c1 c4 small;
  lnot_ok asg c4 small; lnot_ok asg c4 same;
  mk_or_ok asg c4 (lnot small) (lnot same);
  let (c5, viol) = mk_or c4 (lnot small) (lnot same) in
  ext_trans c c4 c5;
  ext_wfs c4 c5 rs; ext_bval asg c4 c5 rs;
  ext_wf c c5 pin; ext_lval asg c c5 pin;
  (if b < w then begin
     bval_bound asg c2 rs;
     M.small_mod r (pow2 w);
     shl_nuw_arith w a b
   end);
  finish_ok asg c5 w pin viol rs;
  let (c6, _) = finish c5 pin viol rs in
  ext_trans c c5 c6
#pop-options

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
  let d = pow2 b in
  let sa = S.to_signed w a in
  M.small_mod a (pow2 w);
  (if a >= pow2 (w - 1) then begin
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
   end);
  finish_ok asg c4 w pin (lnot small) rs;
  let (c5, _) = finish c4 pin (lnot small) rs in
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
  | Shl ->
    if fl.nsw then None
    else if fl.nuw then Some (sbin_shl_nuw c pin xs ys)
    else Some (sbin_shl c pin xs ys)
  | LShr -> if fl.exact then None else Some (sbin_lshr c pin xs ys)
  | AShr -> if fl.exact then None else Some (sbin_ashr c pin xs ys)
  | Mul -> None      (* no circuit yet *)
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
   | Shl ->
     if fl.nsw then ()
     else if fl.nuw then sbin_shl_nuw_ok asg fl w c0 pin xs ys
     else sbin_shl_ok asg fl w c0 pin xs ys
   | LShr -> if fl.exact then () else sbin_lshr_ok asg fl w c0 pin xs ys
   | AShr -> if fl.exact then () else sbin_ashr_ok asg fl w c0 pin xs ys
   | Mul -> ()
   | UMax | UMin | SMax | SMin -> sbin_minmax_ok asg op fl w c0 pin xs ys
   | UAddSat -> sbin_uaddsat_ok asg fl w c0 pin xs ys
   | USubSat -> sbin_usubsat_ok asg fl w c0 pin xs ys
   | SAddSat -> sbin_ssat_ok asg true fl w c0 pin xs ys
   | SSubSat -> sbin_ssat_ok asg false fl w c0 pin xs ys);
  match sbin_core op fl c0 pin xs ys with
  | None -> ()
  | Some (c', _) -> ext_trans c c0 c'
