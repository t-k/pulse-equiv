(* Arithmetic with the poison conditions of PEquiv.Sem: add and sub with their
   nuw/nsw violations, sign extension, count of trailing zeros. *)
module PEquiv.Circuit.Arith

open FStar.List.Tot
open PEquiv.Circuit
open PEquiv.Circuit.Word
module S = PEquiv.Sem

(* ---- the sign bit ---- *)

let msb (xs:list lit) : lit =
  if length xs = 0 then LConst false
  else
    match S.drop (length xs - 1) xs with
    | [m] -> m
    | _ -> LConst false

let msb_ok (asg:assignment) (c:circuit) (xs:list lit)
  : Lemma (requires wfs c xs /\ length xs > 0)
          (ensures wf c (msb xs) /\
                   lval asg c (msb xs) == (bval asg c xs >= pow2 (length xs - 1)) /\
                   lval asg c (msb xs) == (S.to_signed (length xs) (bval asg c xs) < 0)) =
  let w = length xs in
  take_drop (w - 1) xs;
  split_ok asg c (w - 1) xs;
  bval_bound asg c xs;
  FStar.Math.Lemmas.small_mod (bval asg c xs) (pow2 w);
  match S.drop (w - 1) xs with
  | [m] -> ()

(* ---- add and sub with flag violations ---- *)

(* Signed overflow of a + b: the operands agree in sign and the result does not. *)
let add_flags (c:circuit) (xs ys:list lit) : circuit & list lit & lit & lit =
  let (c1, rs, co) = add_word c xs ys in
  let (c2, same) = mk_xor c1 (msb xs) (msb ys) in
  let (c3, flipped) = mk_xor c2 (msb xs) (msb rs) in
  let (c4, sov) = mk_and c3 (lnot same) flipped in
  (c4, rs, co, sov)

let add_flags_arith (p:pos) (a b r:nat) (carry:nat)
  : Lemma (requires a < 2 * p /\ b < 2 * p /\ r < 2 * p /\ carry <= 1 /\ r + 2 * p * carry == a + b)
          (ensures (let sg (x:nat) : int = if x >= p then x - 2 * p else x in
                    ((a >= p) = (b >= p) && (a >= p) <> (r >= p)) ==
                    not (- p <= sg a + sg b && sg a + sg b < p))) = ()

#push-options "--z3rlimit 40"
let add_flags_ok (asg:assignment) (c:circuit) (xs ys:list lit)
  : Lemma (requires wfs c xs /\ wfs c ys /\ length xs == length ys /\ length xs > 0)
          (ensures (let (c', rs, uov, sov) = add_flags c xs ys in
                    let w = length xs in
                    let a = bval asg c xs in
                    let b = bval asg c ys in
                    ext c c' /\ wfs c' rs /\ wf c' uov /\ wf c' sov /\ length rs == w /\
                    bval asg c' rs == S.wrap w (a + b) /\
                    lval asg c' uov == (a + b >= pow2 w) /\
                    lval asg c' sov == not (S.in_srange w (S.to_signed w a + S.to_signed w b)))) =
  let w = length xs in
  let a = bval asg c xs in
  let b = bval asg c ys in
  let (c1, rs, co) = add_word c xs ys in
  add_word_ok asg c xs ys;
  add_bits_ok asg c xs ys (LConst false);
  ext_wfs c c1 xs; ext_wfs c c1 ys;
  ext_bval asg c c1 xs; ext_bval asg c c1 ys;
  msb_ok asg c1 xs; msb_ok asg c1 ys; msb_ok asg c1 rs;
  let (c2, same) = mk_xor c1 (msb xs) (msb ys) in
  mk_xor_ok asg c1 (msb xs) (msb ys);
  ext_wf c1 c2 (msb xs); ext_lval asg c1 c2 (msb xs);
  ext_wf c1 c2 (msb rs); ext_lval asg c1 c2 (msb rs);
  let (c3, flipped) = mk_xor c2 (msb xs) (msb rs) in
  mk_xor_ok asg c2 (msb xs) (msb rs);
  ext_wf c2 c3 same; ext_lval asg c2 c3 same;
  lnot_ok asg c3 same;
  let (c4, sov) = mk_and c3 (lnot same) flipped in
  mk_and_ok asg c3 (lnot same) flipped;
  ext_trans c c1 c2; ext_trans c c2 c3; ext_trans c c3 c4;
  ext_trans c1 c2 c3; ext_trans c1 c3 c4;
  ext_wfs c1 c4 rs; ext_bval asg c1 c4 rs;
  ext_wf c1 c4 co; ext_lval asg c1 c4 co;
  bval_bound asg c xs; bval_bound asg c ys; bval_bound asg c1 rs;
  FStar.Math.Lemmas.pow2_double_mult (w - 1);
  FStar.Math.Lemmas.small_mod a (pow2 w);
  FStar.Math.Lemmas.small_mod b (pow2 w);
  add_flags_arith (pow2 (w - 1)) a b (bval asg c1 rs) (b2n (lval asg c1 co))
#pop-options

(* Signed overflow of a - b: the operands differ in sign and the result leaves a's. *)
let sub_flags (c:circuit) (xs ys:list lit) : circuit & list lit & lit & lit =
  let (c1, rs, co) = sub_word c xs ys in
  let (c2, differ) = mk_xor c1 (msb xs) (msb ys) in
  let (c3, flipped) = mk_xor c2 (msb xs) (msb rs) in
  let (c4, sov) = mk_and c3 differ flipped in
  (c4, rs, lnot co, sov)

let sub_flags_arith (p:pos) (a b r:nat) (carry:nat)
  : Lemma (requires a < 2 * p /\ b < 2 * p /\ r < 2 * p /\ carry <= 1 /\
                    r + 2 * p * carry == a + (2 * p - 1 - b) + 1)
          (ensures (let sg (x:nat) : int = if x >= p then x - 2 * p else x in
                    ((a >= p) <> (b >= p) && (a >= p) <> (r >= p)) ==
                    not (- p <= sg a - sg b && sg a - sg b < p))) = ()

#push-options "--z3rlimit 40"
let sub_flags_ok (asg:assignment) (c:circuit) (xs ys:list lit)
  : Lemma (requires wfs c xs /\ wfs c ys /\ length xs == length ys /\ length xs > 0)
          (ensures (let (c', rs, uov, sov) = sub_flags c xs ys in
                    let w = length xs in
                    let a = bval asg c xs in
                    let b = bval asg c ys in
                    ext c c' /\ wfs c' rs /\ wf c' uov /\ wf c' sov /\ length rs == w /\
                    bval asg c' rs == S.wrap w (a - b) /\
                    lval asg c' uov == (a < b) /\
                    lval asg c' sov == not (S.in_srange w (S.to_signed w a - S.to_signed w b)))) =
  let w = length xs in
  let a = bval asg c xs in
  let b = bval asg c ys in
  let (c1, rs, co) = sub_word c xs ys in
  sub_word_ok asg c xs ys;
  not_bits_ok asg c ys;
  add_bits_ok asg c xs (not_bits ys) (LConst true);
  ext_wfs c c1 xs; ext_wfs c c1 ys;
  ext_bval asg c c1 xs; ext_bval asg c c1 ys;
  msb_ok asg c1 xs; msb_ok asg c1 ys; msb_ok asg c1 rs;
  let (c2, differ) = mk_xor c1 (msb xs) (msb ys) in
  mk_xor_ok asg c1 (msb xs) (msb ys);
  ext_wf c1 c2 (msb xs); ext_lval asg c1 c2 (msb xs);
  ext_wf c1 c2 (msb rs); ext_lval asg c1 c2 (msb rs);
  let (c3, flipped) = mk_xor c2 (msb xs) (msb rs) in
  mk_xor_ok asg c2 (msb xs) (msb rs);
  ext_wf c2 c3 differ; ext_lval asg c2 c3 differ;
  let (c4, sov) = mk_and c3 differ flipped in
  mk_and_ok asg c3 differ flipped;
  ext_trans c c1 c2; ext_trans c c2 c3; ext_trans c c3 c4;
  ext_trans c1 c2 c3; ext_trans c1 c3 c4;
  ext_wfs c1 c4 rs; ext_bval asg c1 c4 rs;
  ext_wf c1 c4 co; ext_lval asg c1 c4 co;
  lnot_ok asg c4 co;
  bval_bound asg c xs; bval_bound asg c ys; bval_bound asg c1 rs;
  FStar.Math.Lemmas.pow2_double_mult (w - 1);
  FStar.Math.Lemmas.small_mod a (pow2 w);
  FStar.Math.Lemmas.small_mod b (pow2 w);
  sub_flags_arith (pow2 (w - 1)) a b (bval asg c1 rs) (b2n (lval asg c1 co))
#pop-options

(* ---- sign extension ---- *)

let rec copies (n:nat) (l:lit) : list lit = if n = 0 then [] else l :: copies (n - 1) l

let rec copies_ok (asg:assignment) (c:circuit) (n:nat) (l:lit)
  : Lemma (requires wf c l)
          (ensures wfs c (copies n l) /\ length (copies n l) == n /\
                   bval asg c (copies n l) == (if lval asg c l then pow2 n - 1 else 0)) =
  if n = 0 then () else copies_ok asg c (n - 1) l

let sext_word (n:nat) (xs:list lit) : list lit =
  if n >= length xs then xs @ copies (n - length xs) (msb xs) else xs

let sext_word_ok (asg:assignment) (c:circuit) (n:nat) (xs:list lit)
  : Lemma (requires wfs c xs /\ length xs > 0 /\ n >= length xs)
          (ensures wfs c (sext_word n xs) /\ length (sext_word n xs) == n /\
                   bval asg c (sext_word n xs) == S.wrap n (S.to_signed (length xs) (bval asg c xs))) =
  let w = length xs in
  let k = n - w in
  let a = bval asg c xs in
  msb_ok asg c xs;
  copies_ok asg c k (msb xs);
  wfs_append c xs (copies k (msb xs));
  bval_append asg c xs (copies k (msb xs));
  append_length xs (copies k (msb xs));
  bval_bound asg c xs;
  FStar.Math.Lemmas.small_mod a (pow2 w);
  FStar.Math.Lemmas.pow2_plus w k;
  FStar.Math.Lemmas.pow2_le_compat n w;
  if lval asg c (msb xs) then begin
    (* a - 2^w + 2^n is below 2^n and non-negative *)
    FStar.Math.Lemmas.distributivity_sub_right (pow2 w) (pow2 k) 1;
    FStar.Math.Lemmas.lemma_mod_plus (a - pow2 w + pow2 n) (-1) (pow2 n);
    FStar.Math.Lemmas.small_mod (a - pow2 w + pow2 n) (pow2 n)
  end
  else FStar.Math.Lemmas.small_mod a (pow2 n)

(* ---- count trailing zeros ---- *)

let rec lt_pow2 (n:nat) : Lemma (n < pow2 n) = if n = 0 then () else lt_pow2 (n - 1)

let rec cttz_count_bound (w:nat) (a:nat) : Lemma (S.cttz_count w a <= w) =
  if w = 0 then () else cttz_count_bound (w - 1) (a / 2)

let no_carry (p:pos) (r1 carry n:nat)
  : Lemma (requires carry <= 1 /\ r1 + p * carry == n + 1 /\ n + 1 < p) (ensures carry == 0 /\ r1 == n + 1) = ()

(* The count as a word of `width` bits. *)
let rec cttz_bits (width:nat) (c:circuit) (xs:list lit) : Tot (circuit & list lit) (decreases xs) =
  match xs with
  | [] -> (c, zeros width)
  | x :: tl ->
    let (c1, r) = cttz_bits width c tl in
    let (c2, r1, _) = add_bits c1 r (zeros width) (LConst true) in
    mux_bits c2 x (zeros width) r1

let rec cttz_bits_ok (asg:assignment) (width:nat) (c:circuit) (xs:list lit)
  : Lemma (requires wfs c xs /\ length xs < pow2 width)
          (ensures (let (c', rs) = cttz_bits width c xs in
                    ext c c' /\ wfs c' rs /\ length rs == width /\
                    bval asg c' rs == S.cttz_count (length xs) (bval asg c xs)))
          (decreases xs) =
  zeros_ok asg c width;
  match xs with
  | [] -> ()
  | x :: tl ->
    let (c1, r) = cttz_bits width c tl in
    cttz_bits_ok asg width c tl;
    zeros_ok asg c1 width;
    let (c2, r1, co) = add_bits c1 r (zeros width) (LConst true) in
    add_bits_ok asg c1 r (zeros width) (LConst true);
    cttz_count_bound (length tl) (bval asg c tl);
    bval_bound asg c2 r1;
    (* r + 1 < 2^width, so the increment does not carry *)
    let n = S.cttz_count (length tl) (bval asg c tl) in
    assert (bval asg c1 r == n);
    assert (bval asg c1 (zeros width) == 0);
    no_carry (pow2 width) (bval asg c2 r1) (b2n (lval asg c2 co)) n;
    assert (bval asg c2 r1 == n + 1);
    ext_trans c c1 c2;
    ext_wf c c2 x; ext_lval asg c c2 x;
    zeros_ok asg c2 width;
    mux_bits_ok asg c2 x (zeros width) r1;
    let (c3, _) = mux_bits c2 x (zeros width) r1 in
    ext_trans c c2 c3;
    let a = bval asg c xs in
    assert (a == b2n (lval asg c x) + 2 * bval asg c tl);
    assert (a / 2 == bval asg c tl);
    assert ((a % 2 = 1) == lval asg c x);
    assert (S.cttz_count (length xs) a == (if a % 2 = 1 then 0 else 1 + n))
