(* Boolean circuit for IEEE 754 binary64 floating-point comparisons (fcmp),
   proved sound against PEquiv.Sem.fcmp_scalar. *)
module PEquiv.Sym.F64

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Circuit.Word
open PEquiv.Sym.Scalar
open PEquiv.Sym.Value
module S = PEquiv.Sem

let sf64_is_nan (c:circuit) (xs:list lit{length xs = 64}) : circuit & lit =
  let frac = S.take 52 xs in
  let exp = S.take 11 (S.drop 52 xs) in
  let (c1, exp_ones) = eq_bits c exp (const_bits 11 2047) in
  let (c2, frac_zero) = eq_bits c1 frac (zeros 52) in
  mk_and c2 exp_ones (lnot frac_zero)

#push-options "--z3rlimit 40 --fuel 2 --ifuel 1"
let sf64_is_nan_ok (asg:assignment) (c:circuit) (xs:list lit{length xs = 64})
  : Lemma (requires wfs c xs)
          (ensures (let (c', r) = sf64_is_nan c xs in
                    ext c c' /\ wf c' r /\
                    lval asg c' r == S.f64_is_nan (bval asg c xs))) =
  let frac = S.take 52 xs in
  let hi = S.drop 52 xs in
  let exp = S.take 11 hi in
  take_drop 52 xs;
  take_drop 11 hi;
  split_ok asg c 52 xs;
  split_ok asg c 11 hi;
  bval_bound asg c xs;
  const_bits_ok asg c 11 2047;
  assert_norm (2047 % pow2 11 == 2047);
  eq_bits_ok asg c exp (const_bits 11 2047);
  let (c1, exp_ones) = eq_bits c exp (const_bits 11 2047) in
  ext_wfs c c1 frac; ext_bval asg c c1 frac;
  zeros_ok asg c1 52;
  eq_bits_ok asg c1 frac (zeros 52);
  let (c2, frac_zero) = eq_bits c1 frac (zeros 52) in
  ext_wf c1 c2 exp_ones; ext_lval asg c1 c2 exp_ones;
  lnot_ok asg c2 frac_zero;
  mk_and_ok asg c2 exp_ones (lnot frac_zero);
  let (c3, _) = mk_and c2 exp_ones (lnot frac_zero) in
  ext_trans c c1 c2; ext_trans c c2 c3
#pop-options

let sign_bit (xs:list lit{length xs = 64}) : lit =
  take_drop 63 xs;
  match S.drop 63 xs with
  | [b] -> b

let zero_key_bits : list lit = zeros 63 @ [LConst true]

let zero_key_ok (asg:assignment) (c:circuit)
  : Lemma (ensures wfs c zero_key_bits /\ length zero_key_bits == 64 /\
                   bval asg c zero_key_bits == pow2 63) =
  zeros_ok asg c 63;
  FStar.List.Tot.append_length (zeros 63) [LConst true];
  wfs_append c (zeros 63) [LConst true];
  bval_append asg c (zeros 63) [LConst true];
  assert_norm (bval asg c [LConst true] == 1)

let sf64_key (c:circuit) (xs:list lit{length xs = 64}) : circuit & list lit =
  let mag = S.take 63 xs in
  let sign = sign_bit xs in
  let (c1, is_z) = eq_bits c mag (zeros 63) in
  let neg_k = not_bits xs in
  let pos_k = flip_msb xs in
  let (c2, k_nz) = mux_bits c1 sign neg_k pos_k in
  mux_bits c2 is_z zero_key_bits k_nz

#push-options "--z3rlimit 50 --fuel 2 --ifuel 1"
let sf64_key_ok (asg:assignment) (c:circuit) (xs:list lit{length xs = 64})
  : Lemma (requires wfs c xs)
          (ensures (let (c', ks) = sf64_key c xs in
                    ext c c' /\ wfs c' ks /\ length ks == 64 /\
                    bval asg c' ks == S.f64_key (bval asg c xs))) =
  let mag = S.take 63 xs in
  let hi = S.drop 63 xs in
  let sign = sign_bit xs in
  take_drop 63 xs;
  split_ok asg c 63 xs;
  bval_bound asg c xs;
  assert (bval asg c hi == (if lval asg c sign then 1 else 0));
  zeros_ok asg c 63;
  eq_bits_ok asg c mag (zeros 63);
  let (c1, is_z) = eq_bits c mag (zeros 63) in
  ext_wfs c c1 xs; ext_bval asg c c1 xs;
  ext_wf c c1 sign; ext_lval asg c c1 sign;
  not_bits_ok asg c1 xs;
  flip_msb_ok asg c1 xs;
  let neg_k = not_bits xs in
  let pos_k = flip_msb xs in
  mux_bits_ok asg c1 sign neg_k pos_k;
  let (c2, k_nz) = mux_bits c1 sign neg_k pos_k in
  ext_wf c1 c2 is_z; ext_lval asg c1 c2 is_z;
  zero_key_ok asg c2;
  mux_bits_ok asg c2 is_z zero_key_bits k_nz;
  let (c3, _) = mux_bits c2 is_z zero_key_bits k_nz in
  ext_trans c c1 c2; ext_trans c c2 c3
#pop-options

let sfcmp_pred (p:fpred) (c:circuit) (nan ord_eq ord_lt ord_gt:lit) : circuit & lit =
  match p with
  | FFalse -> (c, LConst false)
  | FOeq -> (c, ord_eq)
  | FOgt -> (c, ord_gt)
  | FOge -> mk_or c ord_gt ord_eq
  | FOlt -> (c, ord_lt)
  | FOle -> mk_or c ord_lt ord_eq
  | FOne -> mk_and c (lnot nan) (lnot ord_eq)
  | FOrd -> (c, lnot nan)
  | FUeq -> mk_or c nan ord_eq
  | FUgt -> mk_or c nan ord_gt
  | FUge -> let (c1, ge) = mk_or c ord_gt ord_eq in mk_or c1 nan ge
  | FUlt -> mk_or c nan ord_lt
  | FUle -> let (c1, le) = mk_or c ord_lt ord_eq in mk_or c1 nan le
  | FUne -> mk_or c nan (lnot ord_eq)
  | FUno -> (c, nan)
  | FTrue -> (c, LConst true)

#push-options "--z3rlimit 40 --fuel 1 --ifuel 1"
let sfcmp_pred_ok (asg:assignment) (p:fpred) (c:circuit) (nan ord_eq ord_lt ord_gt:lit)
  : Lemma (requires wf c nan /\ wf c ord_eq /\ wf c ord_lt /\ wf c ord_gt)
          (ensures (let (c', r) = sfcmp_pred p c nan ord_eq ord_lt ord_gt in
                    ext c c' /\ wf c' r /\
                    (let bn = lval asg c nan in
                     let beq = lval asg c ord_eq in
                     let blt = lval asg c ord_lt in
                     let bgt = lval asg c ord_gt in
                     lval asg c' r ==
                       (match p with
                        | FFalse -> false
                        | FOeq -> beq
                        | FOgt -> bgt
                        | FOge -> bgt || beq
                        | FOlt -> blt
                        | FOle -> blt || beq
                        | FOne -> not bn && not beq
                        | FOrd -> not bn
                        | FUeq -> bn || beq
                        | FUgt -> bn || bgt
                        | FUge -> bn || bgt || beq
                        | FUlt -> bn || blt
                        | FUle -> bn || blt || beq
                        | FUne -> bn || not beq
                        | FUno -> bn
                        | FTrue -> true)))) =
  match p with
  | FFalse | FOeq | FOgt | FOlt | FUno | FTrue -> ()
  | FOrd -> lnot_ok asg c nan
  | FOge -> mk_or_ok asg c ord_gt ord_eq
  | FOle -> mk_or_ok asg c ord_lt ord_eq
  | FOne -> lnot_ok asg c nan; lnot_ok asg c ord_eq; mk_and_ok asg c (lnot nan) (lnot ord_eq)
  | FUeq -> mk_or_ok asg c nan ord_eq
  | FUgt -> mk_or_ok asg c nan ord_gt
  | FUlt -> mk_or_ok asg c nan ord_lt
  | FUne -> lnot_ok asg c ord_eq; mk_or_ok asg c nan (lnot ord_eq)
  | FUge ->
    mk_or_ok asg c ord_gt ord_eq;
    let (c1, ge) = mk_or c ord_gt ord_eq in
    ext_wf c c1 nan; ext_lval asg c c1 nan;
    mk_or_ok asg c1 nan ge;
    let (c2, _) = mk_or c1 nan ge in ext_trans c c1 c2
  | FUle ->
    mk_or_ok asg c ord_lt ord_eq;
    let (c1, le) = mk_or c ord_lt ord_eq in
    ext_wf c c1 nan; ext_lval asg c c1 nan;
    mk_or_ok asg c1 nan le;
    let (c2, _) = mk_or c1 nan le in ext_trans c c1 c2
#pop-options

let sfcmp_flags (c:circuit) (xb yb:list lit{length xb = 64 /\ length yb = 64})
  : circuit & lit & lit & lit & lit =
  let (c1, nx) = sf64_is_nan c xb in
  let (c2, ny) = sf64_is_nan c1 yb in
  let (c3, nan) = mk_or c2 nx ny in
  let (c4, kx) = sf64_key c3 xb in
  let (c5, ky) = sf64_key c4 yb in
  let (c6, keq) = eq_bits c5 kx ky in
  let (c7, klt) = ult_word c6 kx ky in
  let (c8, kgt) = ult_word c7 ky kx in
  let (c9, ord_eq) = mk_and c8 (lnot nan) keq in
  let (c10, ord_lt) = mk_and c9 (lnot nan) klt in
  let (c11, ord_gt) = mk_and c10 (lnot nan) kgt in
  (c11, nan, ord_eq, ord_lt, ord_gt)

#push-options "--z3rlimit 60 --fuel 1 --ifuel 1"
let sfcmp_flags_ok (asg:assignment) (c:circuit) (xb yb:list lit{length xb = 64 /\ length yb = 64})
  : Lemma (requires wfs c xb /\ wfs c yb)
          (ensures (let (c', nan, ord_eq, ord_lt, ord_gt) = sfcmp_flags c xb yb in
                    let a = bval asg c xb in
                    let b = bval asg c yb in
                    let bn = S.f64_is_nan a || S.f64_is_nan b in
                    ext c c' /\ wf c' nan /\ wf c' ord_eq /\ wf c' ord_lt /\ wf c' ord_gt /\
                    lval asg c' nan == bn /\
                    lval asg c' ord_eq == (not bn && S.f64_key a = S.f64_key b) /\
                    lval asg c' ord_lt == (not bn && S.f64_key a < S.f64_key b) /\
                    lval asg c' ord_gt == (not bn && S.f64_key a > S.f64_key b))) =
  sf64_is_nan_ok asg c xb;
  let (c1, nx) = sf64_is_nan c xb in
  ext_wfs c c1 yb; ext_bval asg c c1 yb;
  sf64_is_nan_ok asg c1 yb;
  let (c2, ny) = sf64_is_nan c1 yb in
  ext_wf c1 c2 nx; ext_lval asg c1 c2 nx;
  mk_or_ok asg c2 nx ny;
  let (c3, nan) = mk_or c2 nx ny in
  ext_trans c c1 c2; ext_trans c c2 c3;
  ext_wfs c c3 xb; ext_bval asg c c3 xb;
  sf64_key_ok asg c3 xb;
  let (c4, kx) = sf64_key c3 xb in
  ext_trans c c3 c4;
  ext_wfs c c4 yb; ext_bval asg c c4 yb;
  sf64_key_ok asg c4 yb;
  let (c5, ky) = sf64_key c4 yb in
  ext_wfs c4 c5 kx; ext_bval asg c4 c5 kx;
  eq_bits_ok asg c5 kx ky;
  let (c6, keq) = eq_bits c5 kx ky in
  ext_wfs c5 c6 kx; ext_bval asg c5 c6 kx;
  ext_wfs c5 c6 ky; ext_bval asg c5 c6 ky;
  ult_word_ok asg c6 kx ky;
  let (c7, klt) = ult_word c6 kx ky in
  ext_wfs c6 c7 kx; ext_bval asg c6 c7 kx;
  ext_wfs c6 c7 ky; ext_bval asg c6 c7 ky;
  ult_word_ok asg c7 ky kx;
  let (c8, kgt) = ult_word c7 ky kx in
  ext_trans c3 c4 c5; ext_trans c3 c5 c6; ext_trans c3 c6 c7; ext_trans c3 c7 c8;
  ext_trans c6 c7 c8;
  ext_wf c3 c8 nan; ext_lval asg c3 c8 nan;
  ext_wf c6 c8 keq; ext_lval asg c6 c8 keq;
  ext_wf c7 c8 klt; ext_lval asg c7 c8 klt;
  lnot_ok asg c8 nan;
  mk_and_ok asg c8 (lnot nan) keq;
  let (c9, ord_eq) = mk_and c8 (lnot nan) keq in
  ext_wf c8 c9 (lnot nan); ext_lval asg c8 c9 (lnot nan);
  ext_wf c8 c9 klt; ext_lval asg c8 c9 klt;
  mk_and_ok asg c9 (lnot nan) klt;
  let (c10, ord_lt) = mk_and c9 (lnot nan) klt in
  ext_wf c9 c10 (lnot nan); ext_lval asg c9 c10 (lnot nan);
  ext_wf c8 c9 kgt; ext_wf c9 c10 kgt;
  ext_lval asg c8 c9 kgt; ext_lval asg c9 c10 kgt;
  mk_and_ok asg c10 (lnot nan) kgt;
  let (c11, ord_gt) = mk_and c10 (lnot nan) kgt in
  ext_trans c8 c9 c10; ext_trans c8 c10 c11; ext_trans c9 c10 c11;
  ext_trans c c3 c8; ext_trans c c8 c11;
  ext_wf c8 c11 nan; ext_lval asg c8 c11 nan;
  ext_wf c9 c11 ord_eq; ext_lval asg c9 c11 ord_eq;
  ext_wf c10 c11 ord_lt; ext_lval asg c10 c11 ord_lt
#pop-options

let sfcmp (p:fpred) (c:circuit) (x y:sscalar{length x.bits = 64 /\ length y.bits = 64}) : circuit & sscalar =
  let (c1, nan, ord_eq, ord_lt, ord_gt) = sfcmp_flags c x.bits y.bits in
  let (c2, bit) = sfcmp_pred p c1 nan ord_eq ord_lt ord_gt in
  let (c3, pois) = mk_or c2 x.poison y.poison in
  (c3, { bits = [bit]; poison = pois })

let bval_one (asg:assignment) (c:circuit) (b:lit)
  : Lemma (requires wf c b) (ensures wfs c [b] /\ length [b] == 1 /\ bval asg c [b] == b2n (lval asg c b)) = ()

#push-options "--z3rlimit 120 --fuel 1 --ifuel 1"
let sfcmp_ok (asg:assignment) (p:fpred) (c:circuit)
             (x y:sscalar{length x.bits = 64 /\ length y.bits = 64})
  : Lemma (requires sc_ok c x /\ sc_ok c y)
          (ensures (let (c', r) = sfcmp p c x y in
                    ext c c' /\ sc_ok c' r /\ length r.bits == 1 /\
                    sc_val asg c' r ==
                      (match sc_val asg c x, sc_val asg c y with
                       | Some a, Some b -> Some (S.fcmp_scalar p a b)
                       | _, _ -> None))) =
  sfcmp_flags_ok asg c x.bits y.bits;
  let (c1, nan, ord_eq, ord_lt, ord_gt) = sfcmp_flags c x.bits y.bits in
  sfcmp_pred_ok asg p c1 nan ord_eq ord_lt ord_gt;
  let (c2, bit) = sfcmp_pred p c1 nan ord_eq ord_lt ord_gt in
  ext_trans c c1 c2;
  ext_wf c c2 x.poison; ext_lval asg c c2 x.poison;
  ext_wf c c2 y.poison; ext_lval asg c c2 y.poison;
  mk_or_ok asg c2 x.poison y.poison;
  let (c3, _) = mk_or c2 x.poison y.poison in
  ext_trans c c2 c3;
  ext_wf c2 c3 bit; ext_lval asg c2 c3 bit;
  bval_one asg c3 bit
#pop-options
