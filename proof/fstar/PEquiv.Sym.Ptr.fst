(* getelementptr on symbolic pointers, proved against PEquiv.Sem.gep_off.

   A pointer is a 64-bit offset into the buffer with a poison bit. `sz` holds
   the size of the buffer in bytes, as 64 bits. *)
module PEquiv.Sym.Ptr

open FStar.List.Tot
open PEquiv.Circuit
open PEquiv.Circuit.Word
open PEquiv.Circuit.Arith
open PEquiv.Sym.Scalar
module S = PEquiv.Sem
module M = FStar.Math.Lemmas

(* What inbounds forbids: the base or the result past the end of the buffer. *)
let past_end (c:circuit) (sz o r:list lit) : circuit & lit =
  let (c1, a) = ult_word c sz o in
  let (c2, b) = ult_word c1 sz r in
  mk_or c2 a b

let past_end_ok (asg:assignment) (c:circuit) (sz o r:list lit)
  : Lemma (requires wfs c sz /\ wfs c o /\ wfs c r /\ length sz == 64 /\ length o == 64 /\ length r == 64)
          (ensures (let (c', l) = past_end c sz o r in
                    ext c c' /\ wf c' l /\
                    lval asg c' l == (bval asg c o > bval asg c sz || bval asg c r > bval asg c sz))) =
  ult_word_ok asg c sz o;
  let (c1, a) = ult_word c sz o in
  ext_wfs c c1 sz; ext_wfs c c1 r; ext_bval asg c c1 sz; ext_bval asg c c1 r;
  ult_word_ok asg c1 sz r;
  let (c2, b) = ult_word c1 sz r in
  ext_trans c c1 c2; ext_wf c1 c2 a; ext_lval asg c1 c2 a;
  mk_or_ok asg c2 a b;
  let (c3, _) = mk_or c2 a b in
  ext_trans c c2 c3

(* Adds the inbounds check to a poison bit when asked. *)
let with_bounds (inbounds:bool) (c:circuit) (sz o r:list lit) (p:lit) : circuit & lit =
  if inbounds then
    let (c1, out) = past_end c sz o r in
    mk_or c1 p out
  else (c, p)

let with_bounds_ok (asg:assignment) (inbounds:bool) (c:circuit) (sz o r:list lit) (p:lit)
  : Lemma (requires wfs c sz /\ wfs c o /\ wfs c r /\ wf c p /\
                    length sz == 64 /\ length o == 64 /\ length r == 64)
          (ensures (let (c', q) = with_bounds inbounds c sz o r p in
                    ext c c' /\ wf c' q /\
                    lval asg c' q ==
                    (lval asg c p ||
                     (inbounds && (bval asg c o > bval asg c sz || bval asg c r > bval asg c sz))))) =
  if inbounds then begin
    past_end_ok asg c sz o r;
    let (c1, out) = past_end c sz o r in
    ext_wf c c1 p; ext_lval asg c c1 p;
    mk_or_ok asg c1 p out;
    let (c2, _) = mk_or c1 p out in
    ext_trans c c1 c2
  end

(* ---- a constant offset ---- *)

let sgep_const (sz:list lit) (c:circuit) (inbounds:bool) (x:sscalar) (off:nat) : circuit & sscalar =
  if off >= pow2 64 then (c, { bits = x.bits; poison = LConst true })
  else
    let (c1, r, carry) = add_word c x.bits (const_bits 64 off) in
    let (c2, p1) = mk_or c1 x.poison carry in
    let (c3, p) = with_bounds inbounds c2 sz x.bits r p1 in
    (c3, { bits = r; poison = p })

#push-options "--z3rlimit 80"
let sgep_const_ok (asg:assignment) (sz:list lit) (c:circuit) (inbounds:bool) (x:sscalar) (off:nat)
  : Lemma (requires wfs c sz /\ length sz == 64 /\ sc_wf c 64 x)
          (ensures (let (c', y) = sgep_const sz c inbounds x off in
                    ext c c' /\ sc_wf c' 64 y /\
                    sc_val asg c' y ==
                    (match sc_val asg c x with
                     | None -> None
                     | Some o -> S.gep_off (bval asg c sz) inbounds false o (o + off)))) =
  if off >= pow2 64 then ()
  else begin
    let o = bval asg c x.bits in
    bval_bound asg c x.bits;
    const_bits_ok asg c 64 off;
    M.small_mod off (pow2 64);
    add_word_ok asg c x.bits (const_bits 64 off);
    let (c1, r, carry) = add_word c x.bits (const_bits 64 off) in
    ext_wf c c1 x.poison; ext_lval asg c c1 x.poison;
    mk_or_ok asg c1 x.poison carry;
    let (c2, p1) = mk_or c1 x.poison carry in
    ext_trans c c1 c2;
    ext_wfs c c2 sz; ext_bval asg c c2 sz;
    ext_wfs c c2 x.bits; ext_bval asg c c2 x.bits;
    ext_wfs c1 c2 r; ext_bval asg c1 c2 r;
    with_bounds_ok asg inbounds c2 sz x.bits r p1;
    let (c3, _) = with_bounds inbounds c2 sz x.bits r p1 in
    ext_trans c c2 c3;
    ext_wfs c2 c3 r; ext_bval asg c2 c3 r;
    if o + off < pow2 64 then M.small_mod (o + off) (pow2 64)
  end
#pop-options

(* ---- a variable offset ---- *)

(* The offset is read as signed and added in 66 bits; the sum is a 64-bit
   offset exactly when its top two bits are zero. *)
let gep_var_arith (o:nat) (s:int) (r66:nat)
  : Lemma (requires o < pow2 64 /\ - (pow2 63) <= s /\ s < pow2 63 /\ r66 == (o + s % pow2 66) % pow2 66)
          (ensures (r66 / pow2 64 = 0 <==> (0 <= o + s /\ o + s < pow2 64)) /\
                   (r66 / pow2 64 = 0 ==> r66 % pow2 64 == o + s)) =
  assert_norm (pow2 63 == 9223372036854775808);
  assert_norm (pow2 64 == 18446744073709551616);
  assert_norm (pow2 66 == 73786976294838206464);
  M.lemma_mod_add_distr o s (pow2 66);
  if o + s >= 0 then M.small_mod (o + s) (pow2 66)
  else M.lemma_mod_plus (o + s) 1 (pow2 66)

let signed_range (w:pos) (x:nat)
  : Lemma (requires w <= 64)
          (ensures - (pow2 63) <= S.to_signed w x /\ S.to_signed w x < pow2 63) =
  M.pow2_le_compat 63 (w - 1);
  M.pow2_double_mult (w - 1)

let sgep_var (sz:list lit) (c:circuit) (inbounds nuw:bool) (x i:sscalar) : circuit & sscalar =
  let (c1, r66, _) = add_word c (zext_word 66 x.bits) (sext_word 66 i.bits) in
  let r = S.take 64 r66 in
  let (c2, fits) = eq_bits c1 (S.drop 64 r66) (zeros 2) in
  let (c3, p1) = mk_or c2 x.poison i.poison in
  let (c4, p2) = mk_or c3 p1 (lnot fits) in
  let (c5, p3) = if nuw then mk_or c4 p2 (msb i.bits) else (c4, p2) in
  let (c6, p) = with_bounds inbounds c5 sz x.bits r p3 in
  (c6, { bits = r; poison = p })

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
let sgep_var_ok (asg:assignment) (sz:list lit) (c:circuit) (inbounds nuw:bool) (w:pos) (x i:sscalar)
  : Lemma (requires wfs c sz /\ length sz == 64 /\ sc_wf c 64 x /\ sc_wf c w i /\ w <= 64)
          (ensures (let (c', y) = sgep_var sz c inbounds nuw x i in
                    ext c c' /\ sc_wf c' 64 y /\
                    sc_val asg c' y ==
                    (match sc_val asg c x, sc_val asg c i with
                     | Some o, Some iv -> S.gep_off (bval asg c sz) inbounds nuw o (o + S.to_signed w iv)
                     | _ -> None))) =
  let o = bval asg c x.bits in
  let iv = bval asg c i.bits in
  let s = S.to_signed w iv in
  bval_bound asg c x.bits;
  signed_range w iv;
  zext_word_ok asg c 66 x.bits;
  sext_word_ok asg c 66 i.bits;
  add_word_ok asg c (zext_word 66 x.bits) (sext_word 66 i.bits);
  let (c1, r66, _) = add_word c (zext_word 66 x.bits) (sext_word 66 i.bits) in
  let r = S.take 64 r66 in
  split_ok asg c1 64 r66;
  take_drop 64 r66;
  gep_var_arith o s (bval asg c1 r66);
  zeros_ok asg c1 2;
  eq_bits_ok asg c1 (S.drop 64 r66) (zeros 2);
  let (c2, fits) = eq_bits c1 (S.drop 64 r66) (zeros 2) in
  ext_trans c c1 c2;
  ext_wf c c2 x.poison; ext_lval asg c c2 x.poison;
  ext_wf c c2 i.poison; ext_lval asg c c2 i.poison;
  mk_or_ok asg c2 x.poison i.poison;
  let (c3, p1) = mk_or c2 x.poison i.poison in
  ext_wf c2 c3 fits; ext_lval asg c2 c3 fits;
  mk_or_ok asg c3 p1 (lnot fits);
  let (c4, p2) = mk_or c3 p1 (lnot fits) in
  ext_trans c c2 c3; ext_trans c c3 c4;
  msb_ok asg c i.bits;
  ext_wf c c4 (msb i.bits); ext_lval asg c c4 (msb i.bits);
  (if nuw then mk_or_ok asg c4 p2 (msb i.bits));
  let (c5, p3) = if nuw then mk_or c4 p2 (msb i.bits) else (c4, p2) in
  ext_trans c c4 c5;
  ext_trans c1 c2 c3; ext_trans c1 c3 c4; ext_trans c1 c4 c5;
  ext_wfs c c5 sz; ext_bval asg c c5 sz;
  ext_wfs c c5 x.bits; ext_bval asg c c5 x.bits;
  ext_wfs c1 c5 r; ext_bval asg c1 c5 r;
  with_bounds_ok asg inbounds c5 sz x.bits r p3;
  let (c6, _) = with_bounds inbounds c5 sz x.bits r p3 in
  ext_trans c c5 c6;
  ext_wfs c5 c6 r; ext_bval asg c5 c6 r
#pop-options
