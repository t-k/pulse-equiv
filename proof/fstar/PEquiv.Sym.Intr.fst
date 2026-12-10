(* Symbolic llvm.bswap, llvm.ctpop, llvm.abs, llvm.ucmp/scmp and llvm.fshl/fshr,
   each proved to compute, under every assignment, what the scalar function of
   PEquiv.Sem computes. *)
module PEquiv.Sym.Intr

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Circuit.Word
open PEquiv.Circuit.Arith
open PEquiv.Circuit.Shift
open PEquiv.Sym.Scalar
module S = PEquiv.Sem
module M = FStar.Math.Lemmas

(* ---- bswap: the bytes in reverse order, wiring only ---- *)

let rec bswap_bits (nb:nat) (xs:list lit) : Tot (list lit) (decreases nb) =
  if nb = 0 then [] else bswap_bits (nb - 1) (S.drop 8 xs) @ S.take 8 xs

let rec bswap_bits_ok (asg:assignment) (c:circuit) (nb:nat) (xs:list lit)
  : Lemma (requires wfs c xs /\ length xs == 8 * nb)
          (ensures wfs c (bswap_bits nb xs) /\ length (bswap_bits nb xs) == 8 * nb /\
                   bval asg c (bswap_bits nb xs) == S.bswap_nat nb (bval asg c xs))
          (decreases nb) =
  if nb = 0 then ()
  else begin
    take_drop 8 xs;
    split_ok asg c 8 xs;
    let lo = S.take 8 xs in
    let hi = S.drop 8 xs in
    bswap_bits_ok asg c (nb - 1) hi;
    let r = bswap_bits (nb - 1) hi in
    wfs_append c r lo;
    bval_append asg c r lo;
    append_length r lo;
    assert_norm (pow2 8 == 256)
  end

let sbswap (c:circuit) (x:sscalar) : circuit & sscalar =
  (c, { bits = bswap_bits (length x.bits / 8) x.bits; poison = x.poison })

let mult16_div8 (w:nat) : Lemma (requires w % 16 = 0) (ensures 8 * (w / 8) == w) =
  M.euclidean_division_definition w 16;
  M.lemma_div_plus 0 (2 * (w / 16)) 8

let sbswap_ok (asg:assignment) (w:pos) (c:circuit) (x:sscalar)
  : Lemma (requires sc_wf c w x /\ w % 16 = 0)
          (ensures (let (c', r) = sbswap c x in
                    ext c c' /\ sc_wf c' w r /\
                    sc_val asg c' r == S.lift1 (S.un_scalar Bswap w) (sc_val asg c x))) =
  mult16_div8 w;
  bswap_bits_ok asg c (w / 8) x.bits

(* ---- ctpop: add the bits one at a time into a w-bit counter ---- *)

let rec pop_acc (c:circuit) (acc xs:list lit) : Tot (circuit & list lit) (decreases xs) =
  match xs with
  | [] -> (c, acc)
  | x :: tl ->
    let (c1, s, _) = add_bits c acc (zeros (length acc)) x in
    pop_acc c1 s tl

let popcount_cons (asg:assignment) (c:circuit) (x:lit) (tl:list lit)
  : Lemma (S.popcount (length (x :: tl)) (bval asg c (x :: tl)) ==
           b2n (lval asg c x) + S.popcount (length tl) (bval asg c tl)) =
  let b = b2n (lval asg c x) in
  let t = bval asg c tl in
  M.lemma_mod_plus b t 2;
  M.small_mod b 2;
  M.lemma_div_plus b t 2;
  M.small_div b 2

let rec pop_acc_ok (asg:assignment) (c:circuit) (acc xs:list lit)
  : Lemma (requires wfs c acc /\ wfs c xs /\ bval asg c acc + length xs < pow2 (length acc))
          (ensures (let (c', rs) = pop_acc c acc xs in
                    ext c c' /\ wfs c' rs /\ length rs == length acc /\
                    bval asg c' rs == bval asg c acc + S.popcount (length xs) (bval asg c xs)))
          (decreases xs) =
  match xs with
  | [] -> ()
  | x :: tl ->
    let n = length acc in
    zeros_ok asg c n;
    add_bits_ok asg c acc (zeros n) x;
    let (c1, s, co) = add_bits c acc (zeros n) x in
    (* No carry out: the count stays below 2^n. Stated so the query does not rest on the solver
       finding it (it used most of the default rlimit). *)
    assert (bval asg c (zeros n) == 0);
    (if lval asg c1 co then assert (pow2 n * b2n (lval asg c1 co) == pow2 n)
     else assert (pow2 n * b2n (lval asg c1 co) == 0));
    assert (bval asg c1 s == bval asg c acc + b2n (lval asg c x));
    assert (length s == n /\ bval asg c1 s + length tl < pow2 n);
    ext_wfs c c1 tl; ext_bval asg c c1 tl;
    pop_acc_ok asg c1 s tl;
    let (c2, rs) = pop_acc c1 s tl in
    ext_trans c c1 c2;
    popcount_cons asg c x tl;
    assert (bval asg c2 rs == bval asg c1 s + S.popcount (length tl) (bval asg c tl))

let sctpop (c:circuit) (x:sscalar) : circuit & sscalar =
  let (c', rs) = pop_acc c (zeros (length x.bits)) x.bits in
  (c', { bits = rs; poison = x.poison })

let sctpop_ok (asg:assignment) (w:pos) (c:circuit) (x:sscalar)
  : Lemma (requires sc_wf c w x)
          (ensures (let (c', r) = sctpop c x in
                    ext c c' /\ sc_wf c' w r /\
                    sc_val asg c' r == S.lift1 (S.un_scalar Ctpop w) (sc_val asg c x))) =
  zeros_ok asg c w;
  lt_pow2 w;
  pop_acc_ok asg c (zeros w) x.bits;
  let (c', _) = pop_acc c (zeros w) x.bits in
  ext_wf c c' x.poison; ext_lval asg c c' x.poison

(* ---- abs: negate when the sign bit is set; the most negative value is
   poison when is_int_min_poison is set ---- *)

let sabs (p:bool) (c:circuit) (x:sscalar) : circuit & sscalar =
  let w = length x.bits in
  let (c1, ng, _) = sub_word c (zeros w) x.bits in
  let (c2, rs) = mux_bits c1 (msb x.bits) ng x.bits in
  let (c3, is_min) = eq_bits c2 x.bits (smin_bits w) in
  finish c3 x.poison (flag p is_min) rs

let abs_arith (w:pos) (a:nat)
  : Lemma (requires a < pow2 w)
          (ensures (let sa = S.to_signed w a in
                    (sa < 0 ==> (0 - a) % pow2 w == (if sa = - (pow2 (w - 1)) then a else - sa)) /\
                    (sa >= 0 ==> a == sa))) =
  M.small_mod a (pow2 w);
  M.pow2_double_mult (w - 1);
  if a = 0 then () else begin
    M.lemma_mod_plus (pow2 w - a) (-1) (pow2 w);
    M.small_mod (pow2 w - a) (pow2 w)
  end

#push-options "--z3rlimit 80"
let sabs_ok (asg:assignment) (p:bool) (w:pos) (c:circuit) (x:sscalar)
  : Lemma (requires sc_wf c w x)
          (ensures (let (c', r) = sabs p c x in
                    ext c c' /\ sc_wf c' w r /\
                    sc_val asg c' r == S.lift1 (S.un_scalar (Abs p) w) (sc_val asg c x))) =
  let xs = x.bits in
  let a = bval asg c xs in
  bval_bound asg c xs;
  zeros_ok asg c w;
  sub_word_ok asg c (zeros w) xs;
  let (c1, ng, _) = sub_word c (zeros w) xs in
  msb_ok asg c xs;
  ext_wf c c1 (msb xs); ext_lval asg c c1 (msb xs);
  ext_wfs c c1 xs; ext_bval asg c c1 xs;
  mux_bits_ok asg c1 (msb xs) ng xs;
  let (c2, rs) = mux_bits c1 (msb xs) ng xs in
  ext_trans c c1 c2;
  ext_wfs c c2 xs; ext_bval asg c c2 xs;
  limits_ok asg c2 w;
  eq_bits_ok asg c2 xs (smin_bits w);
  let (c3, is_min) = eq_bits c2 xs (smin_bits w) in
  ext_trans c c2 c3;
  ext_wfs c2 c3 rs; ext_bval asg c2 c3 rs;
  ext_wf c c3 x.poison; ext_lval asg c c3 x.poison;
  finish_ok asg c3 w x.poison (flag p is_min) rs;
  let (c4, _) = finish c3 x.poison (flag p is_min) rs in
  ext_trans c c3 c4;
  abs_arith w a;
  M.small_mod a (pow2 w);
  M.pow2_double_mult (w - 1)
#pop-options

let sun (op:unop) (c:circuit) (x:sscalar) : circuit & sscalar =
  match op with
  | Bswap -> sbswap c x
  | Ctpop -> sctpop c x
  | Abs p -> sabs p c x

let sun_ok (asg:assignment) (op:unop) (w:pos) (c:circuit) (x:sscalar)
  : Lemma (requires sc_wf c w x /\ S.un_width_ok op w)
          (ensures (let (c', r) = sun op c x in
                    ext c c' /\ sc_wf c' w r /\
                    sc_val asg c' r == S.lift1 (S.un_scalar op w) (sc_val asg c x))) =
  match op with
  | Bswap -> sbswap_ok asg w c x
  | Ctpop -> sctpop_ok asg w c x
  | Abs p -> sabs_ok asg p w c x

(* ---- ucmp/scmp: bit 0 says the operands differ, the others that a < b ---- *)

let scmp3 (signed:bool) (wt:pos) (c:circuit) (x y:sscalar) : circuit & sscalar =
  let (c1, pin) = mk_or c x.poison y.poison in
  let (c2, lt) = if signed then slt_word c1 x.bits y.bits else ult_word c1 x.bits y.bits in
  let (c3, ne) = eq_bits c2 x.bits y.bits in
  (c3, { bits = lnot ne :: copies (wt - 1) lt; poison = pin })

#push-options "--z3rlimit 80"
let scmp3_ok (asg:assignment) (signed:bool) (wf:pos) (wt:pos) (c:circuit) (x y:sscalar)
  : Lemma (requires sc_wf c wf x /\ sc_wf c wf y /\ wt >= 2)
          (ensures (let (c', r) = scmp3 signed wt c x y in
                    ext c c' /\ sc_wf c' wt r /\
                    sc_val asg c' r ==
                    S.lift2 (fun p q -> Some (S.cmp3_scalar signed wf wt p q))
                            (sc_val asg c x) (sc_val asg c y))) =
  let a = bval asg c x.bits in
  let b = bval asg c y.bits in
  bval_bound asg c x.bits; bval_bound asg c y.bits;
  M.small_mod a (pow2 wf); M.small_mod b (pow2 wf);
  mk_or_ok asg c x.poison y.poison;
  let (c1, pin) = mk_or c x.poison y.poison in
  ext_wfs c c1 x.bits; ext_bval asg c c1 x.bits;
  ext_wfs c c1 y.bits; ext_bval asg c c1 y.bits;
  (if signed then slt_word_ok asg c1 x.bits y.bits else ult_word_ok asg c1 x.bits y.bits);
  let (c2, lt) = if signed then slt_word c1 x.bits y.bits else ult_word c1 x.bits y.bits in
  ext_trans c c1 c2;
  ext_wfs c c2 x.bits; ext_bval asg c c2 x.bits;
  ext_wfs c c2 y.bits; ext_bval asg c c2 y.bits;
  eq_bits_ok asg c2 x.bits y.bits;
  let (c3, ne) = eq_bits c2 x.bits y.bits in
  ext_trans c c2 c3;
  ext_trans c1 c2 c3;
  ext_wf c2 c3 lt; ext_lval asg c2 c3 lt;
  ext_wf c1 c3 pin; ext_lval asg c1 c3 pin;
  lnot_ok asg c3 ne;
  copies_ok asg c3 (wt - 1) lt;
  M.pow2_double_mult (wt - 1);
  (* signed order is a bijection: equal signed values are equal words *)
  if signed then begin
    flip_msb_ok asg c x.bits;
    flip_msb_ok asg c y.bits
  end
#pop-options

(* ---- fshl/fshr: shift the funnel a:b (2w bits) by c mod w ---- *)

let rec exact_log2 (w:pos) : Tot (option (l:nat{pow2 l == w})) (decreases w) =
  if w = 1 then Some 0
  else if w % 2 = 0 then
    (match exact_log2 (w / 2) with
     | Some l -> Some (l + 1)
     | None -> None)
  else None

(* Only power-of-two widths: then c mod w is the low bits of c. *)
let sfsh (left:bool) (c:circuit) (x y z:sscalar) : option (circuit & sscalar) =
  let w = length x.bits in
  if w = 0 || length y.bits <> w || length z.bits <> w then None
  else match exact_log2 w with
  | None -> None
  | Some l ->
    let (c1, p1) = mk_or c x.poison y.poison in
    let (c2, pin) = mk_or c1 p1 z.poison in
    let funnel = y.bits @ x.bits in
    let amount = S.take l z.bits in
    if left then
      let (c3, rs) = shl_var c2 funnel amount 0 in
      Some (c3, { bits = S.drop w rs; poison = pin })
    else
      let (c3, rs) = lshr_var c2 funnel amount 0 in
      Some (c3, { bits = S.take w rs; poison = pin })

let rec log2_le (l:nat) : Lemma (l < pow2 l) =
  if l = 0 then () else log2_le (l - 1)

#push-options "--z3rlimit 120"
let sfsh_ok (asg:assignment) (left:bool) (w:pos) (c:circuit) (x y z:sscalar)
  : Lemma (requires sc_wf c w x /\ sc_wf c w y /\ sc_wf c w z)
          (ensures (match sfsh left c x y z with
                    | None -> True
                    | Some (c', r) ->
                      ext c c' /\ sc_wf c' w r /\
                      sc_val asg c' r ==
                      S.lift3 (S.fsh_scalar left w) (sc_val asg c x) (sc_val asg c y) (sc_val asg c z))) =
  match exact_log2 w with
  | None -> ()
  | Some l ->
    let a = bval asg c x.bits in
    let b = bval asg c y.bits in
    let s = bval asg c z.bits in
    bval_bound asg c x.bits; bval_bound asg c y.bits; bval_bound asg c z.bits;
    M.small_mod a (pow2 w); M.small_mod b (pow2 w);
    mk_or_ok asg c x.poison y.poison;
    let (c1, p1) = mk_or c x.poison y.poison in
    ext_wf c c1 z.poison; ext_lval asg c c1 z.poison;
    mk_or_ok asg c1 p1 z.poison;
    let (c2, pin) = mk_or c1 p1 z.poison in
    ext_trans c c1 c2;
    let funnel = y.bits @ x.bits in
    wfs_append c y.bits x.bits;
    bval_append asg c y.bits x.bits;
    append_length y.bits x.bits;
    log2_le l;
    take_drop l z.bits;
    split_ok asg c l z.bits;
    let amount = S.take l z.bits in
    ext_wfs c c2 funnel; ext_bval asg c c2 funnel;
    ext_wfs c c2 amount; ext_bval asg c c2 amount;
    assert_norm (pow2 0 == 1);
    let v = b + pow2 w * a in
    assert (bval asg c funnel == v);
    assert (bval asg c amount == s % w);
    M.pow2_plus w w;
    if left then begin
      shl_var_ok asg c2 funnel amount 0;
      let (c3, rs) = shl_var c2 funnel amount 0 in
      ext_trans c c2 c3;
      ext_wf c2 c3 pin; ext_lval asg c2 c3 pin;
      take_drop w rs;
      split_ok asg c3 w rs;
      assert (bval asg c3 rs == (v * pow2 (s % w)) % pow2 (w + w));
      M.pow2_modulo_division_lemma_1 (v * pow2 (s % w)) w (w + w)
    end else begin
      lshr_var_ok asg c2 funnel amount 0;
      let (c3, rs) = lshr_var c2 funnel amount 0 in
      ext_trans c c2 c3;
      ext_wf c2 c3 pin; ext_lval asg c2 c3 pin;
      take_drop w rs;
      split_ok asg c3 w rs
    end
#pop-options
