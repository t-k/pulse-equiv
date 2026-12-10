(* Symbolic CRC instructions (PEquiv.Sem.crc_scalar): per data bit, one xor gate for the feedback
   and one per set bit of the polynomial; the shift is wiring. Proved to compute, under every
   assignment, what the semantics computes. *)
module PEquiv.Sym.Crc

open FStar.List.Tot
open PEquiv.Circuit
open PEquiv.Circuit.Word
open PEquiv.Sym.Scalar
module S = PEquiv.Sem
module M = FStar.Math.Lemmas

let mod_step (p:nat) (w:pos) : Lemma (p % pow2 w == p % 2 + 2 * ((p / 2) % pow2 (w - 1))) =
  M.pow2_double_mult (w - 1);
  M.modulo_division_lemma p 2 (pow2 (w - 1));
  M.modulo_modulo_lemma p 2 (pow2 (w - 1));
  M.euclidean_division_definition (p % pow2 w) 2

(* The polynomial masked by the feedback bit: bit j is fb where the polynomial has a one and
   false elsewhere. *)
let rec poly_mask (w:nat) (p:nat) (fb:lit) : Tot (list lit) (decreases w) =
  if w = 0 then [] else (if p % 2 = 1 then fb else LConst false) :: poly_mask (w - 1) (p / 2) fb

let rec poly_mask_ok (asg:assignment) (c:circuit) (w:nat) (p:nat) (fb:lit)
  : Lemma (requires wf c fb)
          (ensures wfs c (poly_mask w p fb) /\ length (poly_mask w p fb) == w /\
                   bval asg c (poly_mask w p fb) == (if lval asg c fb then p % pow2 w else 0))
          (decreases w) =
  if w = 0 then ()
  else begin
    poly_mask_ok asg c (w - 1) (p / 2) fb;
    mod_step p w
  end

let rec bxor_zero (w:nat) (a:nat)
  : Lemma (ensures S.bitwise (fun x y -> x <> y) w a 0 == a % pow2 w) (decreases w) =
  if w = 0 then ()
  else begin
    bxor_zero (w - 1) (a / 2);
    mod_step a w
  end

(* One data bit: the state shifts right and takes the polynomial when its low bit differs from
   the data bit. *)
let crc_step (p:nat) (c:circuit) (s:list lit) (d:lit) : circuit & list lit =
  match s with
  | [] -> (c, [])
  | s0 :: st ->
    let (c1, fb) = mk_xor c s0 d in
    bop_bits BXor c1 (st @ [LConst false]) (poly_mask (length s) p fb)

let crc_bit (p:nat) (cv:nat) (d:bool) : nat =
  if (cv % 2 = 1) <> d then S.bxor 32 (cv / 2) p else cv / 2

#push-options "--z3rlimit 40"
let crc_step_ok (asg:assignment) (p:nat) (c:circuit) (s:list lit) (d:lit)
  : Lemma (requires wfs c s /\ wf c d /\ length s == 32 /\ p < pow2 32)
          (ensures (let (c', r) = crc_step p c s d in
                    ext c c' /\ wfs c' r /\ length r == 32 /\
                    bval asg c' r == crc_bit p (bval asg c s) (lval asg c d))) =
  match s with
  | s0 :: st ->
    let (c1, fb) = mk_xor c s0 d in
    mk_xor_ok asg c s0 d;
    ext_wfs c c1 st; ext_bval asg c c1 st;
    let sh = st @ [LConst false] in
    wfs_append c1 st [LConst false];
    bval_append asg c1 st [LConst false];
    append_length st [LConst false];
    poly_mask_ok asg c1 32 p fb;
    M.small_mod p (pow2 32);
    bop_bits_ok asg BXor c1 sh (poly_mask 32 p fb);
    let (c2, r) = bop_bits BXor c1 sh (poly_mask 32 p fb) in
    ext_trans c c1 c2;
    let cv = bval asg c s in
    let hi = bval asg c st in
    assert (cv == b2n (lval asg c s0) + 2 * hi);
    assert (cv % 2 = 1 <==> lval asg c s0);
    assert (cv / 2 == hi);
    assert (bval asg c1 sh == hi);
    bval_bound asg c st;
    M.pow2_double_mult 31;
    bitwise_ext (bop_fn BXor) (fun x y -> x <> y) 32 hi (bval asg c1 (poly_mask 32 p fb));
    bxor_zero 32 hi;
    M.small_mod hi (pow2 32)
#pop-options

(* The low bit and the rest of a number written as a bit and a half. Stated on its own so that
   the inductive step below does not have to find it among the circuit facts. *)
let low_bit_split (b:bool) (h:nat)
  : Lemma (((b2n b + 2 * h) % 2 = 1 <==> b) /\ (b2n b + 2 * h) / 2 == h) = ()

let rec crc_bits (p:nat) (c:circuit) (s:list lit) (ds:list lit) : Tot (circuit & list lit) (decreases ds) =
  match ds with
  | [] -> (c, s)
  | d :: dt ->
    let (c1, s1) = crc_step p c s d in
    crc_bits p c1 s1 dt

let rec crc_bits_ok (asg:assignment) (p:nat) (c:circuit) (s:list lit) (ds:list lit)
  : Lemma (requires wfs c s /\ wfs c ds /\ length s == 32 /\ p < pow2 32)
          (ensures (let (c', r) = crc_bits p c s ds in
                    ext c c' /\ wfs c' r /\ length r == 32 /\
                    bval asg c' r == S.crc_feed p (bval asg c s) (bval asg c ds) (length ds)))
          (decreases ds) =
  match ds with
  | [] -> ()
  | d :: dt ->
    crc_step_ok asg p c s d;
    let (c1, s1) = crc_step p c s d in
    ext_wfs c c1 dt; ext_bval asg c c1 dt;
    crc_bits_ok asg p c1 s1 dt;
    let (c2, _) = crc_bits p c1 s1 dt in
    ext_trans c c1 c2;
    let dv = bval asg c ds in
    assert (dv == b2n (lval asg c d) + 2 * bval asg c dt);
    low_bit_split (lval asg c d) (bval asg c dt)

(* The instruction on scalars: the low 32 bits of the accumulator, the low n bits of the data,
   and the 32-bit result zero-extended to the accumulator's width. A polynomial wider than 32
   bits is refused (the translator writes only the two 32-bit ones). *)
let scrc (p:nat) (wr:pos) (n:nat) (c:circuit) (x y:sscalar) : option (circuit & sscalar) =
  if wr < 32 || p >= pow2 32 || n > length y.bits then None
  else
    let (c1, pin) = mk_or c x.poison y.poison in
    let (c2, r) = crc_bits p c1 (S.take 32 x.bits) (S.take n y.bits) in
    Some (c2, { bits = zext_word wr r; poison = pin })

#push-options "--z3rlimit 40"
let scrc_ok (asg:assignment) (p:nat) (wr:pos) (wd:nat) (n:nat) (c:circuit) (x y:sscalar)
  : Lemma (requires sc_wf c wr x /\ sc_wf c wd y)
          (ensures (match scrc p wr n c x y with
                    | None -> True
                    | Some (c', r) ->
                      ext c c' /\ sc_wf c' wr r /\
                      sc_val asg c' r ==
                      S.lift2 (fun a b -> Some (S.crc_scalar p n a b)) (sc_val asg c x) (sc_val asg c y))) =
  if wr < 32 || p >= pow2 32 || n > length y.bits then ()
  else begin
    mk_or_ok asg c x.poison y.poison;
    let (c1, pin) = mk_or c x.poison y.poison in
    ext_wfs c c1 x.bits; ext_bval asg c c1 x.bits;
    ext_wfs c c1 y.bits; ext_bval asg c c1 y.bits;
    split_ok asg c1 32 x.bits;
    split_ok asg c1 n y.bits;
    take_drop n y.bits; take_drop 32 x.bits;
    let xs = S.take 32 x.bits in
    let ys = S.take n y.bits in
    crc_bits_ok asg p c1 xs ys;
    let (c2, r) = crc_bits p c1 xs ys in
    ext_trans c c1 c2;
    ext_wf c1 c2 pin; ext_lval asg c1 c2 pin;
    zext_word_ok asg c2 wr r
  end
#pop-options

(* Every instruction the translator writes gets a circuit: an accumulator of at least 32 bits, a
   32-bit polynomial and no more bits fed than the data has. *)
let scrc_some (p:nat) (wr:pos) (n:nat) (c:circuit) (x y:sscalar)
  : Lemma (requires wr >= 32 /\ p < pow2 32 /\ n <= length y.bits)
          (ensures Some? (scrc p wr n c x y)) = ()
