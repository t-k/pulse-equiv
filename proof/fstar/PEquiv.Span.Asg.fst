(* The input variables of a span obligation and the assignment that stands for
   a concrete state.

   Variables: bits 0..63 hold the buffer size. Then `l` slots of 65 variables
   for live registers (PEquiv.Span.Live), then `w` window bytes of 8, then the
   freeze choices of both sides, numbered as PEquiv.Inputs.freeze_var does. *)
module PEquiv.Span.Asg

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Sym.Scalar
open PEquiv.Sym.Value
open PEquiv.Sym.Mem
open PEquiv.Inputs
open PEquiv.Span.Live
module S = PEquiv.Sem
module E = PEquiv.Equiv
module M = FStar.Math.Lemmas

let win_base (l:nat) : nat = 64 + 65 * l
let frz_base (l w:nat) : nat = win_base l + 8 * w
let win_var (l:nat) (b j:nat) : nat = win_base l + 8 * b + j

let slot_val (vals:list S.value) (s j:nat) : bool =
  match nth vals s with
  | Some v -> if j = 64 then val_poison v else val_bit v j
  | None -> false

let seg_asg (l w:nat) (n:nat) (vals:list S.value) (m:S.memory) (p:nat) (oa ob:S.oracle) : assignment =
  fun v ->
    if v < 64 then bit_of n v
    else if v < win_base l then slot_val vals ((v - 64) / 65) ((v - 64) % 65)
    else if v < frz_base l w then
      (let t = v - win_base l in bit_of (nth0 m (p + t / 8)) (t % 8))
    else
      (let t = v - frz_base l w in
       bit_of ((if t % 2 = 0 then oa else ob) ((t / 2) / 64)) ((t / 2) % 64))

(* ---- the size ---- *)

let size_var (j:nat) : nat = j

let size_bits (c:circuit) : circuit & list lit = fresh_bits size_var c 64 0

let size_ok (asg:assignment) (c:circuit) (n:nat)
  : Lemma (requires n < pow2 64 /\ (forall (j:nat). j < 64 ==> asg j == bit_of n j))
          (ensures (let (c', nb) = size_bits c in
                    ext c c' /\ wfs c' nb /\ length nb == 64 /\ bval asg c' nb == n)) =
  fresh_bits_ok asg size_var c 64 0;
  word_of_bits asg size_var 64 n

let seg_size (l w:nat) (n:nat) (vals:list S.value) (m:S.memory) (p:nat) (oa ob:S.oracle)
  : Lemma (forall (j:nat). j < 64 ==> seg_asg l w n vals m p oa ob j == bit_of n j) = ()

(* ---- the slots ---- *)

let seg_slot_bit (l w:nat) (n:nat) (vals:list S.value) (m:S.memory) (p:nat) (oa ob:S.oracle) (s j:nat)
  : Lemma (requires s < l /\ j <= 64)
          (ensures seg_asg l w n vals m p oa ob (slot_var s j) == slot_val vals s j) =
  assert (slot_var s j - 64 == j + s * 65);
  assert (slot_var s j < win_base l);
  M.lemma_div_plus j s 65;
  M.small_div j 65;
  M.lemma_mod_plus j s 65;
  M.small_mod j 65

let rec seg_slots (l w:nat) (n:nat) (vals:list S.value) (m:S.memory) (p:nat) (oa ob:S.oracle)
                  (s:nat) (rest:list S.value)
  : Lemma (requires s + length rest <= l /\
                    (forall (i:nat). i < length rest ==> nth vals (s + i) == nth rest i))
          (ensures slots_ok (seg_asg l w n vals m p oa ob) s rest)
          (decreases rest) =
  match rest with
  | [] -> ()
  | v :: tl ->
    let asg = seg_asg l w n vals m p oa ob in
    assert (nth vals (s + 0) == nth rest 0);
    assert (nth vals s == Some v);
    let aux (j:nat) : Lemma (j <= 64 ==> asg (slot_var s j) == (if j = 64 then val_poison v else val_bit v j)) =
      if j <= 64 then seg_slot_bit l w n vals m p oa ob s j in
    Classical.forall_intro aux;
    let shift (i:nat) : Lemma (i < length tl ==> nth vals (s + 1 + i) == nth tl i) =
      if i < length tl then assert (nth vals (s + (i + 1)) == nth rest (i + 1)) in
    Classical.forall_intro shift;
    seg_slots l w n vals m p oa ob (s + 1) tl

(* ---- the window ---- *)

let rec fresh_win (l:nat) (c:circuit) (b k:nat) : Tot (circuit & smem) (decreases k) =
  if k = 0 then (c, [])
  else
    let (c1, x) = fresh_bits (win_var l b) c 8 0 in
    let (c2, rest) = fresh_win l c1 (b + 1) (k - 1) in
    (c2, x :: rest)

let rec nth0_some (m:S.memory) (i:nat)
  : Lemma (requires i < length m) (ensures nth m i == Some (nth0 m i)) (decreases m) =
  match m with
  | _ :: tl -> if i = 0 then () else nth0_some tl (i - 1)

let seg_win_bit (l w:nat) (n:nat) (vals:list S.value) (m:S.memory) (p:nat) (oa ob:S.oracle) (b j:nat)
  : Lemma (requires b < w /\ j < 8)
          (ensures seg_asg l w n vals m p oa ob (win_var l b j) == bit_of (nth0 m (p + b)) j) =
  assert (win_var l b j - win_base l == j + b * 8);
  assert (win_var l b j < frz_base l w);
  M.lemma_div_plus j b 8;
  M.small_div j 8;
  M.lemma_mod_plus j b 8;
  M.small_mod j 8

let fresh_byte_ok (l w:nat) (n:nat) (vals:list S.value) (m:S.memory) (p:nat) (oa ob:S.oracle)
                  (c:circuit) (b:nat)
  : Lemma (requires b < w /\ E.bytes_ok m)
          (ensures (let asg = seg_asg l w n vals m p oa ob in
                    let (c', bx) = fresh_bits (win_var l b) c 8 0 in
                    ext c c' /\ wfs c' bx /\ length bx == 8 /\ bval asg c' bx == nth0 m (p + b))) =
  let asg = seg_asg l w n vals m p oa ob in
  let x = nth0 m (p + b) in
  let aux (j:nat) : Lemma (j < 8 ==> asg (win_var l b j) == bit_of x j) =
    if j < 8 then seg_win_bit l w n vals m p oa ob b j in
  Classical.forall_intro aux;
  nth0_byte m (p + b);
  assert_norm (pow2 8 == 256);
  fresh_bits_ok asg (win_var l b) c 8 0;
  word_of_bits asg (win_var l b) 8 x

let rec fresh_win_ok (l w:nat) (n:nat) (vals:list S.value) (m:S.memory) (p:nat) (oa ob:S.oracle)
                     (c:circuit) (b k:nat)
  : Lemma (requires b + k <= w /\ E.bytes_ok m)
          (ensures (let asg = seg_asg l w n vals m p oa ob in
                    let (c', win) = fresh_win l c b k in
                    ext c c' /\ smem_ok c' win /\ length win == k /\ win_rel asg c' m (p + b) win))
          (decreases k) =
  if k = 0 then ()
  else begin
    let asg = seg_asg l w n vals m p oa ob in
    fresh_byte_ok l w n vals m p oa ob c b;
    let (c1, bx) = fresh_bits (win_var l b) c 8 0 in
    (if p + b < length m then nth0_some m (p + b));
    fresh_win_ok l w n vals m p oa ob c1 (b + 1) (k - 1);
    let (c2, rest) = fresh_win l c1 (b + 1) (k - 1) in
    ext_trans c c1 c2;
    ext_wfs c1 c2 bx; ext_bval asg c1 c2 bx;
    assert (p + (b + 1) == (p + b) + 1)
  end

(* ---- the freeze choices ---- *)

#push-options "--z3rlimit 80"
let seg_orc_word (l w:nat) (n:nat) (vals:list S.value) (m:S.memory) (p:nat) (oa ob:S.oracle)
                 (side:nat{side < 2}) (k ww:nat)
  : Lemma (requires ww <= max_freeze_width)
          (ensures asg_word (seg_asg l w n vals m p oa ob) (freeze_var (frz_base l w) side k) ww 0 ==
                   S.wrap ww (side_orc side oa ob k)) =
  let asg = seg_asg l w n vals m p oa ob in
  let base = frz_base l w in
  let fv = freeze_var base side k in
  let x = side_orc side oa ob k in
  let aux (j:nat) : Lemma (j < ww ==> asg (fv j) == bit_of x j) =
    if j < ww then begin
      let t = 2 * (64 * k + j) + side in
      assert (fv j == base + t);
      assert (t % 2 == side);
      assert (t / 2 == 64 * k + j);
      assert ((64 * k + j) / 64 == k);
      assert ((64 * k + j) % 64 == j)
    end in
  Classical.forall_intro aux;
  asg_word_bits asg fv x ww 0;
  assert_norm (pow2 0 == 1)
#pop-options

let seg_orc (l w:nat) (n:nat) (vals:list S.value) (m:S.memory) (p:nat) (oa ob:S.oracle) (side:nat{side < 2})
  : Lemma (orc_agrees (seg_asg l w n vals m p oa ob) (freeze_var (frz_base l w) side) (side_orc side oa ob)) =
  Classical.forall_intro_2 (Classical.move_requires_2 (seg_orc_word l w n vals m p oa ob side))
