(* Rewiring operations on words: they add no gates, only move literals.
   Truncation, zero extension and shifts by a constant are all of this kind. *)
module PEquiv.Circuit.Word

open FStar.List.Tot
open PEquiv.Circuit
module S = PEquiv.Sem

let rec zeros (n:nat) : list lit = if n = 0 then [] else LConst false :: zeros (n - 1)

let rec zeros_ok (asg:assignment) (c:circuit) (n:nat)
  : Lemma (wfs c (zeros n) /\ length (zeros n) == n /\ bval asg c (zeros n) == 0) =
  if n = 0 then () else zeros_ok asg c (n - 1)

let rec wfs_append (c:circuit) (xs ys:list lit)
  : Lemma (wfs c (xs @ ys) == (wfs c xs && wfs c ys)) =
  match xs with
  | [] -> ()
  | _ :: tl -> wfs_append c tl ys

let rec bval_append (asg:assignment) (c:circuit) (xs ys:list lit)
  : Lemma (bval asg c (xs @ ys) == bval asg c xs + pow2 (length xs) * bval asg c ys) =
  match xs with
  | [] -> ()
  | _ :: tl ->
    bval_append asg c tl ys;
    FStar.Math.Lemmas.pow2_double_mult (length tl);
    FStar.Math.Lemmas.paren_mul_right 2 (pow2 (length tl)) (bval asg c ys)

let rec take_drop (#a:Type) (n:nat) (l:list a)
  : Lemma (requires n <= length l)
          (ensures S.take n l @ S.drop n l == l /\ length (S.take n l) == n /\
                   length (S.drop n l) == length l - n) =
  if n = 0 then () else match l with | _ :: t -> take_drop (n - 1) t

let split_ok (asg:assignment) (c:circuit) (n:nat) (xs:list lit)
  : Lemma (requires wfs c xs /\ n <= length xs)
          (ensures wfs c (S.take n xs) /\ wfs c (S.drop n xs) /\
                   bval asg c (S.take n xs) == bval asg c xs % pow2 n /\
                   bval asg c (S.drop n xs) == bval asg c xs / pow2 n) =
  take_drop n xs;
  wfs_append c (S.take n xs) (S.drop n xs);
  bval_append asg c (S.take n xs) (S.drop n xs);
  bval_bound asg c (S.take n xs);
  let lo = bval asg c (S.take n xs) in
  let hi = bval asg c (S.drop n xs) in
  FStar.Math.Lemmas.lemma_mod_plus lo hi (pow2 n);
  FStar.Math.Lemmas.small_mod lo (pow2 n);
  FStar.Math.Lemmas.lemma_div_plus lo hi (pow2 n);
  FStar.Math.Lemmas.small_div lo (pow2 n)

(* trunc to n bits *)
let trunc_word (n:nat) (xs:list lit) : list lit = S.take n xs

(* zext from length xs to n bits *)
let zext_word (n:nat) (xs:list lit) : list lit =
  if n >= length xs then xs @ zeros (n - length xs) else xs

let zext_word_ok (asg:assignment) (c:circuit) (n:nat) (xs:list lit)
  : Lemma (requires wfs c xs /\ n >= length xs)
          (ensures wfs c (zext_word n xs) /\ length (zext_word n xs) == n /\
                   bval asg c (zext_word n xs) == bval asg c xs) =
  let k = n - length xs in
  zeros_ok asg c k;
  wfs_append c xs (zeros k);
  bval_append asg c xs (zeros k);
  append_length xs (zeros k)

(* Logical shift right by a constant below the width. *)
let lshr_const (n:nat) (xs:list lit) : list lit = S.drop n xs @ zeros n

let lshr_const_ok (asg:assignment) (c:circuit) (n:nat) (xs:list lit)
  : Lemma (requires wfs c xs /\ n <= length xs)
          (ensures wfs c (lshr_const n xs) /\ length (lshr_const n xs) == length xs /\
                   bval asg c (lshr_const n xs) == bval asg c xs / pow2 n) =
  split_ok asg c n xs;
  take_drop n xs;
  zeros_ok asg c n;
  wfs_append c (S.drop n xs) (zeros n);
  bval_append asg c (S.drop n xs) (zeros n);
  append_length (S.drop n xs) (zeros n)

(* Shift left by a constant below the width; the bits shifted out are dropped. *)
let shl_const (n:nat) (xs:list lit) : list lit = S.take (length xs) (zeros n @ xs)

let shl_const_ok (asg:assignment) (c:circuit) (n:nat) (xs:list lit)
  : Lemma (requires wfs c xs)
          (ensures wfs c (shl_const n xs) /\ length (shl_const n xs) == length xs /\
                   bval asg c (shl_const n xs) == (bval asg c xs * pow2 n) % pow2 (length xs)) =
  zeros_ok asg c n;
  wfs_append c (zeros n) xs;
  bval_append asg c (zeros n) xs;
  append_length (zeros n) xs;
  split_ok asg c (length xs) (zeros n @ xs);
  take_drop (length xs) (zeros n @ xs)

(* ---- comparisons ---- *)

let ult_word (c:circuit) (xs ys:list lit) : circuit & lit =
  let (c', _, co) = sub_word c xs ys in
  (c', lnot co)

let ult_word_ok (asg:assignment) (c:circuit) (xs ys:list lit)
  : Lemma (requires wfs c xs /\ wfs c ys /\ length xs == length ys)
          (ensures (let (c', r) = ult_word c xs ys in
                    ext c c' /\ wf c' r /\ lval asg c' r == (bval asg c xs < bval asg c ys))) =
  sub_word_ok asg c xs ys;
  let (c', _, co) = sub_word c xs ys in
  lnot_ok asg c' co

(* Inverting the top bit maps signed order onto unsigned order. *)
let flip_msb (xs:list lit) : list lit =
  if length xs = 0 then xs
  else
    match S.drop (length xs - 1) xs with
    | [m] -> S.take (length xs - 1) xs @ [lnot m]
    | _ -> xs

let flip_msb_ok (asg:assignment) (c:circuit) (xs:list lit)
  : Lemma (requires wfs c xs /\ length xs > 0)
          (ensures wfs c (flip_msb xs) /\ length (flip_msb xs) == length xs /\
                   bval asg c (flip_msb xs) ==
                   S.to_signed (length xs) (bval asg c xs) + pow2 (length xs - 1)) =
  let w = length xs in
  let lo = S.take (w - 1) xs in
  take_drop (w - 1) xs;
  split_ok asg c (w - 1) xs;
  bval_bound asg c xs;
  bval_bound asg c lo;
  FStar.Math.Lemmas.small_mod (bval asg c xs) (pow2 w);
  match S.drop (w - 1) xs with
  | [m] ->
    wfs_append c lo [m];
    bval_append asg c lo [m];
    lnot_ok asg c m;
    wfs_append c lo [lnot m];
    bval_append asg c lo [lnot m];
    append_length lo [lnot m]

let slt_word (c:circuit) (xs ys:list lit) : circuit & lit =
  ult_word c (flip_msb xs) (flip_msb ys)

let slt_word_ok (asg:assignment) (c:circuit) (xs ys:list lit)
  : Lemma (requires wfs c xs /\ wfs c ys /\ length xs == length ys /\ length xs > 0)
          (ensures (let (c', r) = slt_word c xs ys in
                    let w = length xs in
                    ext c c' /\ wf c' r /\
                    lval asg c' r == (S.to_signed w (bval asg c xs) < S.to_signed w (bval asg c ys)))) =
  flip_msb_ok asg c xs;
  flip_msb_ok asg c ys;
  ult_word_ok asg c (flip_msb xs) (flip_msb ys)
