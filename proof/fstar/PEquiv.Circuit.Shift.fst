(* Shifts by a symbolic amount, as barrel shifters: stage k shifts by 2^k when
   bit k of the amount is set. With a constant amount every stage folds away
   and no gate is added. *)
module PEquiv.Circuit.Shift

open FStar.List.Tot
open PEquiv.Circuit
open PEquiv.Circuit.Word
module S = PEquiv.Sem
module M = FStar.Math.Lemmas

(* Logical shift right by any constant; amounts at or past the width give zero. *)
let lshr_n (n:nat) (xs:list lit) : list lit =
  if n >= length xs then zeros (length xs) else lshr_const n xs

let lshr_n_ok (asg:assignment) (c:circuit) (n:nat) (xs:list lit)
  : Lemma (requires wfs c xs)
          (ensures wfs c (lshr_n n xs) /\ length (lshr_n n xs) == length xs /\
                   bval asg c (lshr_n n xs) == bval asg c xs / pow2 n) =
  if n >= length xs then begin
    zeros_ok asg c (length xs);
    bval_bound asg c xs;
    M.pow2_le_compat n (length xs);
    M.small_div (bval asg c xs) (pow2 n)
  end
  else lshr_const_ok asg c n xs

let exp_split (p s t:nat) : Lemma (p * s + (2 * p) * t == p * (s + 2 * t)) =
  M.distributivity_add_right p s (2 * t);
  M.paren_mul_right 2 p t;
  M.paren_mul_right p 2 t

let shr_compose (v e1 e2:nat) : Lemma ((v / pow2 e1) / pow2 e2 == v / pow2 (e1 + e2)) =
  M.division_multiplication_lemma v (pow2 e1) (pow2 e2);
  M.pow2_plus e1 e2

let rec lshr_var (c:circuit) (xs ss:list lit) (k:nat) : Tot (circuit & list lit) (decreases ss) =
  match ss with
  | [] -> (c, xs)
  | s :: st ->
    let (c1, xs1) = mux_bits c s (lshr_n (pow2 k) xs) xs in
    lshr_var c1 xs1 st (k + 1)

let rec lshr_var_ok (asg:assignment) (c:circuit) (xs ss:list lit) (k:nat)
  : Lemma (requires wfs c xs /\ wfs c ss)
          (ensures (let (c', rs) = lshr_var c xs ss k in
                    ext c c' /\ wfs c' rs /\ length rs == length xs /\
                    bval asg c' rs == bval asg c xs / pow2 (pow2 k * bval asg c ss)))
          (decreases ss) =
  match ss with
  | [] -> ()
  | s :: st ->
    let v = bval asg c xs in
    lshr_n_ok asg c (pow2 k) xs;
    let (c1, xs1) = mux_bits c s (lshr_n (pow2 k) xs) xs in
    mux_bits_ok asg c s (lshr_n (pow2 k) xs) xs;
    ext_wfs c c1 st; ext_bval asg c c1 st;
    lshr_var_ok asg c1 xs1 st (k + 1);
    let (c2, _) = lshr_var c1 xs1 st (k + 1) in
    ext_trans c c1 c2;
    let sb = b2n (lval asg c s) in
    let t = bval asg c st in
    (if lval asg c s then begin
       assert (pow2 k * sb == pow2 k);
       assert (bval asg c1 xs1 == v / pow2 (pow2 k))
     end else begin
       assert (pow2 k * sb == 0); assert_norm (pow2 0 == 1);
       assert (bval asg c1 xs1 == v);
       assert (v / pow2 0 == v)
     end);
    assert (bval asg c1 xs1 == v / pow2 (pow2 k * sb));
    M.pow2_double_mult k;
    shr_compose v (pow2 k * sb) (pow2 (k + 1) * t);
    exp_split (pow2 k) sb t

let shl_compose (v e1 e2:nat) (m:pos)
  : Lemma (((v * pow2 e1) % m * pow2 e2) % m == (v * pow2 (e1 + e2)) % m) =
  M.lemma_mod_mul_distr_l (v * pow2 e1) (pow2 e2) m;
  M.paren_mul_right v (pow2 e1) (pow2 e2);
  M.pow2_plus e1 e2

(* Shift left by any constant; amounts at or past the width give zero. The bound
   matters at run time: stage k of a barrel shifter shifts by 2^k, and
   shl_const would build 2^k zero literals before truncating. *)
let shl_n (n:nat) (xs:list lit) : list lit =
  if n >= length xs then zeros (length xs) else shl_const n xs

let shl_n_ok (asg:assignment) (c:circuit) (n:nat) (xs:list lit)
  : Lemma (requires wfs c xs)
          (ensures wfs c (shl_n n xs) /\ length (shl_n n xs) == length xs /\
                   bval asg c (shl_n n xs) == (bval asg c xs * pow2 n) % pow2 (length xs)) =
  if n >= length xs then begin
    let w = length xs in
    zeros_ok asg c w;
    M.pow2_plus (n - w) w;
    M.paren_mul_right (bval asg c xs) (pow2 (n - w)) (pow2 w);
    M.cancel_mul_mod (bval asg c xs * pow2 (n - w)) (pow2 w)
  end
  else shl_const_ok asg c n xs

let rec shl_var (c:circuit) (xs ss:list lit) (k:nat) : Tot (circuit & list lit) (decreases ss) =
  match ss with
  | [] -> (c, xs)
  | s :: st ->
    let (c1, xs1) = mux_bits c s (shl_n (pow2 k) xs) xs in
    shl_var c1 xs1 st (k + 1)

let rec shl_var_ok (asg:assignment) (c:circuit) (xs ss:list lit) (k:nat)
  : Lemma (requires wfs c xs /\ wfs c ss)
          (ensures (let (c', rs) = shl_var c xs ss k in
                    ext c c' /\ wfs c' rs /\ length rs == length xs /\
                    bval asg c' rs ==
                    (bval asg c xs * pow2 (pow2 k * bval asg c ss)) % pow2 (length xs)))
          (decreases ss) =
  let v = bval asg c xs in
  let m = pow2 (length xs) in
  bval_bound asg c xs;
  match ss with
  | [] -> M.small_mod v m
  | s :: st ->
    shl_n_ok asg c (pow2 k) xs;
    let (c1, xs1) = mux_bits c s (shl_n (pow2 k) xs) xs in
    mux_bits_ok asg c s (shl_n (pow2 k) xs) xs;
    ext_wfs c c1 st; ext_bval asg c c1 st;
    shl_var_ok asg c1 xs1 st (k + 1);
    let (c2, _) = shl_var c1 xs1 st (k + 1) in
    ext_trans c c1 c2;
    let sb = b2n (lval asg c s) in
    let t = bval asg c st in
    M.small_mod v m;
    (if lval asg c s then (assert (sb == 1); M.mul_one_right_is_same (pow2 k))
     else begin assert (sb == 0); M.mul_zero_right_is_zero (pow2 k); assert_norm (pow2 0 == 1) end);
    assert (bval asg c1 xs1 == (v * pow2 (pow2 k * sb)) % m);
    M.pow2_double_mult k;
    shl_compose v (pow2 k * sb) (pow2 (k + 1) * t) m;
    exp_split (pow2 k) sb t
