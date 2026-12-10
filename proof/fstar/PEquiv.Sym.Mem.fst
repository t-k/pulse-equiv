(* Load, bitcast and freeze, and the complete symbolic instruction step.

   The executor sees the buffer through a view: its size, and a window of
   symbolic bytes starting at some offset. A load whose pointer lands inside
   the window and inside the buffer reads window bytes; any other load drops
   the path. Freeze draws fresh input variables; the assignment is tied to the
   freeze oracle of PEquiv.Sem by `orc_agrees`. *)
module PEquiv.Sym.Mem

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Circuit.Word
open PEquiv.Circuit.Arith
open PEquiv.Sym.Scalar
open PEquiv.Sym.Value
open PEquiv.Sym.Lanes
open PEquiv.Sym.Bits
open PEquiv.Sym.Instr
open PEquiv.Sym.Slot
module S = PEquiv.Sem

(* ---- symbolic memory ---- *)

type smem = list (list lit)

let rec smem_ok (c:circuit) (sm:smem) : bool =
  match sm with
  | [] -> true
  | b :: tl -> wfs c b && length b = 8 && smem_ok c tl

let rec smem_val (asg:assignment) (c:circuit) (sm:smem) : S.memory =
  match sm with
  | [] -> []
  | b :: tl -> bval asg c b :: smem_val asg c tl

let rec smem_length (asg:assignment) (c:circuit) (sm:smem)
  : Lemma (length (smem_val asg c sm) == length sm) =
  match sm with
  | [] -> ()
  | _ :: tl -> smem_length asg c tl

let rec ext_smem (asg:assignment) (c c':circuit) (sm:smem)
  : Lemma (requires ext c c' /\ smem_ok c sm)
          (ensures smem_ok c' sm /\ smem_val asg c' sm == smem_val asg c sm) =
  match sm with
  | [] -> ()
  | b :: tl -> ext_wfs c c' b; ext_bval asg c c' b; ext_smem asg c c' tl

let rec smem_take (asg:assignment) (c:circuit) (n:nat) (sm:smem)
  : Lemma (requires smem_ok c sm)
          (ensures smem_ok c (S.take n sm) /\
                   smem_val asg c (S.take n sm) == S.take n (smem_val asg c sm))
          (decreases n) =
  if n = 0 then () else match sm with | [] -> () | _ :: tl -> smem_take asg c (n - 1) tl

let rec smem_drop (asg:assignment) (c:circuit) (n:nat) (sm:smem)
  : Lemma (requires smem_ok c sm)
          (ensures smem_ok c (S.drop n sm) /\
                   smem_val asg c (S.drop n sm) == S.drop n (smem_val asg c sm))
          (decreases n) =
  if n = 0 then () else match sm with | [] -> () | _ :: tl -> smem_drop asg c (n - 1) tl

let clean : lit = LConst false

(* The bits of a run of bytes, none of them poison. *)
let rec byte_bits (sm:smem) : list pbit =
  match sm with
  | [] -> []
  | b :: tl -> tag clean b @ byte_bits tl

let rec byte_bits_ok (asg:assignment) (c:circuit) (sm:smem)
  : Lemma (requires smem_ok c sm)
          (ensures pbs_ok c (byte_bits sm) /\ length (byte_bits sm) == length sm * 8 /\
                   pbs_val asg c (byte_bits sm) == S.bytes_bits (smem_val asg c sm)) =
  match sm with
  | [] -> ()
  | b :: tl ->
    tag_ok asg c clean b;
    byte_bits_ok asg c tl;
    pbs_append asg c (tag clean b) (byte_bits tl);
    append_length (tag clean b) (byte_bits tl)

(* ---- the view ---- *)

type view = { org : list lit; size : list lit; win : smem }

let view_ok (c:circuit) (v:view) : bool =
  wfs c v.org && length v.org = 64 && wfs c v.size && length v.size = 64 &&
  smem_ok c v.win && length v.win < pow2 64

(* Window byte j is buffer byte pos + j, where that byte exists. *)
let rec win_rel (asg:assignment) (c:circuit) (m:S.memory) (pos:nat) (win:smem) : Tot prop (decreases win) =
  match win with
  | [] -> True
  | b :: tl -> (pos < length m ==> nth m pos == Some (bval asg c b)) /\ win_rel asg c m (pos + 1) tl

let view_rel (asg:assignment) (c:circuit) (v:view) (m:S.memory) : prop =
  bval asg c v.size == length m /\ win_rel asg c m (bval asg c v.org) v.win

let rec ext_win (asg:assignment) (c c':circuit) (m:S.memory) (pos:nat) (win:smem)
  : Lemma (requires ext c c' /\ smem_ok c win /\ win_rel asg c m pos win)
          (ensures win_rel asg c' m pos win) (decreases win) =
  match win with
  | [] -> ()
  | b :: tl -> ext_bval asg c c' b; ext_win asg c c' m (pos + 1) tl

let ext_view (asg:assignment) (c c':circuit) (v:view) (m:S.memory)
  : Lemma (requires ext c c' /\ view_ok c v /\ view_rel asg c v m)
          (ensures view_ok c' v /\ view_rel asg c' v m) =
  ext_wfs c c' v.org; ext_bval asg c c' v.org;
  ext_wfs c c' v.size; ext_bval asg c c' v.size;
  ext_smem asg c c' v.win;
  ext_win asg c c' m (bval asg c v.org) v.win

let rec drop_nth (m:S.memory) (pos:nat)
  : Lemma (requires pos < length m)
          (ensures Some? (nth m pos) /\ S.drop pos m == Some?.v (nth m pos) :: S.drop (pos + 1) m)
          (decreases pos) =
  if pos = 0 then () else match m with | _ :: tl -> drop_nth tl (pos - 1)

(* The bytes a hit reads are the buffer's bytes. *)
let rec win_slice (asg:assignment) (c:circuit) (m:S.memory) (pos:nat) (win:smem) (k d:nat)
  : Lemma (requires smem_ok c win /\ win_rel asg c m pos win /\ k + d <= length win /\ pos + k + d <= length m)
          (ensures smem_val asg c (S.take d (S.drop k win)) == S.take d (S.drop (pos + k) m))
          (decreases win) =
  match win with
  | [] -> ()
  | b :: tl ->
    if k > 0 then win_slice asg c m (pos + 1) tl (k - 1) d
    else if d = 0 then ()
    else begin
      drop_nth m pos;
      win_slice asg c m (pos + 1) tl 0 (d - 1)
    end

(* The window as it stands for the whole buffer, from offset 0. *)
let rec smem_win (asg:assignment) (c:circuit) (m:S.memory) (pos:nat) (sm:smem)
  : Lemma (requires smem_ok c sm /\ smem_val asg c sm == S.drop pos m)
          (ensures win_rel asg c m pos sm) (decreases sm) =
  match sm with
  | [] -> ()
  | b :: tl ->
    (if pos < length m then drop_nth m pos
     else begin
       let rec short (l:S.memory) (i:nat) : Lemma (requires i >= length l) (ensures S.drop i l == []) (decreases i) =
         if i = 0 then () else match l with | [] -> () | _ :: t -> short t (i - 1) in
       short m pos
     end);
    if pos < length m then smem_win asg c m (pos + 1) tl

(* ---- picking the bytes a load reads ---- *)

let rec zero_bytes (d:nat) : smem = if d = 0 then [] else zeros 8 :: zero_bytes (d - 1)

let rec zero_bytes_ok (c:circuit) (d:nat) : Lemma (smem_ok c (zero_bytes d) /\ length (zero_bytes d) == d) =
  if d = 0 then () else begin zeros_ok (fun _ -> false) c 8; zero_bytes_ok c (d - 1) end

let rec mux_bytes (c:circuit) (s:lit) (xs ys:smem) : Tot (circuit & smem) (decreases xs) =
  match xs, ys with
  | x :: xt, y :: yt ->
    let (c1, r) = mux_bits c s x y in
    let (c2, rs) = mux_bytes c1 s xt yt in
    (c2, r :: rs)
  | _ -> (c, [])

let rec mux_bytes_ok (asg:assignment) (c:circuit) (s:lit) (xs ys:smem)
  : Lemma (requires wf c s /\ smem_ok c xs /\ smem_ok c ys /\ length xs == length ys)
          (ensures (let (c', rs) = mux_bytes c s xs ys in
                    ext c c' /\ smem_ok c' rs /\ length rs == length xs /\
                    smem_val asg c' rs == (if lval asg c s then smem_val asg c xs else smem_val asg c ys)))
          (decreases xs) =
  match xs, ys with
  | x :: xt, y :: yt ->
    mux_bits_ok asg c s x y;
    let (c1, r) = mux_bits c s x y in
    ext_wf c c1 s; ext_lval asg c c1 s;
    ext_smem asg c c1 xt; ext_smem asg c c1 yt;
    mux_bytes_ok asg c1 s xt yt;
    let (c2, _) = mux_bytes c1 s xt yt in
    ext_trans c c1 c2;
    ext_wfs c1 c2 r; ext_bval asg c1 c2 r
  | _ -> ()

(* The d bytes at window position j, for the j with delta = k + j, if any. *)
let rec pick (c:circuit) (delta:list lit) (d:nat) (win:smem) (k:nat) : Tot (circuit & lit & smem) (decreases win) =
  match win with
  | [] -> (c, LConst false, zero_bytes d)
  | _ :: tl ->
    if length win < d then (c, LConst false, zero_bytes d)
    else
      let (c1, h) = eq_bits c delta (const_bits (length delta) k) in
      let (c2, any, rest) = pick c1 delta d tl (k + 1) in
      let (c3, sel) = mux_bytes c2 h (S.take d win) rest in
      let (c4, any') = mk_or c3 h any in
      (c4, any', sel)

let rec smem_take_length (n:nat) (sm:smem)
  : Lemma (requires n <= length sm) (ensures length (S.take n sm) == n) (decreases n) =
  if n = 0 then () else match sm with | _ :: tl -> smem_take_length (n - 1) tl

#push-options "--z3rlimit 120 --fuel 2 --ifuel 1"
let rec pick_ok (asg:assignment) (c:circuit) (delta:list lit) (d:nat) (win:smem) (k:nat)
  : Lemma (requires wfs c delta /\ smem_ok c win /\ k + length win < pow2 (length delta))
          (ensures (let (c', any, sel) = pick c delta d win k in
                    let dv = bval asg c delta in
                    ext c c' /\ wf c' any /\ smem_ok c' sel /\ length sel == d /\
                    (lval asg c' any ==>
                       (k <= dv /\ dv - k + d <= length win /\
                        smem_val asg c' sel == smem_val asg c (S.take d (S.drop (dv - k) win))))))
          (decreases win) =
  match win with
  | [] -> zero_bytes_ok c d
  | _ :: tl ->
    if length win < d then zero_bytes_ok c d
    else begin
      let dv = bval asg c delta in
      const_bits_ok asg c (length delta) k;
      FStar.Math.Lemmas.small_mod k (pow2 (length delta));
      eq_bits_ok asg c delta (const_bits (length delta) k);
      let (c1, h) = eq_bits c delta (const_bits (length delta) k) in
      ext_wfs c c1 delta; ext_bval asg c c1 delta;
      ext_smem asg c c1 win;
      pick_ok asg c1 delta d tl (k + 1);
      let (c2, any, rest) = pick c1 delta d tl (k + 1) in
      ext_trans c c1 c2;
      ext_wf c1 c2 h; ext_lval asg c1 c2 h;
      ext_smem asg c c2 win;
      smem_take asg c2 d win;
      smem_take_length d win;
      mux_bytes_ok asg c2 h (S.take d win) rest;
      let (c3, sel) = mux_bytes c2 h (S.take d win) rest in
      ext_trans c c2 c3;
      ext_wf c2 c3 h; ext_lval asg c2 c3 h;
      ext_wf c2 c3 any; ext_lval asg c2 c3 any;
      mk_or_ok asg c3 h any;
      let (c4, _) = mk_or c3 h any in
      ext_trans c c3 c4;
      ext_smem asg c3 c4 sel;
      smem_take asg c d win;
      ext_smem asg c c2 (S.take d win);
      if dv > k then begin
        smem_drop asg c (dv - k) win;
        smem_take asg c d (S.drop (dv - k) win);
        ext_smem asg c c1 (S.take d (S.drop (dv - k) win));
        assert (S.drop (dv - k) win == S.drop (dv - (k + 1)) tl)
      end
    end
#pop-options

(* off + d <= size, in 65 bits so that the sum cannot wrap. *)
let fits (c:circuit) (sz xs:list lit) (d:nat) : circuit & lit =
  let (c1, e, _) = add_word c (zext_word 65 xs) (const_bits 65 d) in
  let (c2, over) = ult_word c1 (zext_word 65 sz) e in
  (c2, lnot over)

let fits_ok (asg:assignment) (c:circuit) (sz xs:list lit) (d:nat)
  : Lemma (requires wfs c sz /\ wfs c xs /\ length sz == 64 /\ length xs == 64 /\ d < pow2 64)
          (ensures (let (c', ok) = fits c sz xs d in
                    ext c c' /\ wf c' ok /\ lval asg c' ok == (bval asg c xs + d <= bval asg c sz))) =
  zext_word_ok asg c 65 xs;
  const_bits_ok asg c 65 d;
  bval_bound asg c xs;
  FStar.Math.Lemmas.pow2_double_mult 64;
  FStar.Math.Lemmas.small_mod d (pow2 65);
  add_word_ok asg c (zext_word 65 xs) (const_bits 65 d);
  let (c1, e, _) = add_word c (zext_word 65 xs) (const_bits 65 d) in
  FStar.Math.Lemmas.small_mod (bval asg c xs + d) (pow2 65);
  zext_word_ok asg c 65 sz;
  ext_wfs c c1 (zext_word 65 sz); ext_bval asg c c1 (zext_word 65 sz);
  ult_word_ok asg c1 (zext_word 65 sz) e;
  let (c2, over) = ult_word c1 (zext_word 65 sz) e in
  ext_trans c c1 c2;
  lnot_ok asg c2 over

(* An offset difference taken mod 2^65 is the true difference when small. *)
let delta_arith (x o j:nat)
  : Lemma (requires x < pow2 64 /\ o < pow2 64 /\ j < pow2 64 /\ (x - o) % pow2 65 == j)
          (ensures x == o + j) =
  assert_norm (pow2 65 == 2 * pow2 64);
  if x >= o then FStar.Math.Lemmas.small_mod (x - o) (pow2 65)
  else FStar.Math.Lemmas.lemma_mod_plus (x - o) 1 (pow2 65)

(* ---- load ---- *)

(* The load is aligned when the low lg bits of the offset are zero. *)
let aligned (c:circuit) (xs:list lit) (lg:nat{lg <= length xs}) : circuit & lit =
  eq_bits c (S.take lg xs) (zeros lg)

let aligned_ok (asg:assignment) (c:circuit) (xs:list lit) (lg:nat)
  : Lemma (requires wfs c xs /\ lg <= length xs)
          (ensures (let (c', a) = aligned c xs lg in
                    ext c c' /\ wf c' a /\ (lval asg c' a <==> bval asg c xs % pow2 lg = 0))) =
  split_ok asg c lg xs;
  take_drop lg xs;
  zeros_ok asg c lg;
  eq_bits_ok asg c (S.take lg xs) (zeros lg)

let sload (v:view) (c:circuit) (e:senv) (k:nat) (dst:nat) (t:ty) (p:operand) (lg:nat) : option sres =
  match seval_operand e TPtr p with
  | Some (SPtr x) ->
    let bits = S.total_bits t in
    if t = TPtr || bits % 8 <> 0 || lg > 64 then None
    else
      let d = bits / 8 in
      if d > length v.win then Some SDrop
      else
        let (c1, inb) = fits c v.size x.bits d in
        let (c2, delta, _) = sub_word c1 (zext_word 65 x.bits) (zext_word 65 v.org) in
        let (c3, hit, sel) = pick c2 delta d v.win 0 in
        let (c4, ok1) = mk_and c3 (lnot x.poison) inb in
        let (c5, ok2) = mk_and c4 ok1 hit in
        let (c6, al) = aligned c5 x.bits lg in
        let (c7, ok) = mk_and c6 ok2 al in
        (match ok with
         | LConst false -> Some SDrop
         | _ ->
           match sunflatten t c7 (byte_bits sel) with
           | None -> None
           | Some (c8, r) -> Some (SOk c8 ((dst, r) :: e) k ok))
  | _ -> None

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
let sload_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (v:view)
             (c:circuit) (e:senv) (k:nat) (dst:nat) (t:ty) (p:operand) (lg:nat)
  : Lemma (requires senv_ok c e /\ view_ok c v /\ view_rel asg c v m)
          (ensures sres_spec asg m orc c e k (ILoad dst t p lg) (sload v c e k dst t p lg)) =
  seval_operand_ok asg c e TPtr p;
  match seval_operand e TPtr p with
  | Some (SPtr x) ->
    let bits = S.total_bits t in
    if t = TPtr || bits % 8 <> 0 || lg > 64 then ()
    else begin
      let d = bits / 8 in
      if d > length v.win then ()
      else begin
        let xv = bval asg c x.bits in
        let ov = bval asg c v.org in
        bval_bound asg c x.bits; bval_bound asg c v.org;
        fits_ok asg c v.size x.bits d;
        let (c1, inb) = fits c v.size x.bits d in
        zext_word_ok asg c 65 x.bits; zext_word_ok asg c 65 v.org;
        ext_wfs c c1 (zext_word 65 x.bits); ext_bval asg c c1 (zext_word 65 x.bits);
        ext_wfs c c1 (zext_word 65 v.org); ext_bval asg c c1 (zext_word 65 v.org);
        sub_word_ok asg c1 (zext_word 65 x.bits) (zext_word 65 v.org);
        let (c2, delta, _) = sub_word c1 (zext_word 65 x.bits) (zext_word 65 v.org) in
        ext_trans c c1 c2;
        ext_smem asg c c2 v.win;
        FStar.Math.Lemmas.pow2_lt_compat 65 64;
        pick_ok asg c2 delta d v.win 0;
        let (c3, hit, sel) = pick c2 delta d v.win 0 in
        ext_trans c c2 c3; ext_trans c1 c2 c3;
        ext_wf c c3 x.poison; ext_lval asg c c3 x.poison;
        ext_wf c1 c3 inb; ext_lval asg c1 c3 inb;
        mk_and_ok asg c3 (lnot x.poison) inb;
        let (c4, ok1) = mk_and c3 (lnot x.poison) inb in
        ext_wf c3 c4 hit; ext_lval asg c3 c4 hit;
        mk_and_ok asg c4 ok1 hit;
        let (c5, ok2) = mk_and c4 ok1 hit in
        ext_trans c c3 c4; ext_trans c c4 c5;
        ext_wfs c c5 x.bits; ext_bval asg c c5 x.bits;
        aligned_ok asg c5 x.bits lg;
        let (c6, al) = aligned c5 x.bits lg in
        ext_wf c5 c6 ok2; ext_lval asg c5 c6 ok2;
        mk_and_ok asg c6 ok2 al;
        let (c7, ok) = mk_and c6 ok2 al in
        ext_trans c5 c6 c7; ext_trans c c5 c7;
        ext_trans c3 c4 c5; ext_trans c3 c5 c7;
        ext_smem asg c3 c7 sel;
        match ok with
        | LConst false -> ()
        | _ ->
          byte_bits_ok asg c7 sel;
          sunflatten_ok asg t c7 (byte_bits sel);
          match sunflatten t c7 (byte_bits sel) with
          | Some (c8, _) ->
            ext_trans c c7 c8;
            ext_wf c7 c8 ok; ext_lval asg c7 c8 ok;
            ext_senv asg c c8 e;
            if lval asg c7 ok then begin
              let dv = bval asg c2 delta in
              assert (lval asg c5 ok2 /\ lval asg c6 al);
              assert (lval asg c3 hit /\ lval asg c1 inb);
              delta_arith xv ov dv;
              smem_drop asg c dv v.win; smem_take asg c d (S.drop dv v.win);
              ext_smem asg c c2 (S.take d (S.drop dv v.win));
              win_slice asg c m ov v.win dv d;
              assert (smem_val asg c7 sel == S.take d (S.drop xv m))
            end
      end
    end
  | _ -> ()
#pop-options

(* A load of an integer or a vector through a pointer always gives a result, possibly a dropped path:
   the executor never refuses one. PEquiv.Sym.Mem.Test checks which result. *)
let sload_some (v:view) (c:circuit) (e:senv) (k:nat) (dst:nat) (t:ty) (p:operand) (lg:nat)
  : Lemma (requires Some? (seval_operand e TPtr p) /\ SPtr? (Some?.v (seval_operand e TPtr p)) /\
                    t <> TPtr /\ S.total_bits t % 8 = 0 /\ lg <= 64)
          (ensures Some? (sload v c e k dst t p lg)) = ()

(* ---- bitcast ---- *)

let sbitcast (c:circuit) (e:senv) (k:nat) (dst:nat) (from:ty) (a:operand) (into:ty) : option sres =
  if from = TPtr && into = TInt 64 then
    (match seval_operand e TPtr a with
     | Some (SPtr x) -> Some (SOk c ((dst, SInt x) :: e) k (LConst true))
     | _ -> None)
  else
  match seval_operand e from a with
  | Some va ->
    if from = TPtr || into = TPtr || S.total_bits from <> S.total_bits into then None
    else (match sunflatten into c (sflatten (slanes va)) with
          | None -> None
          | Some (c', v) -> Some (SOk c' ((dst, v) :: e) k (LConst true)))
  | None -> None

#push-options "--z3rlimit 60"
let sbitcast_ok (asg:assignment) (m:S.memory) (orc:S.oracle)
                (c:circuit) (e:senv) (k:nat) (dst:nat) (from:ty) (a:operand) (into:ty)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k (IBitcast dst from a into) (sbitcast c e k dst from a into)) =
  seval_operand_ok asg c e from a;
  if from = TPtr && into = TInt 64 then ()
  else
  match seval_operand e from a with
  | Some va ->
    if from = TPtr || into = TPtr || S.total_bits from <> S.total_bits into then ()
    else begin
      slanes_ok asg c from va;
      sflatten_ok asg c (lane_width from) (slanes va);
      sunflatten_ok asg into c (sflatten (slanes va));
      match sunflatten into c (sflatten (slanes va)) with
      | Some (c', _) -> ext_senv asg c c' e
    end
  | None -> ()
#pop-options

(* ---- freeze ---- *)

(* The value an assignment gives to w consecutive variables starting at fv j. *)
let rec asg_word (asg:assignment) (fv:nat -> nat) (w:nat) (j:nat) : Tot nat (decreases w) =
  if w = 0 then 0 else b2n (asg (fv j)) + 2 * asg_word asg fv (w - 1) (j + 1)

let rec fresh_bits (fv:nat -> nat) (c:circuit) (w:nat) (j:nat) : Tot (circuit & list lit) (decreases w) =
  if w = 0 then (c, [])
  else
    let (c1, b) = mk_in c (fv j) in
    let (c2, bs) = fresh_bits fv c1 (w - 1) (j + 1) in
    (c2, b :: bs)

let rec fresh_bits_ok (asg:assignment) (fv:nat -> nat) (c:circuit) (w:nat) (j:nat)
  : Lemma (ensures (let (c', bs) = fresh_bits fv c w j in
                    ext c c' /\ wfs c' bs /\ length bs == w /\
                    bval asg c' bs == asg_word asg fv w j))
          (decreases w) =
  if w = 0 then ()
  else begin
    let (c1, b) = mk_in c (fv j) in
    mk_in_ok asg c (fv j);
    fresh_bits_ok asg fv c1 (w - 1) (j + 1);
    let (c2, _) = fresh_bits fv c1 (w - 1) (j + 1) in
    ext_trans c c1 c2;
    ext_wf c1 c2 b; ext_lval asg c1 c2 b
  end

let max_freeze_width : pos = 64

(* fvk k j is the variable holding bit j of the k-th freeze choice. *)
let orc_agrees (asg:assignment) (fvk:nat -> nat -> nat) (orc:S.oracle) : prop =
  forall (k:nat) (w:nat). {:pattern (asg_word asg (fvk k) w 0)}
    w <= max_freeze_width ==> asg_word asg (fvk k) w 0 == S.wrap w (orc k)

let rec sfreeze_lanes (fvk:nat -> nat -> nat) (c:circuit) (k:nat) (xs:list sscalar)
  : Tot (circuit & list sscalar & nat) (decreases xs) =
  match xs with
  | [] -> (c, [], k)
  | x :: tl ->
    let (c1, fb) = fresh_bits (fvk k) c (length x.bits) 0 in
    let (c2, rs) = mux_bits c1 x.poison fb x.bits in
    let (c3, rest, k') = sfreeze_lanes fvk c2 (k + 1) tl in
    (c3, { bits = rs; poison = clean } :: rest, k')

let rec sfreeze_lanes_ok (asg:assignment) (fvk:nat -> nat -> nat) (orc:S.oracle) (w:pos)
                         (c:circuit) (k:nat) (xs:list sscalar)
  : Lemma (requires orc_agrees asg fvk orc /\ w <= max_freeze_width /\ scs_ok c xs /\ widths_ok w xs)
          (ensures (let (c', rs, k') = sfreeze_lanes fvk c k xs in
                    ext c c' /\ scs_ok c' rs /\ widths_ok w rs /\ length rs == length xs /\
                    (scs_val asg c' rs, k') == S.freeze_lanes orc k w (scs_val asg c xs)))
          (decreases xs) =
  match xs with
  | [] -> ()
  | x :: tl ->
    let (c1, fb) = fresh_bits (fvk k) c w 0 in
    fresh_bits_ok asg (fvk k) c w 0;
    ext_sc_ok asg c c1 x;
    let (c2, rs) = mux_bits c1 x.poison fb x.bits in
    mux_bits_ok asg c1 x.poison fb x.bits;
    ext_trans c c1 c2;
    ext_scs asg c c2 tl;
    sfreeze_lanes_ok asg fvk orc w c2 (k + 1) tl;
    let (c3, _, _) = sfreeze_lanes fvk c2 (k + 1) tl in
    ext_trans c c2 c3;
    ext_wfs c2 c3 rs; ext_bval asg c2 c3 rs

let sfreeze (fvk:nat -> nat -> nat) (c:circuit) (e:senv) (k:nat) (dst:nat) (t:ty) (a:operand) : option sres =
  match seval_operand e t a with
  | Some va ->
    if t = TPtr || lane_width t > max_freeze_width then None
    else
      let (c', rs, k') = sfreeze_lanes fvk c k (slanes va) in
      (match srebuild t rs with
       | None -> None
       | Some v -> Some (SOk c' ((dst, v) :: e) k' (LConst true)))
  | None -> None

#push-options "--z3rlimit 60"
let sfreeze_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (fvk:nat -> nat -> nat)
               (c:circuit) (e:senv) (k:nat) (dst:nat) (t:ty) (a:operand)
  : Lemma (requires senv_ok c e /\ orc_agrees asg fvk orc)
          (ensures sres_spec asg m orc c e k (IFreeze dst t a) (sfreeze fvk c e k dst t a)) =
  seval_operand_ok asg c e t a;
  match seval_operand e t a with
  | Some va ->
    if t = TPtr || lane_width t > max_freeze_width then ()
    else begin
      let w = lane_width t in
      slanes_ok asg c t va;
      sfreeze_lanes_ok asg fvk orc w c k (slanes va);
      let (c', rs, _) = sfreeze_lanes fvk c k (slanes va) in
      srebuild_ok asg c' t w rs;
      ext_senv asg c c' e
    end
  | None -> ()
#pop-options

(* ---- the complete step ---- *)

let sstep (fvk:nat -> nat -> nat) (v:view) (c:circuit) (e:senv) (k:nat) (i:instr) : option sres =
  match i with
  | ILoad dst t p lg -> sload v c e k dst t p lg
  | IBitcast dst from a into -> sbitcast c e k dst from a into
  | IFreeze dst t a -> sfreeze fvk c e k dst t a
  | IAlloca _ _ _ _ | ILife _ _ | ISlotGep _ _ _ _ _ _ _ | ISlotLoad _ _ _ _ _ | IStore _ _ _ _ _ -> sslot c e k i
  | _ -> sexec_instr v.size c e k i

let sstep_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (fvk:nat -> nat -> nat) (v:view)
             (c:circuit) (e:senv) (k:nat) (i:instr)
  : Lemma (requires senv_ok c e /\ view_ok c v /\ view_rel asg c v m /\ orc_agrees asg fvk orc)
          (ensures sres_spec asg m orc c e k i (sstep fvk v c e k i)) =
  match i with
  | ILoad dst t p lg -> sload_ok asg m orc v c e k dst t p lg
  | IBitcast dst from a into -> sbitcast_ok asg m orc c e k dst from a into
  | IFreeze dst t a -> sfreeze_ok asg m orc fvk c e k dst t a
  | IAlloca _ _ _ _ | ILife _ _ | ISlotGep _ _ _ _ _ _ _ | ISlotLoad _ _ _ _ _ | IStore _ _ _ _ _ -> sslot_ok asg m orc c e k i
  | _ -> sexec_instr_ok asg m orc v.size c e k i
