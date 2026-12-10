(* Symbolic execution of local objects (alloca, llvm.lifetime, getelementptr from a slot pointer,
   load and store), proved against PEquiv.Sem.exec_instr.

   The state of an object is a symbolic value in the environment, under its cell register, as in
   the semantics: a vector of 8-bit scalars, the alive flag and then one scalar per byte, each with
   its own poison literal. A slot pointer is a 64-bit scalar. A load picks the bytes at the
   pointer's offset with one comparison per position (spick); a store writes the value's bytes at
   that offset (spoke). Either is defined when the offset is not poison, the access fits and is
   aligned, and, for a store, the object is alive; that is the condition literal of the result. *)
module PEquiv.Sym.Slot

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Circuit.Word
open PEquiv.Sym.Scalar
open PEquiv.Sym.Value
open PEquiv.Sym.Lanes
open PEquiv.Sym.Bits
open PEquiv.Sym.Ptr
open PEquiv.Sym.Instr
open PEquiv.Sym.Merge
module S = PEquiv.Sem
module M = FStar.Math.Lemmas

(* ---- lists of scalars ---- *)

let rec scs_append (asg:assignment) (c:circuit) (w:nat) (xs ys:list sscalar)
  : Lemma (scs_ok c (xs @ ys) == (scs_ok c xs && scs_ok c ys) /\
           widths_ok w (xs @ ys) == (widths_ok w xs && widths_ok w ys) /\
           scs_val asg c (xs @ ys) == scs_val asg c xs @ scs_val asg c ys) =
  match xs with
  | [] -> ()
  | _ :: tl -> scs_append asg c w tl ys

let rec scs_take (asg:assignment) (c:circuit) (w:nat) (n:nat) (xs:list sscalar)
  : Lemma (requires scs_ok c xs /\ widths_ok w xs)
          (ensures scs_ok c (S.take n xs) /\ widths_ok w (S.take n xs) /\
                   scs_val asg c (S.take n xs) == S.take n (scs_val asg c xs))
          (decreases n) =
  if n = 0 then () else match xs with | [] -> () | _ :: tl -> scs_take asg c w (n - 1) tl

let rec scs_drop (asg:assignment) (c:circuit) (w:nat) (n:nat) (xs:list sscalar)
  : Lemma (requires scs_ok c xs /\ widths_ok w xs)
          (ensures scs_ok c (S.drop n xs) /\ widths_ok w (S.drop n xs) /\
                   scs_val asg c (S.drop n xs) == S.drop n (scs_val asg c xs))
          (decreases n) =
  if n = 0 then () else match xs with | [] -> () | _ :: tl -> scs_drop asg c w (n - 1) tl

let rec take_length (#a:Type) (n:nat) (l:list a)
  : Lemma (requires n <= length l) (ensures length (S.take n l) == n) (decreases n) =
  if n = 0 then () else match l with | _ :: tl -> take_length (n - 1) tl

(* ---- poison bytes and fresh objects ---- *)

let pbyte : sscalar = { bits = zeros 8; poison = LConst true }

let rec pbytes (n:nat) : list sscalar = if n = 0 then [] else pbyte :: pbytes (n - 1)

let rec pbytes_ok (asg:assignment) (c:circuit) (n:nat)
  : Lemma (scs_ok c (pbytes n) /\ widths_ok 8 (pbytes n) /\ length (pbytes n) == n /\
           scs_val asg c (pbytes n) == S.replicate n None) =
  zeros_ok asg c 8;
  if n = 0 then () else pbytes_ok asg c (n - 1)

let sfresh (alive:bool) (size:nat) : svalue =
  SVec (sconst 8 (if alive then 1 else 0) :: pbytes size)

let sfresh_ok (asg:assignment) (c:circuit) (alive:bool) (size:nat)
  : Lemma (sv_ok c (sfresh alive size) /\ sv_val asg c (sfresh alive size) == S.fresh_cell alive size) =
  sconst_ok asg c 8 (if alive then 1 else 0);
  assert_norm (S.wrap 8 1 == 1 /\ S.wrap 8 0 == 0);
  pbytes_ok asg c size

(* ---- reading the state and the pointer ---- *)

let sslot_state (e:senv) (cell:nat) : option (sscalar & list sscalar) =
  match assoc cell e with
  | Some (SVec (fl :: bytes)) -> if widths_ok 8 (fl :: bytes) then Some (fl, bytes) else None
  | _ -> None

let sslot_state_ok (asg:assignment) (c:circuit) (e:senv) (cell:nat)
  : Lemma (requires senv_ok c e)
          (ensures (match sslot_state e cell with
                    | None -> True
                    | Some (fl, bytes) ->
                      sc_ok c fl /\ length fl.bits == 8 /\ scs_ok c bytes /\ widths_ok 8 bytes /\
                      S.slot_state (senv_val asg c e) cell ==
                      S.Ok (sc_val asg c fl = Some 1, scs_val asg c bytes))) =
  senv_assoc asg c e cell

let sslot_ptr (e:senv) (p:operand) : option sscalar =
  match seval_operand e (TInt 64) p with
  | Some (SInt x) -> Some x
  | _ -> None

let sslot_ptr_ok (asg:assignment) (c:circuit) (e:senv) (p:operand)
  : Lemma (requires senv_ok c e)
          (ensures (match sslot_ptr e p with
                    | None -> True
                    | Some x -> sc_wf c 64 x /\ S.slot_ptr (senv_val asg c e) p == S.Ok (sc_val asg c x))) =
  seval_operand_ok asg c e (TInt 64) p

(* The object is alive: its flag is 1 and not poison. *)
let salive (c:circuit) (fl:sscalar) : circuit & lit =
  let (c1, one) = eq_bits c fl.bits (const_bits 8 1) in
  mk_and c1 (lnot fl.poison) one

let salive_ok (asg:assignment) (c:circuit) (fl:sscalar)
  : Lemma (requires sc_ok c fl /\ length fl.bits == 8)
          (ensures (let (c', a) = salive c fl in
                    ext c c' /\ wf c' a /\ (lval asg c' a <==> sc_val asg c fl == Some 1))) =
  const_bits_ok asg c 8 1;
  assert_norm (1 % pow2 8 == 1);
  eq_bits_ok asg c fl.bits (const_bits 8 1);
  let (c1, one) = eq_bits c fl.bits (const_bits 8 1) in
  ext_wf c c1 fl.poison; ext_lval asg c c1 fl.poison;
  lnot_ok asg c1 fl.poison;
  mk_and_ok asg c1 (lnot fl.poison) one;
  let (c2, _) = mk_and c1 (lnot fl.poison) one in
  ext_trans c c1 c2

(* The low lg bits of the offset are zero. *)
let slot_aligned (c:circuit) (xs:list lit) (lg:nat{lg <= length xs}) : circuit & lit =
  eq_bits c (S.take lg xs) (zeros lg)

let slot_aligned_ok (asg:assignment) (c:circuit) (xs:list lit) (lg:nat)
  : Lemma (requires wfs c xs /\ lg <= length xs)
          (ensures (let (c', a) = slot_aligned c xs lg in
                    ext c c' /\ wf c' a /\ (lval asg c' a <==> bval asg c xs % pow2 lg = 0))) =
  split_ok asg c lg xs;
  take_drop lg xs;
  zeros_ok asg c lg;
  eq_bits_ok asg c (S.take lg xs) (zeros lg)

(* ---- choosing between lists of scalars ---- *)

let rec smux_list (c:circuit) (g:lit) (xs ys:list sscalar) : Tot (circuit & list sscalar) (decreases xs) =
  match xs, ys with
  | x :: xt, y :: yt ->
    let (c1, r) = smux_sc c g x y in
    let (c2, rs) = smux_list c1 g xt yt in
    (c2, r :: rs)
  | _ -> (c, [])

let rec smux_list_ok (asg:assignment) (w:nat) (c:circuit) (g:lit) (xs ys:list sscalar)
  : Lemma (requires wf c g /\ scs_ok c xs /\ scs_ok c ys /\ widths_ok w xs /\ widths_ok w ys /\
                    length xs == length ys)
          (ensures (let (c', rs) = smux_list c g xs ys in
                    ext c c' /\ scs_ok c' rs /\ widths_ok w rs /\ length rs == length xs /\
                    scs_val asg c' rs == (if lval asg c g then scs_val asg c xs else scs_val asg c ys)))
          (decreases xs) =
  match xs, ys with
  | x :: xt, y :: yt ->
    smux_sc_ok asg c g x y;
    let (c1, r) = smux_sc c g x y in
    ext_wf c c1 g; ext_lval asg c c1 g;
    ext_scs asg c c1 xt; ext_scs asg c c1 yt;
    smux_list_ok asg w c1 g xt yt;
    let (c2, _) = smux_list c1 g xt yt in
    ext_trans c c1 c2;
    ext_sc_ok asg c1 c2 r
  | _ -> ()

(* ---- picking the bytes a load reads ---- *)

(* The d bytes at position j of win, for the j with delta = k + j, if any. *)
let rec spick (c:circuit) (delta:list lit) (d:nat) (win:list sscalar) (k:nat)
  : Tot (circuit & lit & list sscalar) (decreases win) =
  match win with
  | [] -> (c, LConst false, pbytes d)
  | _ :: tl ->
    if length win < d then (c, LConst false, pbytes d)
    else
      let (c1, h) = eq_bits c delta (const_bits (length delta) k) in
      let (c2, any, rest) = spick c1 delta d tl (k + 1) in
      let (c3, sel) = smux_list c2 h (S.take d win) rest in
      let (c4, any') = mk_or c3 h any in
      (c4, any', sel)

#push-options "--z3rlimit 160 --fuel 2 --ifuel 1"
let rec spick_ok (asg:assignment) (c:circuit) (delta:list lit) (d:nat) (win:list sscalar) (k:nat)
  : Lemma (requires wfs c delta /\ scs_ok c win /\ widths_ok 8 win /\ k + length win < pow2 (length delta))
          (ensures (let (c', any, sel) = spick c delta d win k in
                    let dv = bval asg c delta in
                    ext c c' /\ wf c' any /\ scs_ok c' sel /\ widths_ok 8 sel /\ length sel == d /\
                    (lval asg c' any ==>
                       (k <= dv /\ dv - k + d <= length win /\
                        scs_val asg c' sel == scs_val asg c (S.take d (S.drop (dv - k) win))))))
          (decreases win) =
  match win with
  | [] -> pbytes_ok asg c d
  | _ :: tl ->
    if length win < d then pbytes_ok asg c d
    else begin
      let dv = bval asg c delta in
      const_bits_ok asg c (length delta) k;
      M.small_mod k (pow2 (length delta));
      eq_bits_ok asg c delta (const_bits (length delta) k);
      let (c1, h) = eq_bits c delta (const_bits (length delta) k) in
      ext_wfs c c1 delta; ext_bval asg c c1 delta;
      ext_scs asg c c1 win;
      spick_ok asg c1 delta d tl (k + 1);
      let (c2, any, rest) = spick c1 delta d tl (k + 1) in
      ext_trans c c1 c2;
      ext_wf c1 c2 h; ext_lval asg c1 c2 h;
      ext_scs asg c c2 win;
      scs_take asg c2 8 d win;
      take_length d win;
      smux_list_ok asg 8 c2 h (S.take d win) rest;
      let (c3, sel) = smux_list c2 h (S.take d win) rest in
      ext_trans c c2 c3;
      ext_wf c2 c3 h; ext_lval asg c2 c3 h;
      ext_wf c2 c3 any; ext_lval asg c2 c3 any;
      mk_or_ok asg c3 h any;
      let (c4, _) = mk_or c3 h any in
      ext_trans c c3 c4;
      ext_scs asg c3 c4 sel;
      scs_take asg c 8 d win;
      ext_scs asg c c2 (S.take d win);
      if dv > k then begin
        scs_drop asg c 8 (dv - k) win;
        scs_take asg c 8 d (S.drop (dv - k) win);
        ext_scs asg c c1 (S.take d (S.drop (dv - k) win));
        assert (S.drop (dv - k) win == S.drop (dv - (k + 1)) tl)
      end
    end
#pop-options

(* ---- writing the bytes a store writes ---- *)

let store_zero (bs:list S.sval) (ys:list S.sval)
  : Lemma (S.store_at bs 0 ys == ys @ S.drop (length ys) bs) = ()

let store_cons (b:S.sval) (bs:list S.sval) (o:nat) (ys:list S.sval)
  : Lemma (S.store_at (b :: bs) (o + 1) ys == b :: S.store_at bs o ys) =
  assert (S.take (o + 1) (b :: bs) == b :: S.take o bs);
  assert (S.drop (o + 1 + length ys) (b :: bs) == S.drop (o + length ys) bs)

(* win with vb written from position j, for the j with delta = k + j, if the bytes fit. *)
let rec spoke (c:circuit) (delta:list lit) (vb:list sscalar) (win:list sscalar) (k:nat)
  : Tot (circuit & lit & list sscalar) (decreases win) =
  match win with
  | [] -> (c, LConst false, [])
  | b :: tl ->
    if length win < length vb then (c, LConst false, win)
    else
      let (c1, h) = eq_bits c delta (const_bits (length delta) k) in
      let (c2, any, rest) = spoke c1 delta vb tl (k + 1) in
      let cur = b :: rest in
      let (c3, front) = smux_list c2 h vb (S.take (length vb) cur) in
      let (c4, any') = mk_or c3 h any in
      (c4, any', front @ S.drop (length vb) cur)

let spoke_post (asg:assignment) (c:circuit) (delta:list lit) (vb win:list sscalar) (k:nat)
               (r:circuit & lit & list sscalar) : prop =
  let (c', any, nb) = r in
  let dv = bval asg c delta in
  let d = length vb in
  ext c c' /\ wf c' any /\ scs_ok c' nb /\ widths_ok 8 nb /\ length nb == length win /\
  (lval asg c' any ==> k <= dv /\ dv - k + d <= length win) /\
  scs_val asg c' nb ==
  (if k <= dv && dv - k + d <= length win
   then S.store_at (scs_val asg c win) (dv - k) (scs_val asg c vb)
   else scs_val asg c win)

#push-options "--z3rlimit 300 --fuel 2 --ifuel 1"
let rec spoke_ok (asg:assignment) (c:circuit) (delta:list lit) (vb win:list sscalar) (k:nat)
  : Lemma (requires wfs c delta /\ scs_ok c win /\ widths_ok 8 win /\ scs_ok c vb /\ widths_ok 8 vb /\
                    k + length win < pow2 (length delta))
          (ensures spoke_post asg c delta vb win k (spoke c delta vb win k))
          (decreases win) =
  let d = length vb in
  match win with
  | [] -> if d = 0 then store_zero [] (scs_val asg c vb) else ()
  | b :: tl ->
    if length win < d then ()
    else begin
      let dv = bval asg c delta in
      const_bits_ok asg c (length delta) k;
      M.small_mod k (pow2 (length delta));
      eq_bits_ok asg c delta (const_bits (length delta) k);
      let (c1, h) = eq_bits c delta (const_bits (length delta) k) in
      assert (lval asg c1 h <==> dv = k);
      ext_wfs c c1 delta; ext_bval asg c c1 delta;
      ext_scs asg c c1 win; ext_scs asg c c1 vb;
      spoke_ok asg c1 delta vb tl (k + 1);
      let (c2, any, rest) = spoke c1 delta vb tl (k + 1) in
      ext_trans c c1 c2;
      ext_wf c1 c2 h; ext_lval asg c1 c2 h;
      ext_scs asg c c2 win; ext_scs asg c c2 vb;
      let cur = b :: rest in
      assert (scs_ok c2 cur /\ widths_ok 8 cur /\ length cur == length win);
      assert (scs_val asg c2 cur == sc_val asg c b :: scs_val asg c2 rest);
      scs_take asg c2 8 d cur; take_length d cur;
      scs_drop asg c2 8 d cur;
      smux_list_ok asg 8 c2 h vb (S.take d cur);
      let (c3, front) = smux_list c2 h vb (S.take d cur) in
      ext_trans c c2 c3;
      ext_wf c2 c3 h; ext_lval asg c2 c3 h;
      ext_wf c2 c3 any; ext_lval asg c2 c3 any;
      mk_or_ok asg c3 h any;
      let (c4, _) = mk_or c3 h any in
      ext_trans c c3 c4;
      ext_scs asg c3 c4 front;
      ext_scs asg c2 c4 (S.drop d cur);
      scs_append asg c4 8 front (S.drop d cur);
      take_drop d cur;
      let v = scs_val asg c2 cur in
      take_drop d v;
      if dv = k then begin
        assert (scs_val asg c2 rest == scs_val asg c tl);
        store_zero (scs_val asg c win) (scs_val asg c vb)
      end else if k < dv && dv - k + d <= length win then
        store_cons (sc_val asg c b) (scs_val asg c tl) (dv - k - 1) (scs_val asg c vb)
      else ()
    end
#pop-options

(* ---- the instructions ---- *)

let sslot (c:circuit) (e:senv) (k:nat) (i:instr) : option sres =
  match i with
  | IAlloca dst cell size live ->
    Some (SOk c ((dst, SInt (sconst 64 0)) :: (cell, sfresh live size) :: e) k (LConst true))
  | ILife cell start ->
    (match sslot_state e cell with
     | Some (_, bytes) -> Some (SOk c ((cell, sfresh start (length bytes)) :: e) k (LConst true))
     | None -> None)
  | ISlotGep dst cell inbounds nuw p it idx ->
    (match sslot_state e cell, sslot_ptr e p, it, seval_operand e it idx with
     | Some (_, bytes), Some x, TInt w, Some (SInt y) ->
       if w > 64 || length bytes >= pow2 64 then None
       else
         let (c', r) = sgep_var (const_bits 64 (length bytes)) c inbounds nuw x y in
         Some (SOk c' ((dst, SInt r) :: e) k (LConst true))
     | _ -> None)
  | ISlotLoad dst cell t p lg ->
    (match sslot_state e cell, sslot_ptr e p with
     | Some (_, bytes), Some x ->
       let bits = S.total_bits t in
       if t = TPtr || bits % 8 <> 0 || lg > length x.bits || length bytes >= pow2 64 then None
       else
         let d = bits / 8 in
         if d > length bytes then Some SDrop
         else
           let (c1, hit, sel) = spick c x.bits d bytes 0 in
           let (c2, ok1) = mk_and c1 (lnot x.poison) hit in
           let (c3, al) = slot_aligned c2 x.bits lg in
           let (c4, ok) = mk_and c3 ok1 al in
           (match ok with
            | LConst false -> Some SDrop
            | _ ->
              match sunflatten t c4 (sflatten sel) with
              | None -> None
              | Some (c5, r) -> Some (SOk c5 ((dst, r) :: e) k ok))
     | _ -> None)
  | IStore cell t a p lg ->
    (match sslot_state e cell, sslot_ptr e p, seval_operand e t a with
     | Some (fl, bytes), Some x, Some va ->
       let bits = S.total_bits t in
       if t = TPtr || bits % 8 <> 0 || lg > length x.bits || length bytes >= pow2 64 then None
       else
         let (c1, vb) = schunks 8 (bits / 8) c (sflatten (slanes va)) in
         let (c2, any, nb) = spoke c1 x.bits vb bytes 0 in
         let (c3, ok1) = mk_and c2 (lnot x.poison) any in
         let (c4, al) = slot_aligned c3 x.bits lg in
         let (c5, ok2) = mk_and c4 ok1 al in
         let (c6, live) = salive c5 fl in
         let (c7, ok) = mk_and c6 ok2 live in
         (match ok with
          | LConst false -> Some SDrop
          | _ -> Some (SOk c7 ((cell, SVec (sconst 8 1 :: nb)) :: e) k ok))
     | _ -> None)
  | _ -> None

let total_lanes (t:ty)
  : Lemma (requires t <> TPtr) (ensures S.total_bits t == lane_count t * lane_width t) = ()

let sslot_alloca_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (c:circuit) (e:senv) (k:nat)
                    (dst cell size:nat) (live:bool)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k (IAlloca dst cell size live) (sslot c e k (IAlloca dst cell size live))) =
  sconst_ok asg c 64 0;
  sfresh_ok asg c live size

let sslot_life_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (c:circuit) (e:senv) (k:nat)
                  (cell:nat) (start:bool)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k (ILife cell start) (sslot c e k (ILife cell start))) =
  sslot_state_ok asg c e cell;
  match sslot_state e cell with
  | Some (_, bytes) -> sfresh_ok asg c start (length bytes)
  | None -> ()

#push-options "--z3rlimit 120 --fuel 1 --ifuel 1"
let sslot_gep_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (c:circuit) (e:senv) (k:nat)
                 (dst cell:nat) (inbounds nuw:bool) (p:operand) (it:ty) (idx:operand)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k (ISlotGep dst cell inbounds nuw p it idx)
                             (sslot c e k (ISlotGep dst cell inbounds nuw p it idx))) =
  sslot_state_ok asg c e cell;
  sslot_ptr_ok asg c e p;
  seval_operand_ok asg c e it idx;
  match sslot_state e cell, sslot_ptr e p, it, seval_operand e it idx with
  | Some (_, bytes), Some x, TInt w, Some (SInt y) ->
    if w > 64 || length bytes >= pow2 64 then ()
    else begin
      let sz = const_bits 64 (length bytes) in
      const_bits_ok asg c 64 (length bytes);
      M.small_mod (length bytes) (pow2 64);
      sgep_var_ok asg sz c inbounds nuw w x y;
      let (c', _) = sgep_var sz c inbounds nuw x y in
      ext_senv asg c c' e
    end
  | _ -> ()
#pop-options

#push-options "--z3rlimit 200 --fuel 1 --ifuel 1"
let sslot_load_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (c:circuit) (e:senv) (k:nat)
                  (dst cell:nat) (t:ty) (p:operand) (lg:nat)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k (ISlotLoad dst cell t p lg) (sslot c e k (ISlotLoad dst cell t p lg))) =
  sslot_state_ok asg c e cell;
  sslot_ptr_ok asg c e p;
  match sslot_state e cell, sslot_ptr e p with
  | Some (_, bytes), Some x ->
    let bits = S.total_bits t in
    if t = TPtr || bits % 8 <> 0 || lg > length x.bits || length bytes >= pow2 64 then ()
    else begin
      let d = bits / 8 in
      if d > length bytes then ()
      else begin
        bval_bound asg c x.bits;
        spick_ok asg c x.bits d bytes 0;
        let (c1, hit, sel) = spick c x.bits d bytes 0 in
        ext_wf c c1 x.poison; ext_lval asg c c1 x.poison;
        lnot_ok asg c1 x.poison;
        mk_and_ok asg c1 (lnot x.poison) hit;
        let (c2, ok1) = mk_and c1 (lnot x.poison) hit in
        ext_trans c c1 c2;
        ext_wfs c c2 x.bits; ext_bval asg c c2 x.bits;
        slot_aligned_ok asg c2 x.bits lg;
        let (c3, al) = slot_aligned c2 x.bits lg in
        ext_wf c2 c3 ok1; ext_lval asg c2 c3 ok1;
        mk_and_ok asg c3 ok1 al;
        let (c4, ok) = mk_and c3 ok1 al in
        ext_trans c2 c3 c4; ext_trans c c2 c4; ext_trans c1 c2 c4;
        ext_scs asg c1 c4 sel;
        match ok with
        | LConst false -> ()
        | _ ->
          sflatten_ok asg c4 8 sel;
          sunflatten_ok asg t c4 (sflatten sel);
          match sunflatten t c4 (sflatten sel) with
          | Some (c5, _) ->
            ext_trans c c4 c5;
            ext_wf c4 c5 ok; ext_lval asg c4 c5 ok;
            ext_senv asg c c5 e;
            if lval asg c4 ok then begin
              assert (lval asg c2 ok1 /\ lval asg c3 al);
              assert (lval asg c1 hit);
              scs_drop asg c 8 (bval asg c x.bits) bytes;
              scs_take asg c 8 d (S.drop (bval asg c x.bits) bytes)
            end
      end
    end
  | _ -> ()
#pop-options

#push-options "--z3rlimit 300 --fuel 1 --ifuel 1"
let sslot_store_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (c:circuit) (e:senv) (k:nat)
                   (cell:nat) (t:ty) (a p:operand) (lg:nat)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k (IStore cell t a p lg) (sslot c e k (IStore cell t a p lg))) =
  sslot_state_ok asg c e cell;
  sslot_ptr_ok asg c e p;
  seval_operand_ok asg c e t a;
  match sslot_state e cell, sslot_ptr e p, seval_operand e t a with
  | Some (fl, bytes), Some x, Some va ->
    let bits = S.total_bits t in
    if t = TPtr || bits % 8 <> 0 || lg > length x.bits || length bytes >= pow2 64 then ()
    else begin
      let d = bits / 8 in
      slanes_ok asg c t va;
      total_lanes t;
      sflatten_ok asg c (lane_width t) (slanes va);
      schunks_ok asg 8 d c (sflatten (slanes va));
      let (c1, vb) = schunks 8 d c (sflatten (slanes va)) in
      assert (scs_val asg c1 vb == S.chunks 8 d (S.lanes_bits (lane_width t) (scs_val asg c (slanes va))));
      ext_wfs c c1 x.bits; ext_bval asg c c1 x.bits;
      ext_scs asg c c1 bytes;
      bval_bound asg c x.bits;
      spoke_ok asg c1 x.bits vb bytes 0;
      let (c2, any, nb) = spoke c1 x.bits vb bytes 0 in
      ext_trans c c1 c2;
      ext_wf c c2 x.poison; ext_lval asg c c2 x.poison;
      lnot_ok asg c2 x.poison;
      mk_and_ok asg c2 (lnot x.poison) any;
      let (c3, ok1) = mk_and c2 (lnot x.poison) any in
      ext_trans c c2 c3;
      ext_wfs c c3 x.bits; ext_bval asg c c3 x.bits;
      slot_aligned_ok asg c3 x.bits lg;
      let (c4, al) = slot_aligned c3 x.bits lg in
      ext_wf c3 c4 ok1; ext_lval asg c3 c4 ok1;
      mk_and_ok asg c4 ok1 al;
      let (c5, ok2) = mk_and c4 ok1 al in
      ext_trans c3 c4 c5; ext_trans c c3 c5;
      ext_sc_ok asg c c5 fl;
      salive_ok asg c5 fl;
      let (c6, live) = salive c5 fl in
      ext_wf c5 c6 ok2; ext_lval asg c5 c6 ok2;
      mk_and_ok asg c6 ok2 live;
      let (c7, ok) = mk_and c6 ok2 live in
      ext_trans c5 c6 c7; ext_trans c c5 c7;
      ext_trans c2 c3 c5; ext_trans c2 c5 c7;
      ext_scs asg c2 c7 nb;
      sconst_ok asg c7 8 1;
      assert_norm (S.wrap 8 1 == 1);
      ext_senv asg c c7 e;
      match ok with
      | LConst false -> ()
      | _ ->
        if lval asg c7 ok then begin
          assert (lval asg c6 ok2 /\ lval asg c6 live);
          assert (lval asg c4 ok1 /\ lval asg c4 al);
          assert (lval asg c2 any);
          assert (sc_val asg c fl == Some 1)
        end
    end
  | _ -> ()
#pop-options

let sslot_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (c:circuit) (e:senv) (k:nat) (i:instr)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k i (sslot c e k i)) =
  match i with
  | IAlloca dst cell size live -> sslot_alloca_ok asg m orc c e k dst cell size live
  | ILife cell start -> sslot_life_ok asg m orc c e k cell start
  | ISlotGep dst cell inbounds nuw p it idx -> sslot_gep_ok asg m orc c e k dst cell inbounds nuw p it idx
  | ISlotLoad dst cell t p lg -> sslot_load_ok asg m orc c e k dst cell t p lg
  | IStore cell t a p lg -> sslot_store_ok asg m orc c e k cell t a p lg
  | _ -> ()

(* A slot instruction on a well-formed object state and slot pointer always gives a result,
   possibly a dropped path: the executor refuses only ill-typed ones. PEquiv.Sym.Slot.Test checks
   which result. *)
let rec const_bits_len (w n:nat) : Lemma (ensures length (const_bits w n) == w) (decreases w) =
  if w = 0 then () else const_bits_len (w - 1) (n / 2)

let sslot_ptr_len (e:senv) (p:operand)
  : Lemma (requires Some? (sslot_ptr e p)) (ensures length (Some?.v (sslot_ptr e p)).bits == 64) =
  match p with
  | OInt n -> const_bits_len 64 n
  | _ -> ()

#push-options "--z3rlimit 60"
let sslot_store_some (c:circuit) (e:senv) (k:nat) (cell:nat) (t:ty) (a p:operand) (lg:nat)
  : Lemma (requires Some? (sslot_state e cell) /\ Some? (sslot_ptr e p) /\ Some? (seval_operand e t a) /\
                    t <> TPtr /\ S.total_bits t % 8 = 0 /\ lg <= 64 /\
                    length (snd (Some?.v (sslot_state e cell))) < pow2 64)
          (ensures Some? (sslot c e k (IStore cell t a p lg))) =
  sslot_ptr_len e p
#pop-options

#push-options "--z3rlimit 60"
let sslot_load_some (c:circuit) (e:senv) (k:nat) (dst cell:nat) (t:ty) (p:operand) (lg:nat)
  : Lemma (requires Some? (sslot_state e cell) /\ Some? (sslot_ptr e p) /\
                    t <> TPtr /\ S.total_bits t % 8 = 0 /\ lg <= 64 /\
                    length (snd (Some?.v (sslot_state e cell))) < pow2 64)
          (ensures Some? (sslot c e k (ISlotLoad dst cell t p lg))) =
  sslot_ptr_len e p
#pop-options
