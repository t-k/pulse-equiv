(* Symbolic execution of one instruction, proved against PEquiv.Sem.exec_instr.

   The result is one of three things, all decided without looking at the
   assignment: the instruction ran (new circuit, environment, freeze counter)
   whenever a condition literal holds, the path is dropped (nothing is claimed
   about it), or (None) this checker does not handle it and refuses the
   function. A dropped path or a false condition never yields a leaf, so a
   miter that asks for a leaf on every input reports it. *)
module PEquiv.Sym.Instr

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Circuit.Word
open PEquiv.Sym.Scalar
open PEquiv.Sym.Ops
open PEquiv.Sym.Value
open PEquiv.Sym.Lanes
open PEquiv.Sym.Ptr
open PEquiv.Sym.Intr
open PEquiv.Sym.Crc
open PEquiv.Sym.Div
open PEquiv.Sym.Tbl
open PEquiv.Sym.F64
module S = PEquiv.Sem

type sres =
  | SOk : circuit -> senv -> nat -> lit -> sres
  | SDrop : sres

(* ---- the scalar specs in the form the lane lifts need ---- *)

let sbin_spec (asg:assignment) (op:binop) (fl:flags) (w:pos)
  : Lemma (f2_spec asg w w (sbin op fl) (S.bin_scalar op fl w)) =
  let aux (c0:circuit) (x y:sscalar)
    : Lemma (requires sc_wf c0 w x /\ sc_wf c0 w y)
            (ensures (match sbin op fl c0 x y with
                      | None -> True
                      | Some (c1, r) ->
                        ext c0 c1 /\ sc_wf c1 w r /\
                        sc_val asg c1 r ==
                        S.lift2 (S.bin_scalar op fl w) (sc_val asg c0 x) (sc_val asg c0 y))) =
    sbin_ok asg op fl w c0 x y
  in
  FStar.Classical.forall_intro_3 (fun c0 x y -> FStar.Classical.move_requires (aux c0 x) y)

let scmp_opt (p:pred) (fl:flags) (c:circuit) (x y:sscalar) : option (circuit & sscalar) =
  Some (scmp p fl c x y)

let scmp_spec (asg:assignment) (p:pred) (fl:flags) (w:pos)
  : Lemma (f2_spec asg w 1 (scmp_opt p fl) (S.cmp_scalar p fl w)) =
  let aux (c0:circuit) (x y:sscalar)
    : Lemma (requires sc_wf c0 w x /\ sc_wf c0 w y)
            (ensures (match scmp_opt p fl c0 x y with
                      | None -> True
                      | Some (c1, r) ->
                        ext c0 c1 /\ sc_wf c1 1 r /\
                        sc_val asg c1 r ==
                        S.lift2 (S.cmp_scalar p fl w) (sc_val asg c0 x) (sc_val asg c0 y))) =
    scmp_ok asg p fl w c0 x y
  in
  FStar.Classical.forall_intro_3 (fun c0 x y -> FStar.Classical.move_requires (aux c0 x) y)

let scast_spec (asg:assignment) (op:castop) (fl:flags) (wf wt:pos)
  : Lemma (requires (match op with | Trunc -> wt < wf | _ -> wf < wt))
          (ensures f1_spec asg wf wt (scast op fl wt) (S.cast_scalar op fl wf wt)) =
  let aux (c0:circuit) (x:sscalar)
    : Lemma (requires sc_wf c0 wf x)
            (ensures (let (c1, r) = scast op fl wt c0 x in
                      ext c0 c1 /\ sc_wf c1 wt r /\
                      sc_val asg c1 r == S.lift1 (S.cast_scalar op fl wf wt) (sc_val asg c0 x))) =
    scast_ok asg op fl wf wt c0 x
  in
  FStar.Classical.forall_intro_2 (fun c0 -> FStar.Classical.move_requires (aux c0))

let sun_spec (asg:assignment) (op:unop) (w:pos)
  : Lemma (requires S.un_width_ok op w)
          (ensures f1_spec asg w w (sun op) (S.un_scalar op w)) =
  let aux (c0:circuit) (x:sscalar)
    : Lemma (requires sc_wf c0 w x)
            (ensures (let (c1, r) = sun op c0 x in
                      ext c0 c1 /\ sc_wf c1 w r /\
                      sc_val asg c1 r == S.lift1 (S.un_scalar op w) (sc_val asg c0 x))) =
    sun_ok asg op w c0 x
  in
  FStar.Classical.forall_intro_2 (fun c0 -> FStar.Classical.move_requires (aux c0))

let scttz_spec (asg:assignment) (zip:bool) (ar rr:range) (w:pos)
  : Lemma (f1_spec asg w w (scttz zip ar rr) (S.cttz_scalar w zip ar rr)) =
  let aux (c0:circuit) (x:sscalar)
    : Lemma (requires sc_wf c0 w x)
            (ensures (let (c1, r) = scttz zip ar rr c0 x in
                      ext c0 c1 /\ sc_wf c1 w r /\
                      sc_val asg c1 r == S.lift1 (S.cttz_scalar w zip ar rr) (sc_val asg c0 x))) =
    scttz_ok asg zip ar rr w c0 x
  in
  FStar.Classical.forall_intro_2 (fun c0 -> FStar.Classical.move_requires (aux c0))

let srange_spec (asg:assignment) (r:range) (w:pos)
  : Lemma (f1_spec asg w w (srange r) (S.range_scalar w r)) =
  let aux (c0:circuit) (x:sscalar)
    : Lemma (requires sc_wf c0 w x)
            (ensures (let (c1, y) = srange r c0 x in
                      ext c0 c1 /\ sc_wf c1 w y /\
                      sc_val asg c1 y == S.lift1 (S.range_scalar w r) (sc_val asg c0 x))) =
    srange_ok asg r w c0 x
  in
  FStar.Classical.forall_intro_2 (fun c0 -> FStar.Classical.move_requires (aux c0))

(* ---- reductions ---- *)

(* One step of llvm.vector.reduce: the bitwise and additive forms are the
   binary operators, the min/max forms a compare and a select. *)
let sred_step (op:redop) (c:circuit) (x y:sscalar) : option (circuit & sscalar) =
  match op with
  | RAdd -> sbin Add no_flags c x y
  | RAnd -> sbin And no_flags c x y
  | ROr -> sbin Or no_flags c x y
  | RXor -> sbin Xor no_flags c x y
  | RUMax -> let (c1, t) = scmp Ult no_flags c x y in Some (sselect c1 t y x)
  | RUMin -> let (c1, t) = scmp Ult no_flags c y x in Some (sselect c1 t y x)
  | RSMax -> let (c1, t) = scmp Slt no_flags c x y in Some (sselect c1 t y x)
  | RSMin -> let (c1, t) = scmp Slt no_flags c y x in Some (sselect c1 t y x)

(* compare (u, v), then keep y when the compare holds and x otherwise *)
let spick_ok (asg:assignment) (p:pred) (w:pos) (c:circuit) (x y u v:sscalar)
  : Lemma (requires sc_wf c w x /\ sc_wf c w y /\ sc_wf c w u /\ sc_wf c w v)
          (ensures (let (c1, t) = scmp p no_flags c u v in
                    let (c2, r) = sselect c1 t y x in
                    ext c c2 /\ sc_wf c2 w r /\
                    sc_val asg c2 r ==
                    (match S.lift2 (S.cmp_scalar p no_flags w) (sc_val asg c u) (sc_val asg c v) with
                     | None -> None
                     | Some cv -> if cv % 2 = 1 then sc_val asg c y else sc_val asg c x))) =
  scmp_ok asg p no_flags w c u v;
  let (c1, t) = scmp p no_flags c u v in
  ext_sc asg c c1 w x; ext_sc asg c c1 w y;
  sselect_ok asg w c1 t y x;
  let (c2, _) = sselect c1 t y x in
  ext_trans c c1 c2

(* The min/max steps of PEquiv.Sem as a compare and a pick. *)
let pick_sem (op:redop) (w:pos) (x y:S.sval)
  : Lemma (ensures
      (match op with
       | RUMax -> S.red_step op w x y == (match S.lift2 (S.cmp_scalar Ult no_flags w) x y with
                                         | None -> None | Some cv -> if cv % 2 = 1 then y else x)
       | RUMin -> S.red_step op w x y == (match S.lift2 (S.cmp_scalar Ult no_flags w) y x with
                                         | None -> None | Some cv -> if cv % 2 = 1 then y else x)
       | RSMax -> S.red_step op w x y == (match S.lift2 (S.cmp_scalar Slt no_flags w) x y with
                                         | None -> None | Some cv -> if cv % 2 = 1 then y else x)
       | RSMin -> S.red_step op w x y == (match S.lift2 (S.cmp_scalar Slt no_flags w) y x with
                                         | None -> None | Some cv -> if cv % 2 = 1 then y else x)
       | _ -> True)) = ()

#push-options "--z3rlimit 60 --fuel 1 --ifuel 1"
let sred_step_ok (asg:assignment) (op:redop) (w:pos) (c:circuit) (x y:sscalar)
  : Lemma (requires sc_wf c w x /\ sc_wf c w y)
          (ensures (match sred_step op c x y with
                    | None -> True
                    | Some (c', r) ->
                      ext c c' /\ sc_wf c' w r /\
                      sc_val asg c' r == S.red_step op w (sc_val asg c x) (sc_val asg c y))) =
  match op with
  | RAdd -> sbin_ok asg Add no_flags w c x y
  | RAnd -> sbin_ok asg And no_flags w c x y
  | ROr -> sbin_ok asg Or no_flags w c x y
  | RXor -> sbin_ok asg Xor no_flags w c x y
  | RUMax -> spick_ok asg Ult w c x y x y; pick_sem op w (sc_val asg c x) (sc_val asg c y)
  | RUMin -> spick_ok asg Ult w c x y y x; pick_sem op w (sc_val asg c x) (sc_val asg c y)
  | RSMax -> spick_ok asg Slt w c x y x y; pick_sem op w (sc_val asg c x) (sc_val asg c y)
  | RSMin -> spick_ok asg Slt w c x y y x; pick_sem op w (sc_val asg c x) (sc_val asg c y)
#pop-options

let rec sred_lanes (op:redop) (c:circuit) (acc:sscalar) (xs:list sscalar)
  : Tot (option (circuit & sscalar)) (decreases xs) =
  match xs with
  | [] -> Some (c, acc)
  | x :: tl ->
    (match sred_step op c acc x with
     | None -> None
     | Some (c1, acc1) -> sred_lanes op c1 acc1 tl)

let rec sred_lanes_ok (asg:assignment) (op:redop) (w:pos) (c:circuit) (acc:sscalar) (xs:list sscalar)
  : Lemma (requires sc_wf c w acc /\ scs_ok c xs /\ widths_ok w xs)
          (ensures (match sred_lanes op c acc xs with
                    | None -> True
                    | Some (c', r) ->
                      ext c c' /\ sc_wf c' w r /\
                      sc_val asg c' r == S.red_lanes op w (sc_val asg c acc) (scs_val asg c xs)))
          (decreases xs) =
  match xs with
  | [] -> ()
  | x :: tl ->
    sred_step_ok asg op w c acc x;
    (match sred_step op c acc x with
     | None -> ()
     | Some (c1, acc1) ->
       ext_scs asg c c1 tl;
       sred_lanes_ok asg op w c1 acc1 tl;
       (match sred_lanes op c1 acc1 tl with
        | None -> ()
        | Some (c', _) -> ext_trans c c1 c'))

(* ---- instructions ---- *)

let bind_result (c:circuit) (e:senv) (k:nat) (dst:nat) (v:option svalue) : option sres =
  match v with
  | None -> None
  | Some v -> Some (SOk c ((dst, v) :: e) k (LConst true))

let cast_shape_ok (op:castop) (from into:ty) : bool =
  (match from, into with
   | TInt _, TInt _ -> true
   | TVec l1 _, TVec l2 _ -> l1 = l2
   | _ -> false) &&
  (match op with
   | Trunc -> lane_width into < lane_width from
   | _ -> lane_width from < lane_width into)

(* `sz` is the size of the buffer in bytes, as 64 bits. *)
(* A pointer comparison: the comparison of the offsets, and the guard that both are
   poison-free only if they lie in [0, size] (S.cmp_ptr is stuck otherwise). *)
let scmp_ptr (sz:list lit) (c:circuit) (p:pred) (fl:flags) (x y:sscalar) : circuit & sscalar & lit =
  let (c1, r) = scmp p fl c x y in
  let (c2, outx) = ult_word c1 sz x.bits in
  let (c3, outy) = ult_word c2 sz y.bits in
  let (c4, out) = mk_or c3 outx outy in
  let (c5, pz) = mk_or c4 x.poison y.poison in
  let (c6, g) = mk_or c5 pz (lnot out) in
  (c6, r, g)

#push-options "--z3rlimit 80 --fuel 1 --ifuel 1"
let scmp_ptr_ok (asg:assignment) (m:S.memory) (sz:list lit) (c:circuit) (p:pred) (fl:flags) (x y:sscalar)
  : Lemma (requires wfs c sz /\ length sz == 64 /\ bval asg c sz == length m /\
                    sc_wf c 64 x /\ sc_wf c 64 y /\ S.ptr_pred_ok p fl)
          (ensures (let (c', r, g) = scmp_ptr sz c p fl x y in
                    ext c c' /\ sc_wf c' 1 r /\ wf c' g /\
                    (lval asg c' g ==>
                     S.cmp_ptr m p fl (sc_val asg c x) (sc_val asg c y) == S.Ok (S.VInt (sc_val asg c' r))))) =
  scmp_ok asg p fl 64 c x y;
  let (c1, r) = scmp p fl c x y in
  ext_wfs c c1 sz; ext_bval asg c c1 sz;
  ext_wfs c c1 x.bits; ext_bval asg c c1 x.bits;
  ext_wfs c c1 y.bits; ext_bval asg c c1 y.bits;
  ext_wf c c1 x.poison; ext_lval asg c c1 x.poison;
  ext_wf c c1 y.poison; ext_lval asg c c1 y.poison;
  ult_word_ok asg c1 sz x.bits;
  let (c2, outx) = ult_word c1 sz x.bits in
  ext_wfs c1 c2 sz; ext_bval asg c1 c2 sz;
  ext_wfs c1 c2 y.bits; ext_bval asg c1 c2 y.bits;
  ult_word_ok asg c2 sz y.bits;
  let (c3, outy) = ult_word c2 sz y.bits in
  ext_wf c2 c3 outx; ext_lval asg c2 c3 outx;
  mk_or_ok asg c3 outx outy;
  let (c4, out) = mk_or c3 outx outy in
  ext_trans c c1 c2; ext_trans c c2 c3; ext_trans c c3 c4;
  ext_wf c c4 x.poison; ext_lval asg c c4 x.poison;
  ext_wf c c4 y.poison; ext_lval asg c c4 y.poison;
  mk_or_ok asg c4 x.poison y.poison;
  let (c5, pz) = mk_or c4 x.poison y.poison in
  ext_wf c4 c5 out; ext_lval asg c4 c5 out;
  lnot_ok asg c5 out;
  mk_or_ok asg c5 pz (lnot out);
  let (c6, g) = mk_or c5 pz (lnot out) in
  ext_trans c c4 c5; ext_trans c c5 c6;
  ext_trans c1 c2 c3; ext_trans c1 c3 c4; ext_trans c1 c4 c5; ext_trans c1 c5 c6;
  ext_sc asg c1 c6 1 r
#pop-options

let rec snoundef_lanes (c:circuit) (xs:list sscalar) : circuit & lit =
  match xs with
  | [] -> (c, LConst true)
  | x :: tl ->
    let (c1, g1) = snoundef_lanes c tl in
    mk_and c1 (lnot x.poison) g1

let rec snoundef_lanes_ok (asg:assignment) (c:circuit) (xs:list sscalar)
  : Lemma (requires scs_ok c xs)
          (ensures (let (c', g) = snoundef_lanes c xs in
                    ext c c' /\ wf c' g /\
                    lval asg c' g == List.Tot.for_all Some? (scs_val asg c xs)))
          (decreases xs) =
  match xs with
  | [] -> ()
  | x :: tl ->
    snoundef_lanes_ok asg c tl;
    let (c1, g1) = snoundef_lanes c tl in
    ext_wf c c1 x.poison;
    ext_lval asg c c1 x.poison;
    lnot_ok asg c1 x.poison;
    mk_and_ok asg c1 (lnot x.poison) g1;
    let (c2, _) = mk_and c1 (lnot x.poison) g1 in
    ext_trans c c1 c2

let sexec_instr (sz:list lit) (c:circuit) (e:senv) (k:nat) (i:instr) : option sres =
  match i with
  | IBin dst op fl t a b ->
    (match seval_operand e t a, seval_operand e t b with
     | Some va, Some vb ->
       if t = TPtr then None
       else (match smap2 (sbin op fl) c (slanes va) (slanes vb) with
             | None -> None
             | Some (c', rs) -> bind_result c' e k dst (srebuild t rs))
     | _ -> None)
  | ICmp dst p fl TPtr a b ->
    (match seval_operand e TPtr a, seval_operand e TPtr b with
     | Some (SPtr x), Some (SPtr y) ->
       if length sz <> 64 || not (S.ptr_pred_ok p fl) then None
       else
         let (c', r, g) = scmp_ptr sz c p fl x y in
         Some (SOk c' ((dst, SInt r) :: e) k g)
     | _ -> None)
  | ICmp dst p fl t a b ->
    (match seval_operand e t a, seval_operand e t b with
     | Some va, Some vb ->
       if t = TPtr then None
       else (match smap2 (scmp_opt p fl) c (slanes va) (slanes vb) with
             | None -> None
             | Some (c', rs) -> bind_result c' e k dst (srebuild t rs))
     | _ -> None)
  | ICast dst op fl from a into ->
    (match seval_operand e from a with
     | Some va ->
       if not (cast_shape_ok op from into) then None
       else
         let (c', rs) = smap1 (scast op fl (lane_width into)) c (slanes va) in
         bind_result c' e k dst (srebuild into rs)
     | None -> None)
  | ISelect dst ct cnd t a b ->
    (match seval_operand e ct cnd, seval_operand e t a, seval_operand e t b with
     | Some vc, Some va, Some vb ->
       (match ct, vc, t, va, vb with
        | TInt 1, SInt cd, TInt _, SInt x, SInt y ->
          let (c', r) = sselect c cd x y in
          Some (SOk c' ((dst, SInt r) :: e) k (LConst true))
        | TVec l 1, SVec cs, TVec l2 _, SVec xs, SVec ys ->
          if l <> l2 then None
          else
            let (c', rs) = sselect_lanes c cs xs ys in
            bind_result c' e k dst (srebuild t rs)
        | _ -> None)
     | _ -> None)
  | IGep dst inbounds p off ->
    (match seval_operand e TPtr p with
     | Some (SPtr x) ->
       if length sz <> 64 then None
       else
         let (c', y) = sgep_const sz c inbounds x off in
         Some (SOk c' ((dst, SPtr y) :: e) k (LConst true))
     | _ -> None)
  | IGepV dst inbounds nuw p it idx ->
    (match it, seval_operand e TPtr p, seval_operand e it idx with
     | TInt w, Some (SPtr x), Some (SInt y) ->
       if length sz <> 64 || w > 64 then None
       else
         let (c', r) = sgep_var sz c inbounds nuw x y in
         Some (SOk c' ((dst, SPtr r) :: e) k (LConst true))
     | _ -> None)
  | ICttz dst t a zip ar rr ->
    (match seval_operand e t a with
     | Some va ->
       if t = TPtr then None
       else
         let (c', rs) = smap1 (scttz zip ar rr) c (slanes va) in
         bind_result c' e k dst (srebuild t rs)
     | None -> None)
  | IRange dst t a r ->
    (match seval_operand e t a with
     | Some va ->
       if t = TPtr then None
       else
         let (c', rs) = smap1 (srange r) c (slanes va) in
         bind_result c' e k dst (srebuild t rs)
     | None -> None)
  | INoundef t a ->
    (match seval_operand e t a with
     | Some va ->
       if t = TPtr then None
       else
         let (c', g) = snoundef_lanes c (slanes va) in
         Some (SOk c' e k g)
     | None -> None)
  | IFCmp dst p a b ->
    (match seval_operand e (TInt 64) a, seval_operand e (TInt 64) b with
     | Some (SInt x), Some (SInt y) ->
       if length x.bits <> 64 || length y.bits <> 64 then None
       else
         let (c', r) = sfcmp p c x y in
         Some (SOk c' ((dst, SInt r) :: e) k (LConst true))
     | _, _ -> None)
  | ITbl dst t ts idx ->
    if not (S.tbl_shape_ok t (length ts)) then None
    else
      (match seval_tables e ts, seval_operand e t idx with
       | Some table, Some vi ->
         let (c', rs) = stbl c table (slanes vi) in
         bind_result c' e k dst (Some (SVec rs))
       | _ -> None)
  | IReduce dst op t a ->
    (match t, seval_operand e t a with
     | TVec _ _, Some va ->
       (match slanes va with
        | x :: tl ->
          (match sred_lanes op c x tl with
           | None -> None
           | Some (c', r) -> Some (SOk c' ((dst, SInt r) :: e) k (LConst true)))
        | [] -> None)
     | _ -> None)
  | IUn dst op t a ->
    (match seval_operand e t a with
     | Some va ->
       if t = TPtr || not (S.un_width_ok op (lane_width t)) then None
       else
         let (c', rs) = smap1 (sun op) c (slanes va) in
         bind_result c' e k dst (srebuild t rs)
     | None -> None)
  | IFsh dst left t a b z ->
    (match t, seval_operand e t a, seval_operand e t b, seval_operand e t z with
     | TInt _, Some (SInt x), Some (SInt y), Some (SInt u) ->
       (match sfsh left c x y u with
        | None -> None
        | Some (c', r) -> Some (SOk c' ((dst, SInt r) :: e) k (LConst true)))
     | _ -> None)
  | ICmp3 dst signed from a b into ->
    (match from, into, seval_operand e from a, seval_operand e from b with
     | TInt _, TInt wt, Some (SInt x), Some (SInt y) ->
       if wt < 2 then None
       else
         let (c', r) = scmp3 signed wt c x y in
         Some (SOk c' ((dst, SInt r) :: e) k (LConst true))
     | _ -> None)
  | ICrc dst poly rt a dt b n ->
    (match rt, dt, seval_operand e rt a, seval_operand e dt b with
     | TInt wr, TInt _, Some (SInt x), Some (SInt y) ->
       (match scrc poly wr n c x y with
        | None -> None
        | Some (c', r) -> Some (SOk c' ((dst, SInt r) :: e) k (LConst true)))
     | _ -> None)
  | IDiv dst signed rem exact t a b ->
    (* The path continues only where the division is defined. *)
    (match t, seval_operand e t a, seval_operand e t b with
     | TInt _, Some (SInt x), Some (SInt y) ->
       let (c', r, g) = sdiv signed rem exact c x y in
       Some (SOk c' ((dst, SInt r) :: e) k g)
     | _ -> None)
  | _ -> None     (* load, bitcast, freeze: handled in PEquiv.Sym.Mem *)

let sres_spec (asg:assignment) (m:S.memory) (orc:S.oracle) (c:circuit) (e:senv) (k:nat) (i:instr)
              (r:option sres) : prop =
  match r with
  | None -> True
  | Some SDrop -> True
  | Some (SOk c' e' k' g) ->
    ext c c' /\ senv_ok c' e' /\ wf c' g /\
    (lval asg c' g ==> S.exec_instr m orc (senv_val asg c e) k i == S.Ok (senv_val asg c' e', k'))

(* The buffer size the executor is given is the size of the concrete buffer. *)
let size_ok (asg:assignment) (c:circuit) (sz:list lit) (m:S.memory) : prop =
  wfs c sz /\ length sz == 64 /\ bval asg c sz == length m

#push-options "--z3rlimit 80 --fuel 2 --ifuel 2"
let sexec_bin_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (sz:list lit) (c:circuit) (e:senv) (k:nat)
                 (dst:nat) (op:binop) (fl:flags) (t:ty) (a b:operand)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k (IBin dst op fl t a b)
                             (sexec_instr sz c e k (IBin dst op fl t a b))) =
  seval_operand_ok asg c e t a;
  seval_operand_ok asg c e t b;
  match seval_operand e t a, seval_operand e t b with
  | Some va, Some vb ->
    if t = TPtr then ()
    else begin
      let w = lane_width t in
      slanes_ok asg c t va; slanes_ok asg c t vb;
      sbin_spec asg op fl w;
      smap2_ok asg w w (sbin op fl) (S.bin_scalar op fl w) c (slanes va) (slanes vb);
      match smap2 (sbin op fl) c (slanes va) (slanes vb) with
      | None -> ()
      | Some (c', rs) ->
        srebuild_ok asg c' t w rs;
        ext_senv asg c c' e
    end
  | _ -> ()

let sexec_cmp_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (sz:list lit) (c:circuit) (e:senv) (k:nat)
                 (dst:nat) (p:pred) (fl:flags) (t:ty) (a b:operand)
  : Lemma (requires senv_ok c e /\ size_ok asg c sz m)
          (ensures sres_spec asg m orc c e k (ICmp dst p fl t a b)
                             (sexec_instr sz c e k (ICmp dst p fl t a b))) =
  seval_operand_ok asg c e t a;
  seval_operand_ok asg c e t b;
  if t = TPtr then begin
    match seval_operand e TPtr a, seval_operand e TPtr b with
    | Some (SPtr x), Some (SPtr y) ->
      if length sz = 64 && S.ptr_pred_ok p fl then begin
        scmp_ptr_ok asg m sz c p fl x y;
        let (c', r, _) = scmp_ptr sz c p fl x y in
        ext_senv asg c c' e
      end
    | _ -> ()
  end else
  match seval_operand e t a, seval_operand e t b with
  | Some va, Some vb ->
    if t = TPtr then ()
    else begin
      let w = lane_width t in
      slanes_ok asg c t va; slanes_ok asg c t vb;
      scmp_spec asg p fl w;
      smap2_ok asg w 1 (scmp_opt p fl) (S.cmp_scalar p fl w) c (slanes va) (slanes vb);
      match smap2 (scmp_opt p fl) c (slanes va) (slanes vb) with
      | None -> ()
      | Some (c', rs) ->
        srebuild_ok asg c' t 1 rs;
        ext_senv asg c c' e
    end
  | _ -> ()

let sexec_cast_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (sz:list lit) (c:circuit) (e:senv) (k:nat)
                  (dst:nat) (op:castop) (fl:flags) (from:ty) (a:operand) (into:ty)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k (ICast dst op fl from a into)
                             (sexec_instr sz c e k (ICast dst op fl from a into))) =
  seval_operand_ok asg c e from a;
  match seval_operand e from a with
  | Some va ->
    if not (cast_shape_ok op from into) then ()
    else begin
      let wf = lane_width from in
      let wt = lane_width into in
      slanes_ok asg c from va;
      scast_spec asg op fl wf wt;
      smap1_ok asg wf wt (scast op fl wt) (S.cast_scalar op fl wf wt) c (slanes va);
      let (c', rs) = smap1 (scast op fl wt) c (slanes va) in
      srebuild_ok asg c' into wt rs;
      ext_senv asg c c' e
    end
  | None -> ()

let sexec_range_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (sz:list lit) (c:circuit) (e:senv) (k:nat)
                   (dst:nat) (t:ty) (a:operand) (r:range)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k (IRange dst t a r)
                             (sexec_instr sz c e k (IRange dst t a r))) =
  seval_operand_ok asg c e t a;
  match seval_operand e t a with
  | Some va ->
    if t = TPtr then ()
    else begin
      let w = lane_width t in
      slanes_ok asg c t va;
      srange_spec asg r w;
      smap1_ok asg w w (srange r) (S.range_scalar w r) c (slanes va);
      let (c', rs) = smap1 (srange r) c (slanes va) in
      srebuild_ok asg c' t w rs;
      ext_senv asg c c' e
    end
  | None -> ()

(* The range of a call result is taken on every integer and vector operand: refusing one would be
   sound, but every call with a range attribute would then be refused. *)
let sexec_range_some (sz:list lit) (c:circuit) (e:senv) (k:nat) (dst:nat) (t:ty) (a:operand) (r:range)
  : Lemma (requires senv_ok c e /\ Some? (seval_operand e t a) /\ t <> TPtr)
          (ensures Some? (sexec_instr sz c e k (IRange dst t a r))) =
  let asg : assignment = fun _ -> false in
  seval_operand_ok asg c e t a;
  let Some va = seval_operand e t a in
  let w = lane_width t in
  slanes_ok asg c t va;
  srange_spec asg r w;
  smap1_ok asg w w (srange r) (S.range_scalar w r) c (slanes va);
  let (c', rs) = smap1 (srange r) c (slanes va) in
  srebuild_ok asg c' t w rs

let sexec_noundef_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (sz:list lit) (c:circuit) (e:senv) (k:nat)
                     (t:ty) (a:operand)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k (INoundef t a)
                             (sexec_instr sz c e k (INoundef t a))) =
  seval_operand_ok asg c e t a;
  match seval_operand e t a with
  | Some va ->
    if t = TPtr then ()
    else begin
      slanes_ok asg c t va;
      snoundef_lanes_ok asg c (slanes va);
      let (c', _) = snoundef_lanes c (slanes va) in
      ext_senv asg c c' e
    end
  | None -> ()

let sexec_noundef_some (sz:list lit) (c:circuit) (e:senv) (k:nat) (t:ty) (a:operand)
  : Lemma (requires senv_ok c e /\ Some? (seval_operand e t a) /\ t <> TPtr)
          (ensures Some? (sexec_instr sz c e k (INoundef t a))) = ()

let sexec_fcmp_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (sz:list lit) (c:circuit) (e:senv) (k:nat)
                  (dst:nat) (p:fpred) (a b:operand)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k (IFCmp dst p a b)
                             (sexec_instr sz c e k (IFCmp dst p a b))) =
  seval_operand_ok asg c e (TInt 64) a;
  seval_operand_ok asg c e (TInt 64) b;
  match seval_operand e (TInt 64) a, seval_operand e (TInt 64) b with
  | Some (SInt x), Some (SInt y) ->
    if length x.bits <> 64 || length y.bits <> 64 then ()
    else begin
      sfcmp_ok asg p c x y;
      let (c', _) = sfcmp p c x y in
      ext_senv asg c c' e
    end
  | _, _ -> ()

let sexec_tbl_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (sz:list lit) (c:circuit) (e:senv) (k:nat)
                 (dst:nat) (t:ty) (ts:list operand) (idx:operand)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k (ITbl dst t ts idx)
                             (sexec_instr sz c e k (ITbl dst t ts idx))) =
  if not (S.tbl_shape_ok t (length ts)) then ()
  else begin
    seval_tables_ok asg c e ts;
    seval_operand_ok asg c e t idx;
    match seval_tables e ts, seval_operand e t idx with
    | Some table, Some vi ->
      slanes_ok asg c t vi;
      stbl_ok asg c table (slanes vi);
      let (c', rs) = stbl c table (slanes vi) in
      ext_senv asg c c' e
    | _ -> ()
  end

(* The table lookup is taken whenever its operands evaluate: refusing would be sound, but every
   function that uses it would then be refused. *)
let sexec_tbl_some (sz:list lit) (c:circuit) (e:senv) (k:nat) (dst:nat) (t:ty) (ts:list operand) (idx:operand)
  : Lemma (requires S.tbl_shape_ok t (length ts) /\ Some? (seval_tables e ts) /\ Some? (seval_operand e t idx))
          (ensures Some? (sexec_instr sz c e k (ITbl dst t ts idx))) = ()

let sexec_cttz_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (sz:list lit) (c:circuit) (e:senv) (k:nat)
                  (dst:nat) (t:ty) (a:operand) (zip:bool) (ar rr:range)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k (ICttz dst t a zip ar rr)
                             (sexec_instr sz c e k (ICttz dst t a zip ar rr))) =
  seval_operand_ok asg c e t a;
  match seval_operand e t a with
  | Some va ->
    if t = TPtr then ()
    else begin
      let w = lane_width t in
      slanes_ok asg c t va;
      scttz_spec asg zip ar rr w;
      smap1_ok asg w w (scttz zip ar rr) (S.cttz_scalar w zip ar rr) c (slanes va);
      let (c', rs) = smap1 (scttz zip ar rr) c (slanes va) in
      srebuild_ok asg c' t w rs;
      ext_senv asg c c' e
    end
  | None -> ()

let sexec_un_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (sz:list lit) (c:circuit) (e:senv) (k:nat)
                (dst:nat) (op:unop) (t:ty) (a:operand)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k (IUn dst op t a)
                             (sexec_instr sz c e k (IUn dst op t a))) =
  seval_operand_ok asg c e t a;
  match seval_operand e t a with
  | Some va ->
    if t = TPtr || not (S.un_width_ok op (lane_width t)) then ()
    else begin
      let w = lane_width t in
      slanes_ok asg c t va;
      sun_spec asg op w;
      smap1_ok asg w w (sun op) (S.un_scalar op w) c (slanes va);
      let (c', rs) = smap1 (sun op) c (slanes va) in
      srebuild_ok asg c' t w rs;
      ext_senv asg c c' e
    end
  | None -> ()

let sexec_fsh_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (sz:list lit) (c:circuit) (e:senv) (k:nat)
                 (dst:nat) (left:bool) (t:ty) (a b z:operand)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k (IFsh dst left t a b z)
                             (sexec_instr sz c e k (IFsh dst left t a b z))) =
  seval_operand_ok asg c e t a;
  seval_operand_ok asg c e t b;
  seval_operand_ok asg c e t z;
  match t, seval_operand e t a, seval_operand e t b, seval_operand e t z with
  | TInt w, Some (SInt x), Some (SInt y), Some (SInt u) ->
    sfsh_ok asg left w c x y u;
    (match sfsh left c x y u with
     | None -> ()
     | Some (c', _) -> ext_senv asg c c' e)
  | _ -> ()

let sexec_cmp3_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (sz:list lit) (c:circuit) (e:senv) (k:nat)
                  (dst:nat) (signed:bool) (from:ty) (a b:operand) (into:ty)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k (ICmp3 dst signed from a b into)
                             (sexec_instr sz c e k (ICmp3 dst signed from a b into))) =
  seval_operand_ok asg c e from a;
  seval_operand_ok asg c e from b;
  match from, into, seval_operand e from a, seval_operand e from b with
  | TInt wf, TInt wt, Some (SInt x), Some (SInt y) ->
    if wt < 2 then ()
    else begin
      scmp3_ok asg signed wf wt c x y;
      let (c', _) = scmp3 signed wt c x y in
      ext_senv asg c c' e
    end
  | _ -> ()

let sexec_crc_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (sz:list lit) (c:circuit) (e:senv) (k:nat)
                 (dst:nat) (poly:nat) (rt:ty) (a:operand) (dt:ty) (b:operand) (n:nat)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k (ICrc dst poly rt a dt b n)
                             (sexec_instr sz c e k (ICrc dst poly rt a dt b n))) =
  seval_operand_ok asg c e rt a;
  seval_operand_ok asg c e dt b;
  match rt, dt, seval_operand e rt a, seval_operand e dt b with
  | TInt wr, TInt wd, Some (SInt x), Some (SInt y) ->
    scrc_ok asg poly wr wd n c x y;
    (match scrc poly wr n c x y with
     | None -> ()
     | Some (c', _) -> ext_senv asg c c' e)
  | _ -> ()

let sexec_div_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (sz:list lit) (c:circuit) (e:senv) (k:nat)
                 (dst:nat) (signed rem exact:bool) (t:ty) (a b:operand)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k (IDiv dst signed rem exact t a b)
                             (sexec_instr sz c e k (IDiv dst signed rem exact t a b))) =
  seval_operand_ok asg c e t a;
  seval_operand_ok asg c e t b;
  match t, seval_operand e t a, seval_operand e t b with
  | TInt w, Some (SInt x), Some (SInt y) ->
    sdiv_ok asg signed rem exact w c x y;
    let (c', _, _) = sdiv signed rem exact c x y in
    ext_senv asg c c' e
  | _ -> ()

let sexec_select_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (sz:list lit) (c:circuit) (e:senv) (k:nat)
                    (dst:nat) (ct:ty) (cnd:operand) (t:ty) (a b:operand)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k (ISelect dst ct cnd t a b)
                             (sexec_instr sz c e k (ISelect dst ct cnd t a b))) =
  seval_operand_ok asg c e ct cnd;
  seval_operand_ok asg c e t a;
  seval_operand_ok asg c e t b;
  match seval_operand e ct cnd, seval_operand e t a, seval_operand e t b with
  | Some vc, Some va, Some vb ->
    (match ct, vc, t, va, vb with
     | TInt 1, SInt cd, TInt w, SInt x, SInt y ->
       sselect_ok asg w c cd x y;
       let (c', _) = sselect c cd x y in
       ext_senv asg c c' e
     | TVec l 1, SVec cs, TVec l2 w, SVec xs, SVec ys ->
       if l <> l2 then ()
       else begin
         sselect_lanes_ok asg w c cs xs ys;
         let (c', rs) = sselect_lanes c cs xs ys in
         srebuild_ok asg c' t w rs;
         ext_senv asg c c' e
       end
     | _ -> ())
  | _ -> ()

let sexec_reduce_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (sz:list lit) (c:circuit) (e:senv) (k:nat)
                    (dst:nat) (op:redop) (t:ty) (a:operand)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k (IReduce dst op t a)
                             (sexec_instr sz c e k (IReduce dst op t a))) =
  seval_operand_ok asg c e t a;
  match t, seval_operand e t a with
  | TVec _ _, Some va ->
    let w = lane_width t in
    slanes_ok asg c t va;
    (match slanes va with
     | x :: tl ->
       sred_lanes_ok asg op w c x tl;
       (match sred_lanes op c x tl with
        | None -> ()
        | Some (c', _) -> ext_senv asg c c' e)
     | [] -> ())
  | _ -> ()

let sexec_gep_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (sz:list lit) (c:circuit) (e:senv) (k:nat)
                 (dst:nat) (inbounds:bool) (p:operand) (off:nat)
  : Lemma (requires senv_ok c e /\ size_ok asg c sz m)
          (ensures sres_spec asg m orc c e k (IGep dst inbounds p off)
                             (sexec_instr sz c e k (IGep dst inbounds p off))) =
  seval_operand_ok asg c e TPtr p;
  match seval_operand e TPtr p with
  | Some (SPtr x) ->
    sgep_const_ok asg sz c inbounds x off;
    let (c', _) = sgep_const sz c inbounds x off in
    ext_senv asg c c' e
  | _ -> ()

let sexec_gepv_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (sz:list lit) (c:circuit) (e:senv) (k:nat)
                  (dst:nat) (inbounds nuw:bool) (p:operand) (it:ty) (idx:operand)
  : Lemma (requires senv_ok c e /\ size_ok asg c sz m)
          (ensures sres_spec asg m orc c e k (IGepV dst inbounds nuw p it idx)
                             (sexec_instr sz c e k (IGepV dst inbounds nuw p it idx))) =
  seval_operand_ok asg c e TPtr p;
  seval_operand_ok asg c e it idx;
  match it, seval_operand e TPtr p, seval_operand e it idx with
  | TInt w, Some (SPtr x), Some (SInt y) ->
    if w > 64 then ()
    else begin
      sgep_var_ok asg sz c inbounds nuw w x y;
      let (c', _) = sgep_var sz c inbounds nuw x y in
      ext_senv asg c c' e
    end
  | _ -> ()
#pop-options

let sexec_instr_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (sz:list lit) (c:circuit) (e:senv) (k:nat) (i:instr)
  : Lemma (requires senv_ok c e /\ size_ok asg c sz m)
          (ensures sres_spec asg m orc c e k i (sexec_instr sz c e k i)) =
  match i with
  | IBin dst op fl t a b -> sexec_bin_ok asg m orc sz c e k dst op fl t a b
  | ICmp dst p fl t a b -> sexec_cmp_ok asg m orc sz c e k dst p fl t a b
  | ICast dst op fl from a into -> sexec_cast_ok asg m orc sz c e k dst op fl from a into
  | ISelect dst ct cnd t a b -> sexec_select_ok asg m orc sz c e k dst ct cnd t a b
  | IGep dst inbounds p off -> sexec_gep_ok asg m orc sz c e k dst inbounds p off
  | IGepV dst inbounds nuw p it idx -> sexec_gepv_ok asg m orc sz c e k dst inbounds nuw p it idx
  | ICttz dst t a zip ar rr -> sexec_cttz_ok asg m orc sz c e k dst t a zip ar rr
  | IRange dst t a r -> sexec_range_ok asg m orc sz c e k dst t a r
  | INoundef t a -> sexec_noundef_ok asg m orc sz c e k t a
  | IFCmp dst p a b -> sexec_fcmp_ok asg m orc sz c e k dst p a b
  | ITbl dst t ts idx -> sexec_tbl_ok asg m orc sz c e k dst t ts idx
  | IReduce dst op t a -> sexec_reduce_ok asg m orc sz c e k dst op t a
  | IUn dst op t a -> sexec_un_ok asg m orc sz c e k dst op t a
  | IFsh dst left t a b z -> sexec_fsh_ok asg m orc sz c e k dst left t a b z
  | ICmp3 dst signed from a b into -> sexec_cmp3_ok asg m orc sz c e k dst signed from a b into
  | ICrc dst poly rt a dt b n -> sexec_crc_ok asg m orc sz c e k dst poly rt a dt b n
  | IDiv dst signed rem exact t a b -> sexec_div_ok asg m orc sz c e k dst signed rem exact t a b
  | _ -> ()
