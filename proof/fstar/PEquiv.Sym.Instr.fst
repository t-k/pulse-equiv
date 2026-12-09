(* Symbolic execution of one instruction, proved against PEquiv.Sem.exec_instr.

   The result is one of three things, all decided without looking at the
   assignment: the instruction ran (new circuit, environment, freeze counter),
   it is undefined behaviour on every input, or (None) this checker does not
   handle it and refuses the function. *)
module PEquiv.Sym.Instr

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Sym.Scalar
open PEquiv.Sym.Ops
open PEquiv.Sym.Value
open PEquiv.Sym.Lanes
module S = PEquiv.Sem

type sres =
  | SOk : circuit -> senv -> nat -> sres
  | SUBad : sres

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

(* ---- instructions ---- *)

let bind_result (c:circuit) (e:senv) (k:nat) (dst:nat) (v:option svalue) : option sres =
  match v with
  | None -> None
  | Some v -> Some (SOk c ((dst, v) :: e) k)

let cast_shape_ok (op:castop) (from into:ty) : bool =
  (match from, into with
   | TInt _, TInt _ -> true
   | TVec l1 _, TVec l2 _ -> l1 = l2
   | _ -> false) &&
  (match op with
   | Trunc -> lane_width into < lane_width from
   | _ -> lane_width from < lane_width into)

(* `n` is the size of the buffer in bytes. *)
let sexec_instr (n:nat) (c:circuit) (e:senv) (k:nat) (i:instr) : option sres =
  match i with
  | IBin dst op fl t a b ->
    (match seval_operand e t a, seval_operand e t b with
     | Some va, Some vb ->
       if t = TPtr then None
       else (match smap2 (sbin op fl) c (slanes va) (slanes vb) with
             | None -> None
             | Some (c', rs) -> bind_result c' e k dst (srebuild t rs))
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
          Some (SOk c' ((dst, SInt r) :: e) k)
        | TVec l 1, SVec cs, TVec l2 _, SVec xs, SVec ys ->
          if l <> l2 then None
          else
            let (c', rs) = sselect_lanes c cs xs ys in
            bind_result c' e k dst (srebuild t rs)
        | _ -> None)
     | _ -> None)
  | IGep dst inbounds p off ->
    (match seval_operand e TPtr p with
     | Some (SPtr None) -> Some (SOk c ((dst, SPtr None) :: e) k)
     | Some (SPtr (Some o)) ->
       if inbounds && o + off > n then Some (SOk c ((dst, SPtr None) :: e) k)
       else Some (SOk c ((dst, SPtr (Some (o + off))) :: e) k)
     | _ -> None)
  | ICttz dst t a zip ar rr ->
    (match seval_operand e t a with
     | Some va ->
       if t = TPtr then None
       else
         let (c', rs) = smap1 (scttz zip ar rr) c (slanes va) in
         bind_result c' e k dst (srebuild t rs)
     | None -> None)
  | _ -> None     (* load, bitcast, freeze: not yet *)

let sres_spec (asg:assignment) (m:S.memory) (orc:S.oracle) (c:circuit) (e:senv) (k:nat) (i:instr)
              (r:option sres) : prop =
  match r with
  | None -> True
  | Some SUBad -> S.exec_instr m orc (senv_val asg c e) k i == S.Bad S.EUB
  | Some (SOk c' e' k') ->
    ext c c' /\ senv_ok c' e' /\
    S.exec_instr m orc (senv_val asg c e) k i == S.Ok (senv_val asg c' e', k')

#push-options "--z3rlimit 80 --fuel 2 --ifuel 2"
let sexec_bin_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (n:nat) (c:circuit) (e:senv) (k:nat)
                 (dst:nat) (op:binop) (fl:flags) (t:ty) (a b:operand)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k (IBin dst op fl t a b)
                             (sexec_instr n c e k (IBin dst op fl t a b))) =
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

let sexec_cmp_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (n:nat) (c:circuit) (e:senv) (k:nat)
                 (dst:nat) (p:pred) (fl:flags) (t:ty) (a b:operand)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k (ICmp dst p fl t a b)
                             (sexec_instr n c e k (ICmp dst p fl t a b))) =
  seval_operand_ok asg c e t a;
  seval_operand_ok asg c e t b;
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

let sexec_cast_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (n:nat) (c:circuit) (e:senv) (k:nat)
                  (dst:nat) (op:castop) (fl:flags) (from:ty) (a:operand) (into:ty)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k (ICast dst op fl from a into)
                             (sexec_instr n c e k (ICast dst op fl from a into))) =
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

let sexec_cttz_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (n:nat) (c:circuit) (e:senv) (k:nat)
                  (dst:nat) (t:ty) (a:operand) (zip:bool) (ar rr:range)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k (ICttz dst t a zip ar rr)
                             (sexec_instr n c e k (ICttz dst t a zip ar rr))) =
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

let sexec_select_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (n:nat) (c:circuit) (e:senv) (k:nat)
                    (dst:nat) (ct:ty) (cnd:operand) (t:ty) (a b:operand)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k (ISelect dst ct cnd t a b)
                             (sexec_instr n c e k (ISelect dst ct cnd t a b))) =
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

let sexec_gep_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (n:nat) (c:circuit) (e:senv) (k:nat)
                 (dst:nat) (inbounds:bool) (p:operand) (off:nat)
  : Lemma (requires senv_ok c e /\ length m == n)
          (ensures sres_spec asg m orc c e k (IGep dst inbounds p off)
                             (sexec_instr n c e k (IGep dst inbounds p off))) =
  seval_operand_ok asg c e TPtr p
#pop-options

let sexec_instr_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (n:nat) (c:circuit) (e:senv) (k:nat) (i:instr)
  : Lemma (requires senv_ok c e /\ length m == n)
          (ensures sres_spec asg m orc c e k i (sexec_instr n c e k i)) =
  match i with
  | IBin dst op fl t a b -> sexec_bin_ok asg m orc n c e k dst op fl t a b
  | ICmp dst p fl t a b -> sexec_cmp_ok asg m orc n c e k dst p fl t a b
  | ICast dst op fl from a into -> sexec_cast_ok asg m orc n c e k dst op fl from a into
  | ISelect dst ct cnd t a b -> sexec_select_ok asg m orc n c e k dst ct cnd t a b
  | IGep dst inbounds p off -> sexec_gep_ok asg m orc n c e k dst inbounds p off
  | ICttz dst t a zip ar rr -> sexec_cttz_ok asg m orc n c e k dst t a zip ar rr
  | _ -> ()
