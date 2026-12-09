(* Load, bitcast and freeze, and the complete symbolic instruction step.

   Memory is a list of symbolic bytes. Freeze draws fresh input variables; the
   assignment is tied to the freeze oracle of PEquiv.Sem by `orc_agrees`. *)
module PEquiv.Sym.Mem

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Circuit.Word
open PEquiv.Sym.Scalar
open PEquiv.Sym.Value
open PEquiv.Sym.Lanes
open PEquiv.Sym.Bits
open PEquiv.Sym.Instr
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

(* ---- load ---- *)

let sload (n:nat) (sm:smem) (c:circuit) (e:senv) (k:nat) (dst:nat) (t:ty) (p:operand) : option sres =
  match seval_operand e TPtr p with
  | Some (SPtr None) -> Some SUBad
  | Some (SPtr (Some off)) ->
    let bits = S.total_bits t in
    if t = TPtr || bits % 8 <> 0 then None
    else if off + bits / 8 > n then Some SUBad
    else (match sunflatten t c (byte_bits (S.take (bits / 8) (S.drop off sm))) with
          | None -> None
          | Some (c', v) -> Some (SOk c' ((dst, v) :: e) k))
  | _ -> None

#push-options "--z3rlimit 60"
let sload_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (n:nat) (sm:smem)
             (c:circuit) (e:senv) (k:nat) (dst:nat) (t:ty) (p:operand)
  : Lemma (requires senv_ok c e /\ smem_ok c sm /\ smem_val asg c sm == m /\ length sm == n)
          (ensures sres_spec asg m orc c e k (ILoad dst t p) (sload n sm c e k dst t p)) =
  seval_operand_ok asg c e TPtr p;
  smem_length asg c sm;
  match seval_operand e TPtr p with
  | Some (SPtr (Some off)) ->
    let bits = S.total_bits t in
    if t = TPtr || bits % 8 <> 0 then ()
    else if off + bits / 8 > n then ()
    else begin
      let nb = bits / 8 in
      let window = S.take nb (S.drop off sm) in
      smem_drop asg c off sm;
      smem_take asg c nb (S.drop off sm);
      take_drop off sm;
      take_drop nb (S.drop off sm);
      byte_bits_ok asg c window;
      sunflatten_ok asg t c (byte_bits window);
      match sunflatten t c (byte_bits window) with
      | Some (c', _) -> ext_senv asg c c' e
    end
  | _ -> ()
#pop-options

(* ---- bitcast ---- *)

let sbitcast (c:circuit) (e:senv) (k:nat) (dst:nat) (from:ty) (a:operand) (into:ty) : option sres =
  match seval_operand e from a with
  | Some va ->
    if from = TPtr || into = TPtr || S.total_bits from <> S.total_bits into then None
    else (match sunflatten into c (sflatten (slanes va)) with
          | None -> None
          | Some (c', v) -> Some (SOk c' ((dst, v) :: e) k))
  | None -> None

#push-options "--z3rlimit 60"
let sbitcast_ok (asg:assignment) (m:S.memory) (orc:S.oracle)
                (c:circuit) (e:senv) (k:nat) (dst:nat) (from:ty) (a:operand) (into:ty)
  : Lemma (requires senv_ok c e)
          (ensures sres_spec asg m orc c e k (IBitcast dst from a into) (sbitcast c e k dst from a into)) =
  seval_operand_ok asg c e from a;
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
       | Some v -> Some (SOk c' ((dst, v) :: e) k'))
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

let sstep (fvk:nat -> nat -> nat) (n:nat) (sm:smem) (c:circuit) (e:senv) (k:nat) (i:instr) : option sres =
  match i with
  | ILoad dst t p -> sload n sm c e k dst t p
  | IBitcast dst from a into -> sbitcast c e k dst from a into
  | IFreeze dst t a -> sfreeze fvk c e k dst t a
  | _ -> sexec_instr n c e k i

let sstep_ok (asg:assignment) (m:S.memory) (orc:S.oracle) (fvk:nat -> nat -> nat) (n:nat) (sm:smem)
             (c:circuit) (e:senv) (k:nat) (i:instr)
  : Lemma (requires senv_ok c e /\ smem_ok c sm /\ smem_val asg c sm == m /\ length sm == n /\
                    orc_agrees asg fvk orc)
          (ensures sres_spec asg m orc c e k i (sstep fvk n sm c e k i)) =
  smem_length asg c sm;
  match i with
  | ILoad dst t p -> sload_ok asg m orc n sm c e k dst t p
  | IBitcast dst from a into -> sbitcast_ok asg m orc c e k dst from a into
  | IFreeze dst t a -> sfreeze_ok asg m orc fvk c e k dst t a
  | _ -> sexec_instr_ok asg m orc n c e k i
