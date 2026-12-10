(* Registers that are live at a cut point: their values in a concrete state,
   fresh input variables that stand for them in a symbolic state, and the
   lookup of the same registers in a symbolic state reached by a run.

   A live register is an integer of 1 to 64 bits or a pointer. Its value takes
   one slot of 65 input variables: 64 for the bits, one for poison. *)
module PEquiv.Span.Live

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Sym.Scalar
open PEquiv.Sym.Value
open PEquiv.Sym.Mem
open PEquiv.Inputs
module S = PEquiv.Sem
module L = PEquiv.Sem.Lemmas
module M = FStar.Math.Lemmas

(* A live register is an integer of at most 64 bits or a pointer: a slot has 64 value
   bits and one poison bit. TInt widths are positive by type. *)
let ty_ok (t:ty) : bool =
  match t with
  | TInt w -> w <= 64
  | TPtr -> true
  | _ -> false

let fits_ty (t:ty) (v:S.value) : bool =
  match t, v with
  | TInt w, S.VInt None -> w <= 64
  | TInt w, S.VInt (Some x) -> w <= 64 && x < pow2 w
  | TPtr, S.VPtr None -> true
  | TPtr, S.VPtr (Some x) -> x < pow2 64
  | _ -> false

let rec lookup_live (e:S.env) (ls:list (nat & ty)) : option (list S.value) =
  match ls with
  | [] -> Some []
  | (r, t) :: tl ->
    match assoc r e, lookup_live e tl with
    | Some v, Some vs -> if fits_ty t v then Some (v :: vs) else None
    | _ -> None

(* ---- slots ---- *)

let slot_var (s j:nat) : nat = 64 + 65 * s + j

let val_bit (v:S.value) (j:nat) : bool =
  match v with
  | S.VInt (Some x) -> bit_of x j
  | S.VPtr (Some x) -> bit_of x j
  | _ -> false

let val_poison (v:S.value) : bool =
  match v with
  | S.VInt None -> true
  | S.VPtr None -> true
  | _ -> false

let rec slots_ok (asg:assignment) (s:nat) (vals:list S.value) : Tot prop (decreases vals) =
  match vals with
  | [] -> True
  | v :: tl ->
    (forall (j:nat). j < 64 ==> asg (slot_var s j) == val_bit v j) /\
    asg (slot_var s 64) == val_poison v /\
    slots_ok asg (s + 1) tl

let rec slots_split (asg:assignment) (s:nat) (va vb:list S.value)
  : Lemma (requires slots_ok asg s (va @ vb))
          (ensures slots_ok asg s va /\ slots_ok asg (s + length va) vb)
          (decreases va) =
  match va with
  | [] -> ()
  | _ :: tl -> slots_split asg (s + 1) tl vb

(* One slot as a scalar of w bits: w fresh bit variables and a poison one. *)
let fresh_sc (c:circuit) (s w:nat) : circuit & sscalar =
  let (c1, bits) = fresh_bits (slot_var s) c w 0 in
  let (c2, p) = mk_in c1 (slot_var s 64) in
  (c2, { bits = bits; poison = p })

(* w variables that hold the bits of x read back as x. *)
let word_of_bits (asg:assignment) (fv:nat -> nat) (w x:nat)
  : Lemma (requires x < pow2 w /\ (forall (j:nat). j < w ==> asg (fv j) == bit_of x j))
          (ensures asg_word asg fv w 0 == x) =
  asg_word_bits asg fv x w 0;
  assert_norm (pow2 0 == 1);
  M.small_mod x (pow2 w)

let slot_word (asg:assignment) (s w x:nat)
  : Lemma (requires x < pow2 w /\ (forall (j:nat). j < w ==> asg (slot_var s j) == bit_of x j))
          (ensures asg_word asg (slot_var s) w 0 == x) =
  word_of_bits asg (slot_var s) w x

let fresh_sc_ok (asg:assignment) (c:circuit) (s w:nat) (xo:option nat)
  : Lemma (requires asg (slot_var s 64) == None? xo /\
                    (match xo with
                     | Some x -> x < pow2 w /\ (forall (j:nat). j < w ==> asg (slot_var s j) == bit_of x j)
                     | None -> True))
          (ensures (let (c', x) = fresh_sc c s w in ext c c' /\ sc_wf c' w x /\ sc_val asg c' x == xo)) =
  let (c1, bits) = fresh_bits (slot_var s) c w 0 in
  fresh_bits_ok asg (slot_var s) c w 0;
  (match xo with Some x -> slot_word asg s w x | None -> ());
  mk_in_ok asg c1 (slot_var s 64);
  let (c2, _) = mk_in c1 (slot_var s 64) in
  ext_trans c c1 c2;
  ext_wfs c1 c2 bits; ext_bval asg c1 c2 bits

let fresh_live (c:circuit) (s:nat) (t:ty) : option (circuit & svalue) =
  match t with
  | TInt w ->
    (* Wider values would overlap the next slot's variables. No state with such a value
       meets the invariant (fits_ty), so the check is defensive. *)
    if w > 64 then None
    else let (c', x) = fresh_sc c s w in Some (c', SInt x)
  | TPtr -> let (c', x) = fresh_sc c s 64 in Some (c', SPtr x)
  | _ -> None

let val_opt (v:S.value) : option nat =
  match v with
  | S.VInt xo -> xo
  | S.VPtr xo -> xo
  | _ -> None

let fresh_live_ok (asg:assignment) (c:circuit) (s:nat) (t:ty) (v:S.value)
  : Lemma (requires fits_ty t v /\
                    (forall (j:nat). j < 64 ==> asg (slot_var s j) == val_bit v j) /\
                    asg (slot_var s 64) == val_poison v)
          (ensures (match fresh_live c s t with
                    | None -> False
                    | Some (c', sv) -> ext c c' /\ sv_ok c' sv /\ sv_typed t sv /\ sv_val asg c' sv == v)) =
  let w = (match t with | TInt w -> w | _ -> 64) in
  assert (w <= 64);
  fresh_sc_ok asg c s w (val_opt v)

let rec svals (asg:assignment) (c:circuit) (vs:list svalue) : list S.value =
  match vs with
  | [] -> []
  | v :: tl -> sv_val asg c v :: svals asg c tl

let rec svals_ok (c:circuit) (vs:list svalue) : bool =
  match vs with
  | [] -> true
  | v :: tl -> sv_ok c v && svals_ok c tl

let rec fresh_lives (c:circuit) (s:nat) (ls:list (nat & ty)) : Tot (option (circuit & senv)) (decreases ls) =
  match ls with
  | [] -> Some (c, [])
  | (r, t) :: tl ->
    match fresh_live c s t with
    | None -> None
    | Some (c1, v) ->
      match fresh_lives c1 (s + 1) tl with
      | None -> None
      | Some (c2, e) -> Some (c2, (r, v) :: e)

(* The symbolic start: one binding per live register, with its value. *)
let rec zip_env (ls:list (nat & ty)) (vals:list S.value) : S.env =
  match ls, vals with
  | (r, _) :: tl, v :: vt -> (r, v) :: zip_env tl vt
  | _ -> []

let rec fresh_lives_ok (asg:assignment) (c:circuit) (s:nat) (ls:list (nat & ty)) (vals:list S.value) (e:S.env)
  : Lemma (requires lookup_live e ls == Some vals /\ slots_ok asg s vals)
          (ensures (match fresh_lives c s ls with
                    | None -> False
                    | Some (c', se) ->
                      ext c c' /\ senv_ok c' se /\ senv_val asg c' se == zip_env ls vals /\
                      svals_ok c' (map snd se) /\ svals asg c' (map snd se) == vals))
          (decreases ls) =
  match ls, vals with
  | [], _ -> ()
  | (r, t) :: tl, v :: vt ->
    fresh_live_ok asg c s t v;
    let Some (c1, sv) = fresh_live c s t in
    fresh_lives_ok asg c1 (s + 1) tl vt e;
    let Some (c2, se) = fresh_lives c1 (s + 1) tl in
    ext_trans c c1 c2;
    ext_sv asg c1 c2 sv

let rec zip_sub (ls:list (nat & ty)) (vals:list S.value) (e:S.env)
  : Lemma (requires lookup_live e ls == Some vals)
          (ensures L.sub (zip_env ls vals) e)
          (decreases ls) =
  match ls, vals with
  | [], _ -> ()
  | (r, _) :: tl, _ :: vt -> zip_sub tl vt e

(* ---- the same registers in a state a symbolic run reached ---- *)

let rec slive (e:senv) (ls:list (nat & ty)) : option (list svalue) =
  match ls with
  | [] -> Some []
  | (r, t) :: tl ->
    match assoc r e, slive e tl with
    | Some v, Some vs -> if ty_ok t && sv_typed t v then Some (v :: vs) else None
    | _ -> None

let sv_fits (asg:assignment) (c:circuit) (t:ty) (v:svalue)
  : Lemma (requires ty_ok t /\ sv_typed t v /\ sv_ok c v) (ensures fits_ty t (sv_val asg c v)) =
  match v with
  | SInt x -> bval_bound asg c x.bits
  | SPtr x -> bval_bound asg c x.bits
  | _ -> ()

let rec slive_ok (asg:assignment) (c:circuit) (e:senv) (ls:list (nat & ty))
  : Lemma (requires senv_ok c e)
          (ensures (match slive e ls with
                    | None -> True
                    | Some vs -> svals_ok c vs /\ lookup_live (senv_val asg c e) ls == Some (svals asg c vs)))
          (decreases ls) =
  match ls with
  | [] -> ()
  | (r, t) :: tl ->
    slive_ok asg c e tl;
    senv_assoc asg c e r;
    match assoc r e with
    | Some v -> if ty_ok t && sv_typed t v then sv_fits asg c t v
    | None -> ()

let rec lookup_live_len (e:S.env) (ls:list (nat & ty))
  : Lemma (ensures (match lookup_live e ls with
                    | Some vs -> length vs == length ls
                    | None -> True))
          (decreases ls) =
  match ls with
  | [] -> ()
  | _ :: tl -> lookup_live_len e tl

let rec svals_ext (asg:assignment) (c c':circuit) (vs:list svalue)
  : Lemma (requires ext c c' /\ svals_ok c vs)
          (ensures svals_ok c' vs /\ svals asg c' vs == svals asg c vs)
          (decreases vs) =
  match vs with
  | [] -> ()
  | v :: tl -> ext_sv asg c c' v; svals_ext asg c c' tl

let rec senv_append (asg:assignment) (c:circuit) (a b:senv)
  : Lemma (ensures senv_ok c (a @ b) == (senv_ok c a && senv_ok c b) /\
                   senv_val asg c (a @ b) == senv_val asg c a @ senv_val asg c b)
          (decreases a) =
  match a with
  | [] -> ()
  | _ :: tl -> senv_append asg c tl b

let rec assoc_append (r:nat) (a b:S.env)
  : Lemma (ensures assoc r (a @ b) == (match assoc r a with Some v -> Some v | None -> assoc r b))
          (decreases a) =
  match a with
  | [] -> ()
  | _ :: tl -> assoc_append r tl b

let sub_append (a b e:S.env)
  : Lemma (requires L.sub a e /\ L.sub b e) (ensures L.sub (a @ b) e) =
  Classical.forall_intro (fun (r:nat) -> assoc_append r a b)
