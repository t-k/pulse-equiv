(* Symbolic values and environments, their meaning under an assignment, and
   symbolic operand evaluation proved against PEquiv.Sem.eval_operand.

   A pointer is a 64-bit offset into the one buffer, with a poison bit, like
   an i64 scalar. Types are checked here, widths included; where
   PEquiv.Sem would compute with an ill-typed value, this returns None and the
   checker refuses the function. *)
module PEquiv.Sym.Value

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Sym.Scalar
module S = PEquiv.Sem

type svalue =
  | SInt : sscalar -> svalue
  | SVec : list sscalar -> svalue
  | SPtr : sscalar -> svalue

let sc_ok (c:circuit) (x:sscalar) : bool = wfs c x.bits && wf c x.poison

let rec scs_ok (c:circuit) (xs:list sscalar) : bool =
  match xs with
  | [] -> true
  | x :: tl -> sc_ok c x && scs_ok c tl

let rec scs_val (asg:assignment) (c:circuit) (xs:list sscalar) : list S.sval =
  match xs with
  | [] -> []
  | x :: tl -> sc_val asg c x :: scs_val asg c tl

let rec widths_ok (w:nat) (xs:list sscalar) : bool =
  match xs with
  | [] -> true
  | x :: tl -> length x.bits = w && widths_ok w tl

let sv_ok (c:circuit) (v:svalue) : bool =
  match v with
  | SInt x -> sc_ok c x
  | SVec xs -> scs_ok c xs
  | SPtr x -> sc_ok c x

let sv_val (asg:assignment) (c:circuit) (v:svalue) : S.value =
  match v with
  | SInt x -> S.VInt (sc_val asg c x)
  | SVec xs -> S.VVec (scs_val asg c xs)
  | SPtr x -> S.VPtr (sc_val asg c x)

let sv_typed (t:ty) (v:svalue) : bool =
  match t, v with
  | TInt w, SInt x -> length x.bits = w
  | TVec l w, SVec xs -> length xs = l && widths_ok w xs
  | TPtr, SPtr x -> length x.bits = 64
  | _ -> false

let rec scs_val_length (asg:assignment) (c:circuit) (xs:list sscalar)
  : Lemma (length (scs_val asg c xs) == length xs) [SMTPat (scs_val asg c xs)] =
  match xs with
  | [] -> ()
  | _ :: tl -> scs_val_length asg c tl

let ext_sc_ok (asg:assignment) (c c':circuit) (x:sscalar)
  : Lemma (requires ext c c' /\ sc_ok c x)
          (ensures sc_ok c' x /\ sc_val asg c' x == sc_val asg c x) =
  ext_sc asg c c' (length x.bits) x

let rec ext_scs (asg:assignment) (c c':circuit) (xs:list sscalar)
  : Lemma (requires ext c c' /\ scs_ok c xs)
          (ensures scs_ok c' xs /\ scs_val asg c' xs == scs_val asg c xs) =
  match xs with
  | [] -> ()
  | x :: tl -> ext_sc_ok asg c c' x; ext_scs asg c c' tl

let ext_sv (asg:assignment) (c c':circuit) (v:svalue)
  : Lemma (requires ext c c' /\ sv_ok c v)
          (ensures sv_ok c' v /\ sv_val asg c' v == sv_val asg c v) =
  match v with
  | SInt x -> ext_sc_ok asg c c' x
  | SVec xs -> ext_scs asg c c' xs
  | SPtr x -> ext_sc_ok asg c c' x

(* ---- environments ---- *)

type senv = list (nat & svalue)

let rec senv_ok (c:circuit) (e:senv) : bool =
  match e with
  | [] -> true
  | (_, v) :: tl -> sv_ok c v && senv_ok c tl

let rec senv_val (asg:assignment) (c:circuit) (e:senv) : S.env =
  match e with
  | [] -> []
  | (r, v) :: tl -> (r, sv_val asg c v) :: senv_val asg c tl

let rec ext_senv (asg:assignment) (c c':circuit) (e:senv)
  : Lemma (requires ext c c' /\ senv_ok c e)
          (ensures senv_ok c' e /\ senv_val asg c' e == senv_val asg c e) =
  match e with
  | [] -> ()
  | (_, v) :: tl -> ext_sv asg c c' v; ext_senv asg c c' tl

let rec senv_assoc (asg:assignment) (c:circuit) (e:senv) (r:nat)
  : Lemma (requires senv_ok c e)
          (ensures (match assoc r e with
                    | None -> assoc r (senv_val asg c e) == None
                    | Some v -> sv_ok c v /\ assoc r (senv_val asg c e) == Some (sv_val asg c v))) =
  match e with
  | [] -> ()
  | (r', _) :: tl -> if r = r' then () else senv_assoc asg c tl r

(* ---- constants and operands ---- *)

let sconst (w:nat) (n:nat) : sscalar = { bits = const_bits w n; poison = LConst false }

let sconst_ok (asg:assignment) (c:circuit) (w:nat) (n:nat)
  : Lemma (sc_ok c (sconst w n) /\ length (sconst w n).bits == w /\
           sc_val asg c (sconst w n) == Some (S.wrap w n)) =
  const_bits_ok asg c w n

let rec sconsts (w:nat) (ns:list nat) : list sscalar =
  match ns with
  | [] -> []
  | n :: tl -> sconst w n :: sconsts w tl

let rec sconsts_ok (asg:assignment) (c:circuit) (w:nat) (ns:list nat)
  : Lemma (scs_ok c (sconsts w ns) /\ widths_ok w (sconsts w ns) /\
           length (sconsts w ns) == length ns /\
           scs_val asg c (sconsts w ns) == map (S.const_lane w) ns) =
  match ns with
  | [] -> ()
  | n :: tl -> sconst_ok asg c w n; sconsts_ok asg c w tl

let rec splat_ok (asg:assignment) (c:circuit) (l:nat) (w:nat) (n:nat)
  : Lemma (let xs = S.replicate l (sconst w n) in
           scs_ok c xs /\ widths_ok w xs /\ length xs == l /\
           scs_val asg c xs == S.replicate l (Some (S.wrap w n))) =
  sconst_ok asg c w n;
  if l = 0 then () else splat_ok asg c (l - 1) w n

let seval_operand (e:senv) (t:ty) (o:operand) : option svalue =
  match o with
  | OReg r ->
    (match assoc r e with
     | Some v -> if sv_typed t v then Some v else None
     | None -> None)
  | OInt n ->
    (match t with
     | TInt w -> Some (SInt (sconst w n))
     | TVec l w -> Some (SVec (S.replicate l (sconst w n)))
     | TPtr -> None)
  | OVec ns ->
    (match t with
     | TVec l w -> if length ns = l then Some (SVec (sconsts w ns)) else None
     | _ -> None)
  | OPoison -> None

let seval_operand_ok (asg:assignment) (c:circuit) (e:senv) (t:ty) (o:operand)
  : Lemma (requires senv_ok c e)
          (ensures (match seval_operand e t o with
                    | None -> True
                    | Some v ->
                      sv_ok c v /\ sv_typed t v /\
                      S.eval_operand (senv_val asg c e) t o == S.Ok (sv_val asg c v))) =
  match o with
  | OReg r -> senv_assoc asg c e r
  | OInt n ->
    (match t with
     | TInt w -> sconst_ok asg c w n
     | TVec l w -> splat_ok asg c l w n
     | TPtr -> ())
  | OVec ns ->
    (match t with
     | TVec l w -> sconsts_ok asg c w ns
     | _ -> ())
  | OPoison -> ()
