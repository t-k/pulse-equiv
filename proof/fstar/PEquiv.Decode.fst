(* The function a checked verdict is about, read from a list of natural numbers.

   The translator writes each function as such a list (`pequiv tokens`), and func_of_tokens gives
   the list its meaning: PEquiv.Verdict.Tokens checks the functions this total function returns,
   so the checker can be compiled once and read any pair at run time. A list that does not
   decode, or has numbers left over, gives None, which the checker reports as a refusal.

   The layout follows PEquiv.IR: a constructor is its index in the declaration (from 0) followed
   by its fields in order; a bool is 0 or 1; a list is its length followed by its elements; a
   record is its fields in order. test/diff-fstar.py checks on the whole corpus that the list of
   each function decodes to the term `pequiv fstar` prints. *)
module PEquiv.Decode

open FStar.List.Tot
open PEquiv.IR

let (let?) (#a #b:Type) (x:option a) (f:a -> option b) : option b =
  match x with
  | Some v -> f v
  | None -> None

let nat_ (ts:list nat) : option (nat & list nat) =
  match ts with
  | n :: r -> Some (n, r)
  | [] -> None

let pos_ (ts:list nat) : option (pos & list nat) =
  match ts with
  | n :: r -> if n > 0 then Some (n, r) else None
  | [] -> None

let bool_ (ts:list nat) : option (bool & list nat) =
  match ts with
  | n :: r -> if n = 0 then Some (false, r) else if n = 1 then Some (true, r) else None
  | [] -> None

(* n elements read by d. Each element takes at least one number, so fuel larger than the list
   never runs out on a list that decodes. *)
let rec list_ (#a:Type) (d:nat -> list nat -> option (a & list nat)) (fuel:nat) (n:nat) (ts:list nat)
  : Tot (option (list a & list nat)) (decreases fuel) =
  if n = 0 then Some ([], ts)
  else if fuel = 0 then None
  else
    let? p = d (fuel - 1) ts in
    let? q = list_ d (fuel - 1) (n - 1) (snd p) in
    Some (fst p :: fst q, snd q)

let counted (#a:Type) (d:nat -> list nat -> option (a & list nat)) (fuel:nat) (ts:list nat)
  : option (list a & list nat) =
  let? n = nat_ ts in
  list_ d fuel (fst n) (snd n)

let nat_el (_:nat) (ts:list nat) : option (nat & list nat) = nat_ ts

let ty_ (ts:list nat) : option (ty & list nat) =
  let? k = nat_ ts in
  match fst k with
  | 0 -> let? w = pos_ (snd k) in Some (TInt (fst w), snd w)
  | 1 -> let? l = pos_ (snd k) in let? w = pos_ (snd l) in Some (TVec (fst l) (fst w), snd w)
  | 2 -> Some (TPtr, snd k)
  | _ -> None

let binop_of (n:nat) : option binop =
  match n with
  | 0 -> Some Add | 1 -> Some Sub | 2 -> Some Mul | 3 -> Some And | 4 -> Some Or | 5 -> Some Xor
  | 6 -> Some Shl | 7 -> Some LShr | 8 -> Some AShr | 9 -> Some UMax | 10 -> Some UMin
  | 11 -> Some SMax | 12 -> Some SMin | 13 -> Some UAddSat | 14 -> Some USubSat
  | 15 -> Some SAddSat | 16 -> Some SSubSat
  | _ -> None

let pred_of (n:nat) : option pred =
  match n with
  | 0 -> Some Eq | 1 -> Some Ne | 2 -> Some Ugt | 3 -> Some Uge | 4 -> Some Ult | 5 -> Some Ule
  | 6 -> Some Sgt | 7 -> Some Sge | 8 -> Some Slt | 9 -> Some Sle
  | _ -> None

let redop_of (n:nat) : option redop =
  match n with
  | 0 -> Some RAdd | 1 -> Some RAnd | 2 -> Some ROr | 3 -> Some RXor | 4 -> Some RUMax
  | 5 -> Some RUMin | 6 -> Some RSMax | 7 -> Some RSMin
  | _ -> None

let castop_of (n:nat) : option castop =
  match n with
  | 0 -> Some ZExt | 1 -> Some SExt | 2 -> Some Trunc
  | _ -> None

let enum_ (#a:Type) (f:nat -> option a) (ts:list nat) : option (a & list nat) =
  let? k = nat_ ts in
  let? v = f (fst k) in
  Some (v, snd k)

let unop_ (ts:list nat) : option (unop & list nat) =
  let? k = nat_ ts in
  match fst k with
  | 0 -> Some (Bswap, snd k)
  | 1 -> Some (Ctpop, snd k)
  | 2 -> let? b = bool_ (snd k) in Some (Abs (fst b), snd b)
  | _ -> None

let flags_ (ts:list nat) : option (flags & list nat) =
  let? a = bool_ ts in
  let? b = bool_ (snd a) in
  let? c = bool_ (snd b) in
  let? d = bool_ (snd c) in
  let? e = bool_ (snd d) in
  let? f = bool_ (snd e) in
  Some ({ nuw = fst a; nsw = fst b; exact = fst c; disjoint = fst d; nneg = fst e; samesign = fst f }, snd f)

let operand_ (fuel:nat) (ts:list nat) : option (operand & list nat) =
  let? k = nat_ ts in
  match fst k with
  | 0 -> let? r = nat_ (snd k) in Some (OReg (fst r), snd r)
  | 1 -> let? v = nat_ (snd k) in Some (OInt (fst v), snd v)
  | 2 -> let? vs = counted nat_el fuel (snd k) in Some (OVec (fst vs), snd vs)
  | 3 -> Some (OPoison, snd k)
  | _ -> None

let range_ (ts:list nat) : option (range & list nat) =
  let? k = nat_ ts in
  match fst k with
  | 0 -> Some (None, snd k)
  | 1 -> let? lo = nat_ (snd k) in let? hi = nat_ (snd lo) in Some (Some (fst lo, fst hi), snd hi)
  | _ -> None

let fpred_of (n:nat) : option fpred =
  match n with
  | 0 -> Some FFalse | 1 -> Some FOeq | 2 -> Some FOgt | 3 -> Some FOge
  | 4 -> Some FOlt   | 5 -> Some FOle | 6 -> Some FOne | 7 -> Some FOrd
  | 8 -> Some FUeq   | 9 -> Some FUgt | 10 -> Some FUge | 11 -> Some FUlt
  | 12 -> Some FUle  | 13 -> Some FUne | 14 -> Some FUno | 15 -> Some FTrue
  | _ -> None

let instr_ (fuel:nat) (ts:list nat) : option (instr & list nat) =
  let? k = nat_ ts in
  let? d = nat_ (snd k) in
  let dst = fst d in
  let r = snd d in
  match fst k with
  | 0 ->
    let? op = enum_ binop_of r in let? fl = flags_ (snd op) in let? t = ty_ (snd fl) in
    let? a = operand_ fuel (snd t) in let? b = operand_ fuel (snd a) in
    Some (IBin dst (fst op) (fst fl) (fst t) (fst a) (fst b), snd b)
  | 1 ->
    let? p = enum_ pred_of r in let? fl = flags_ (snd p) in let? t = ty_ (snd fl) in
    let? a = operand_ fuel (snd t) in let? b = operand_ fuel (snd a) in
    Some (ICmp dst (fst p) (fst fl) (fst t) (fst a) (fst b), snd b)
  | 2 ->
    let? op = enum_ castop_of r in let? fl = flags_ (snd op) in let? from = ty_ (snd fl) in
    let? a = operand_ fuel (snd from) in let? into = ty_ (snd a) in
    Some (ICast dst (fst op) (fst fl) (fst from) (fst a) (fst into), snd into)
  | 3 ->
    let? from = ty_ r in let? a = operand_ fuel (snd from) in let? into = ty_ (snd a) in
    Some (IBitcast dst (fst from) (fst a) (fst into), snd into)
  | 4 ->
    let? ct = ty_ r in let? c = operand_ fuel (snd ct) in let? t = ty_ (snd c) in
    let? a = operand_ fuel (snd t) in let? b = operand_ fuel (snd a) in
    Some (ISelect dst (fst ct) (fst c) (fst t) (fst a) (fst b), snd b)
  | 5 ->
    let? t = ty_ r in let? p = operand_ fuel (snd t) in let? lg = nat_ (snd p) in
    Some (ILoad dst (fst t) (fst p) (fst lg), snd lg)
  | 6 ->
    let? ib = bool_ r in let? p = operand_ fuel (snd ib) in let? off = nat_ (snd p) in
    Some (IGep dst (fst ib) (fst p) (fst off), snd off)
  | 7 ->
    let? ib = bool_ r in let? nuw = bool_ (snd ib) in let? p = operand_ fuel (snd nuw) in
    let? it = ty_ (snd p) in let? idx = operand_ fuel (snd it) in
    Some (IGepV dst (fst ib) (fst nuw) (fst p) (fst it) (fst idx), snd idx)
  | 8 ->
    let? t = ty_ r in let? a = operand_ fuel (snd t) in let? zp = bool_ (snd a) in
    let? ar = range_ (snd zp) in let? rr = range_ (snd ar) in
    Some (ICttz dst (fst t) (fst a) (fst zp) (fst ar) (fst rr), snd rr)
  | 9 ->
    let? t = ty_ r in let? a = operand_ fuel (snd t) in
    Some (IFreeze dst (fst t) (fst a), snd a)
  | 10 ->
    let? op = enum_ redop_of r in let? t = ty_ (snd op) in let? a = operand_ fuel (snd t) in
    Some (IReduce dst (fst op) (fst t) (fst a), snd a)
  | 11 ->
    let? op = unop_ r in let? t = ty_ (snd op) in let? a = operand_ fuel (snd t) in
    Some (IUn dst (fst op) (fst t) (fst a), snd a)
  | 12 ->
    let? left = bool_ r in let? t = ty_ (snd left) in let? a = operand_ fuel (snd t) in
    let? b = operand_ fuel (snd a) in let? c = operand_ fuel (snd b) in
    Some (IFsh dst (fst left) (fst t) (fst a) (fst b) (fst c), snd c)
  | 13 ->
    let? sg = bool_ r in let? from = ty_ (snd sg) in let? a = operand_ fuel (snd from) in
    let? b = operand_ fuel (snd a) in let? into = ty_ (snd b) in
    Some (ICmp3 dst (fst sg) (fst from) (fst a) (fst b) (fst into), snd into)
  | 14 ->
    let? poly = nat_ r in let? rt = ty_ (snd poly) in let? a = operand_ fuel (snd rt) in
    let? dt = ty_ (snd a) in let? b = operand_ fuel (snd dt) in let? n = nat_ (snd b) in
    Some (ICrc dst (fst poly) (fst rt) (fst a) (fst dt) (fst b) (fst n), snd n)
  | 15 ->
    let? sg = bool_ r in let? rm = bool_ (snd sg) in let? ex = bool_ (snd rm) in
    let? t = ty_ (snd ex) in let? a = operand_ fuel (snd t) in let? b = operand_ fuel (snd a) in
    Some (IDiv dst (fst sg) (fst rm) (fst ex) (fst t) (fst a) (fst b), snd b)
  | 16 ->
    let? t = ty_ r in let? a = operand_ fuel (snd t) in let? rg = range_ (snd a) in
    Some (IRange dst (fst t) (fst a) (fst rg), snd rg)
  | 17 ->
    let? t = ty_ r in let? ts = counted operand_ fuel (snd t) in let? idx = operand_ fuel (snd ts) in
    Some (ITbl dst (fst t) (fst ts) (fst idx), snd idx)
  | 18 ->
    let? cell = nat_ r in let? size = nat_ (snd cell) in let? live = bool_ (snd size) in
    Some (IAlloca dst (fst cell) (fst size) (fst live), snd live)
  | 19 ->
    let? start = bool_ r in
    Some (ILife dst (fst start), snd start)
  | 20 ->
    let? cell = nat_ r in let? ib = bool_ (snd cell) in let? nuw = bool_ (snd ib) in
    let? p = operand_ fuel (snd nuw) in let? it = ty_ (snd p) in let? idx = operand_ fuel (snd it) in
    Some (ISlotGep dst (fst cell) (fst ib) (fst nuw) (fst p) (fst it) (fst idx), snd idx)
  | 21 ->
    let? cell = nat_ r in let? t = ty_ (snd cell) in let? p = operand_ fuel (snd t) in
    let? lg = nat_ (snd p) in
    Some (ISlotLoad dst (fst cell) (fst t) (fst p) (fst lg), snd lg)
  | 22 ->
    let? t = ty_ r in let? v = operand_ fuel (snd t) in let? p = operand_ fuel (snd v) in
    let? lg = nat_ (snd p) in
    Some (IStore dst (fst t) (fst v) (fst p) (fst lg), snd lg)
  | 23 ->
    let? t = ty_ r in let? a = operand_ fuel (snd t) in
    Some (INoundef (fst t) (fst a), snd a)
  | 24 ->
    let? p = enum_ fpred_of r in let? a = operand_ fuel (snd p) in let? b = operand_ fuel (snd a) in
    Some (IFCmp dst (fst p) (fst a) (fst b), snd b)
  | _ -> None

let incoming_ (fuel:nat) (ts:list nat) : option ((nat & operand) & list nat) =
  let? b = nat_ ts in
  let? v = operand_ fuel (snd b) in
  Some ((fst b, fst v), snd v)

let phi_ (fuel:nat) (ts:list nat) : option (phi & list nat) =
  let? d = nat_ ts in
  let? t = ty_ (snd d) in
  let? ins = counted incoming_ fuel (snd t) in
  Some ({ phi_dst = fst d; phi_ty = fst t; phi_in = fst ins }, snd ins)

let case_ (_:nat) (ts:list nat) : option ((nat & nat) & list nat) =
  let? v = nat_ ts in
  let? b = nat_ (snd v) in
  Some ((fst v, fst b), snd b)

let terminator_ (fuel:nat) (ts:list nat) : option (terminator & list nat) =
  let? k = nat_ ts in
  match fst k with
  | 0 -> let? t = ty_ (snd k) in let? v = operand_ fuel (snd t) in Some (TRet (fst t) (fst v), snd v)
  | 1 -> let? b = nat_ (snd k) in Some (TBr (fst b), snd b)
  | 2 ->
    let? c = operand_ fuel (snd k) in let? bt = nat_ (snd c) in let? bf = nat_ (snd bt) in
    Some (TCondBr (fst c) (fst bt) (fst bf), snd bf)
  | 3 ->
    let? w = pos_ (snd k) in let? c = operand_ fuel (snd w) in let? d = nat_ (snd c) in
    let? cs = counted case_ fuel (snd d) in
    Some (TSwitch (fst w) (fst c) (fst d) (fst cs), snd cs)
  | _ -> None

let block_ (fuel:nat) (ts:list nat) : option (block & list nat) =
  let? ps = counted phi_ fuel ts in
  let? body = counted instr_ fuel (snd ps) in
  let? t = terminator_ fuel (snd body) in
  Some ({ phis = fst ps; body = fst body; term = fst t }, snd t)

let ty_el (_:nat) (ts:list nat) : option (ty & list nat) = ty_ ts

let func_ (fuel:nat) (ts:list nat) : option (func & list nat) =
  let? ps = counted ty_el fuel ts in
  let? rr = range_ (snd ps) in
  let? bs = counted block_ fuel (snd rr) in
  Some ({ params = fst ps; ret_range = fst rr; blocks = fst bs }, snd bs)

(* The whole list must be one function. *)
let func_of_tokens (ts:list nat) : option func =
  let? f = func_ (length ts + 1) ts in
  match snd f with
  | [] -> Some (fst f)
  | _ -> None
