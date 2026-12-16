(* Static footprint and alignment soundness gate for PulseEquiv / pulse-opt.
   Ensures that:
   1. Both functions have at most one pointer parameter (avoiding multi-pointer conflation).
   2. Candidate RHS is straight-line pure code (single block, TRet, no IDiv/IGepV/IStore/slot ops,
      no pointer observation).
   3. Every RHS load `(off, sz, lg)` satisfies `lg <= max_lg(LHS entry loads)` AND `off % pow2 lg = 0`
      (so unaligned base+offset loads cannot smuggle higher alignment).
   4. Every RHS byte offset is covered by LHS entry loads (`lhs_implied = true`) or `[0, win)`
      (`lhs_implied = false`). *)
module PEquiv.Footprint

open PEquiv.IR

let ty_bytes (t:ty) : nat =
  match t with
  | TInt w -> (w + 7) / 8
  | TVec lanes w -> lanes * ((w + 7) / 8)
  | TPtr -> 0

let rec init_ptr_env (params:list ty) (idx:nat) : list (nat & nat) =
  match params with
  | [] -> []
  | TPtr :: rest -> (idx, 0) :: init_ptr_env rest (idx + 1)
  | _ :: rest -> init_ptr_env rest (idx + 1)

let rec lookup_off (env:list (nat & nat)) (r:nat) : option nat =
  match env with
  | [] -> None
  | (k, v) :: rest -> if k = r then Some v else lookup_off rest r

let ptr_observed_in_instr (ins:instr) : bool =
  match ins with
  | ICmp _ _ _ TPtr _ _ -> true
  | ICast _ _ _ TPtr _ _ -> true
  | ICast _ _ _ _ _ TPtr -> true
  | IBitcast _ TPtr _ _ -> true
  | IBitcast _ _ _ TPtr -> true
  | ISelect _ _ _ TPtr _ _ -> true
  | IBin _ _ _ TPtr _ _ -> true
  | _ -> false

let rec rhs_body_pure (body:list instr) : bool =
  match body with
  | [] -> true
  | ins :: rest ->
    if ptr_observed_in_instr ins then false
    else match ins with
    | IDiv _ _ _ _ _ _ _ -> false
    | IGepV _ _ _ _ _ _ -> false
    | IStore _ _ _ _ _ -> false
    | IAlloca _ _ _ _ -> false
    | ILife _ _ -> false
    | ISlotGep _ _ _ _ _ _ _ -> false
    | ISlotLoad _ _ _ _ _ -> false
    | _ -> rhs_body_pure rest

let rhs_straight_line_and_pure (f:func) : bool =
  match f.blocks with
  | [b] ->
    (match b.phis, b.term with
     | [], TRet _ _ -> rhs_body_pure b.body
     | _, _ -> false)
  | _ -> false

let rec scan_block_loads
  (body:list instr)
  (env:list (nat & nat))
  (acc:list (nat & nat & nat))
  : option (list (nat & nat & nat)) =
  match body with
  | [] -> Some acc
  | ins :: rest ->
    (match ins with
     | IGep dst _ (OReg p) off ->
       (match lookup_off env p with
        | Some base -> scan_block_loads rest ((dst, base + off) :: env) acc
        | None -> scan_block_loads rest env acc)
     | ILoad _ t (OReg p) lg ->
       (match lookup_off env p with
        | Some off ->
          let sz = ty_bytes t in
          if sz = 0 then None
          else scan_block_loads rest env ((off, sz, lg) :: acc)
        | None -> None)
     | ILoad _ _ _ _ -> None
     | _ -> scan_block_loads rest env acc)

let entry_loads (f:func) : option (list (nat & nat & nat)) =
  let penv = init_ptr_env f.params 0 in
  if FStar.List.Tot.length penv > 1 then None
  else match f.blocks with
  | b :: _ -> scan_block_loads b.body penv []
  | [] -> None

let rec max_lg (loads:list (nat & nat & nat)) : nat =
  match loads with
  | [] -> 0
  | (_, _, lg) :: rest ->
    let m = max_lg rest in
    if lg > m then lg else m

let rec pow2_nat (k:nat) : pos =
  if k = 0 then 1 else 2 * pow2_nat (k - 1)

let rec aligns_ok (rhs_loads:list (nat & nat & nat)) (base_lg:nat) : bool =
  match rhs_loads with
  | [] -> true
  | (off, _, lg) :: rest ->
    if lg > base_lg then false
    else if off % pow2_nat lg <> 0 then false
    else aligns_ok rest base_lg

let rec byte_in_loads (i:nat) (loads:list (nat & nat & nat)) : bool =
  match loads with
  | [] -> false
  | (off, sz, _) :: rest ->
    if i >= off && i < off + sz then true
    else byte_in_loads i rest

let rec range_in_loads (off:nat) (rem:nat) (lhs_loads:list (nat & nat & nat)) : Tot bool (decreases rem) =
  if rem = 0 then true
  else byte_in_loads off lhs_loads && range_in_loads (off + 1) (rem - 1) lhs_loads

let rec all_loads_in_lhs (rhs_loads lhs_loads:list (nat & nat & nat)) : bool =
  match rhs_loads with
  | [] -> true
  | (off, sz, _) :: rest ->
    range_in_loads off sz lhs_loads && all_loads_in_lhs rest lhs_loads

let rec all_loads_in_window (rhs_loads:list (nat & nat & nat)) (win:nat) : bool =
  match rhs_loads with
  | [] -> true
  | (off, sz, _) :: rest ->
    off + sz <= win && all_loads_in_window rest win

let footprint_ok (lhs_implied:bool) (win:nat) (fa fb:func) : bool =
  if not (rhs_straight_line_and_pure fb) then false
  else match entry_loads fa, entry_loads fb with
  | Some la, Some lb ->
    if not (aligns_ok lb (max_lg la)) then false
    else if lhs_implied then all_loads_in_lhs lb la
    else all_loads_in_window lb win
  | _, _ -> false
