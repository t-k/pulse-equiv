(* Setting up a symbolic run: input variables for the buffer and the integer
   arguments, and the numbering of freeze variables for each side.

   Variable numbering: bit j of byte i is variable 8*i + j. Integer argument i
   starts at 8*n + 64*i. Freeze choice k of side s (0 or 1) uses
   8*n + 64*nargs + 2*(64*k + j) + s. *)
module PEquiv.Check

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Sym.Scalar
open PEquiv.Sym.Value
open PEquiv.Sym.Mem
open PEquiv.Sym.Run

let byte_var (i j:nat) : nat = 8 * i + j
let arg_var (base i j:nat) : nat = base + 64 * i + j

let rec init_mem (n:nat) (c:circuit) (i:nat) : Tot (circuit & smem) (decreases n) =
  if n = 0 then (c, [])
  else
    let (c1, b) = fresh_bits (byte_var i) c 8 0 in
    let (c2, rest) = init_mem (n - 1) c1 (i + 1) in
    (c2, b :: rest)

let rec init_args (base:nat) (c:circuit) (ps:list ty) (i:nat) : Tot (option (circuit & senv)) (decreases ps) =
  match ps with
  | [] -> Some (c, [])
  | TPtr :: tl ->
    (match init_args base c tl (i + 1) with
     | None -> None
     | Some (c', e) -> Some (c', (i, SPtr (Some 0)) :: e))
  | TInt w :: tl ->
    if w > 64 then None
    else
      let (c1, bits) = fresh_bits (arg_var base i) c w 0 in
      (match init_args base c1 tl (i + 1) with
       | None -> None
       | Some (c', e) -> Some (c', (i, SInt ({ bits = bits; poison = LConst false })) :: e))
  | _ -> None

let freeze_var (base:nat) (side:nat) (k j:nat) : nat = base + 2 * (64 * k + j) + side

(* One side's run, continuing the circuit `c` that already holds the inputs. *)
let sym_side (side:nat) (n:nat) (sm:smem) (e:senv) (f:func) (fuel:nat) (c:circuit)
  : option (circuit & stree) =
  let base = 8 * n + 64 * length f.params in
  srun (freeze_var base side) n sm f fuel None 0 c e 0

let rec tree_size (t:stree) : nat =
  match t with
  | TIte _ a b -> 1 + tree_size a + tree_size b
  | _ -> 1

(* Gate count and tree size of one function's run; for measurement. *)
let summary (n:nat) (f:func) (fuel:nat) : option (nat & nat) =
  let (c0, sm) = init_mem n [] 0 in
  match init_args (8 * n) c0 f.params 0 with
  | None -> None
  | Some (c1, e) ->
    match sym_side 0 n sm e f fuel c1 with
    | None -> None
    | Some (c2, t) -> Some (length c2, tree_size t)
