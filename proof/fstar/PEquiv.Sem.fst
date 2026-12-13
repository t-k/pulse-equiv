(* Executable semantics of the IR subset, with poison, undefined behaviour and
   loops (bounded by fuel). Memory is one read-only byte buffer; a pointer is a
   byte offset into it, and the buffer starts at an address aligned to 16. Local
   objects (alloca) keep their state in the environment, under a register of
   their own, and are addressed by slot pointers (see PEquiv.IR.IAlloca). *)
module PEquiv.Sem

open FStar.List.Tot
open PEquiv.IR

(* A scalar: None is poison. Values of width w are kept below pow2 w. *)
type sval = option nat

type value =
  | VInt : sval -> value
  | VVec : list sval -> value
  | VPtr : sval -> value

type outcome =
  | Ret : value -> outcome
  | UB : outcome          (* the program has undefined behaviour on this input *)
  | Stuck : outcome       (* the program is ill-typed or outside the subset *)
  | Timeout : outcome     (* fuel ran out *)

type err = | EUB | EStuck
type res (a:Type) = | Ok : a -> res a | Bad : err -> res a

let (let?) (#a #b:Type) (x:res a) (f:a -> res b) : res b =
  match x with
  | Ok v -> f v
  | Bad e -> Bad e

let of_err (e:err) : outcome = match e with | EUB -> UB | EStuck -> Stuck

(* ---- scalar arithmetic ---- *)

let wrap (w:nat) (x:int) : nat = x % pow2 w

let to_signed (w:pos) (x:nat) : int =
  let x = x % pow2 w in
  if x >= pow2 (w - 1) then x - pow2 w else x

let in_srange (w:pos) (v:int) : bool = - (pow2 (w - 1)) <= v && v < pow2 (w - 1)

(* A signed result clamped to the range of width w, as a value of width w. *)
let sat (w:pos) (v:int) : nat =
  if v >= pow2 (w - 1) then pow2 (w - 1) - 1
  else if v < - (pow2 (w - 1)) then pow2 (w - 1)
  else wrap w v

let rec bitwise (f:bool -> bool -> bool) (w:nat) (a b:nat) : Tot nat (decreases w) =
  if w = 0 then 0
  else (if f (a % 2 = 1) (b % 2 = 1) then 1 else 0) + 2 * bitwise f (w - 1) (a / 2) (b / 2)

let band (w:nat) (a b:nat) : nat = bitwise (fun x y -> x && y) w a b
let bor (w:nat) (a b:nat) : nat = bitwise (fun x y -> x || y) w a b
let bxor (w:nat) (a b:nat) : nat = bitwise (fun x y -> x <> y) w a b

let bin_scalar (op:binop) (fl:flags) (w:pos) (a b:nat) : sval =
  let sa = to_signed w a in
  let sb = to_signed w b in
  match op with
  | Add ->
    if (fl.nuw && a + b >= pow2 w) || (fl.nsw && not (in_srange w (sa + sb))) then None
    else Some (wrap w (a + b))
  | Sub ->
    if (fl.nuw && a < b) || (fl.nsw && not (in_srange w (sa - sb))) then None
    else Some (wrap w (a - b))
  | Mul ->
    if (fl.nuw && a * b >= pow2 w) || (fl.nsw && not (in_srange w (sa * sb))) then None
    else Some (wrap w (a * b))
  | And -> Some (band w a b)
  | Or -> if fl.disjoint && band w a b <> 0 then None else Some (bor w a b)
  | Xor -> Some (bxor w a b)
  | Shl ->
    if b >= w then None
    else if (fl.nuw && a * pow2 b >= pow2 w) || (fl.nsw && not (in_srange w (sa * pow2 b))) then None
    else Some (wrap w (a * pow2 b))
  | LShr ->
    if b >= w then None
    else if fl.exact && a % pow2 b <> 0 then None
    else Some ((a % pow2 w) / pow2 b)
  | AShr ->
    if b >= w then None
    else if fl.exact && a % pow2 b <> 0 then None
    else Some (wrap w (sa / pow2 b))
  | UMax -> Some (if wrap w a >= wrap w b then wrap w a else wrap w b)
  | UMin -> Some (if wrap w a <= wrap w b then wrap w a else wrap w b)
  | SMax -> Some (if sa >= sb then wrap w a else wrap w b)
  | SMin -> Some (if sa <= sb then wrap w a else wrap w b)
  | UAddSat -> Some (if wrap w a + wrap w b >= pow2 w then pow2 w - 1 else wrap w a + wrap w b)
  | USubSat -> Some (if wrap w a < wrap w b then 0 else wrap w a - wrap w b)
  | SAddSat -> Some (sat w (sa + sb))
  | SSubSat -> Some (sat w (sa - sb))

let cmp_scalar (p:pred) (fl:flags) (w:pos) (a b:nat) : sval =
  let sa = to_signed w a in
  let sb = to_signed w b in
  if fl.samesign && (sa < 0) <> (sb < 0) then None
  else
    let r =
      match p with
      | Eq -> a = b | Ne -> a <> b
      | Ugt -> a > b | Uge -> a >= b | Ult -> a < b | Ule -> a <= b
      | Sgt -> sa > sb | Sge -> sa >= sb | Slt -> sa < sb | Sle -> sa <= sb
    in
    Some (if r then 1 else 0)

let cast_scalar (op:castop) (fl:flags) (wf wt:pos) (a:nat) : sval =
  match op with
  | ZExt -> if fl.nneg && to_signed wf a < 0 then None else Some (a % pow2 wf)
  | SExt -> Some (wrap wt (to_signed wf a))
  | Trunc ->
    let r = wrap wt a in
    if (fl.nuw && a >= pow2 wt) || (fl.nsw && to_signed wf a <> to_signed wt r) then None
    else Some r

let rec cttz_count (w:nat) (a:nat) : Tot nat (decreases w) =
  if w = 0 then 0 else if a % 2 = 1 then 0 else 1 + cttz_count (w - 1) (a / 2)

(* ---- llvm.bswap, llvm.ctpop, llvm.abs, llvm.fshl/fshr, llvm.ucmp/scmp (LangRef) ---- *)

(* The nb bytes of x in reverse order. *)
let rec bswap_nat (nb:nat) (x:nat) : Tot nat (decreases nb) =
  if nb = 0 then 0 else (x % 256) * pow2 (8 * (nb - 1)) + bswap_nat (nb - 1) (x / 256)

let rec popcount (w:nat) (x:nat) : Tot nat (decreases w) =
  if w = 0 then 0 else x % 2 + popcount (w - 1) (x / 2)

(* bswap needs a whole, even number of bytes; LLVM rejects other widths. *)
(* CRC with a reflected polynomial, as ARMv8 CRC32{B,H,W,X} and CRC32C{B,H,W,X} and x86 SSE4.2
   CRC32 compute it: the low n bits of the data enter least significant first; each is xored into
   the lowest bit of the 32-bit state, which shifts right and takes the polynomial when that bit
   was set. There is no inversion before or after, and only the low 32 bits of the accumulator
   count (x86's 64-bit form returns the 32-bit state zero-extended). PEquiv.Sem.TestCrc checks
   this against the instructions run natively on arm64 and x86_64. *)
let rec crc_feed (poly:nat) (c:nat) (d:nat) (n:nat) : Tot nat (decreases n) =
  if n = 0 then c
  else
    let c1 = c / 2 in
    crc_feed poly (if (c % 2 = 1) <> (d % 2 = 1) then bxor 32 c1 poly else c1) (d / 2) (n - 1)

let crc_scalar (poly:nat) (n:nat) (a b:nat) : nat = crc_feed poly (a % pow2 32) (b % pow2 n) n

(* Division truncating toward zero: the magnitude of the quotient is the quotient of the
   magnitudes. On nonnegative operands it is the usual quotient. *)
let tdiv (x:int) (y:int{y <> 0}) : int =
  let q = abs x / abs y in
  if (x < 0) = (y < 0) then q else - q (* tmt:ignore[infix-cmp-boundary] equivalent: q is 0 when x is 0, and y is never 0 *)

(* udiv/sdiv/urem/srem on one lane (LangRef). A poison or zero divisor is immediate UB, and so is
   a signed division or remainder by -1 of a dividend that is poison or the smallest value (the
   quotient would not fit). Otherwise a poison dividend gives poison, exact makes a quotient with
   a nonzero remainder poison, and the remainder has the sign of the dividend. *)
let div_scalar (signed rem exact:bool) (w:pos) (a b:sval) : res sval =
  match b with
  | None -> Bad EUB
  | Some bv ->
    let y = if signed then to_signed w bv else wrap w bv in
    if y = 0 then Bad EUB
    else if signed && y = -1 && (match a with | None -> true | Some av -> to_signed w av = - pow2 (w - 1))
    then Bad EUB
    else
      (match a with
       | None -> Ok None
       | Some av ->
         let x = if signed then to_signed w av else wrap w av in
         let q = tdiv x y in
         let r = x - y * q in
         if rem then Ok (Some (wrap w r))
         else if exact && r <> 0 then Ok None
         else Ok (Some (wrap w q)))

let un_width_ok (op:unop) (w:pos) : bool =
  match op with
  | Bswap -> w % 16 = 0
  | _ -> true

(* abs of the most negative value is that value, or poison with is_int_min_poison. *)
let un_scalar (op:unop) (w:pos) (a:nat) : sval =
  match op with
  | Bswap -> Some (bswap_nat (w / 8) a)
  | Ctpop -> Some (popcount w a)
  | Abs p ->
    let sa = to_signed w a in
    if sa = - (pow2 (w - 1)) then (if p then None else Some (wrap w a))
    else Some (if sa < 0 then - sa else sa)

(* The funnel a:b (a in the high half) shifted left by c mod w, high half kept
   (fshl), or right by c mod w, low half kept (fshr). *)
let fsh_scalar (left:bool) (w:pos) (a b c:nat) : nat =
  let s = c % w in
  let x = wrap w a * pow2 w + wrap w b in
  if left then (x * pow2 s / pow2 w) % pow2 w else (x / pow2 s) % pow2 w

(* -1 (all ones at width wt), 0 or 1. *)
let cmp3_scalar (signed:bool) (wf wt:pos) (a b:nat) : nat =
  let x = if signed then to_signed wf a else wrap wf a in
  let y = if signed then to_signed wf b else wrap wf b in
  if x < y then pow2 wt - 1 else if x = y then 0 else 1

let lift3 (f:nat -> nat -> nat -> nat) (a b c:sval) : sval =
  match a, b, c with
  | Some x, Some y, Some z -> Some (f x y z)
  | _ -> None

let in_range (w:pos) (r:range) (x:nat) : bool =
  match r with
  | None -> true
  | Some (lo, hi) -> wrap w (x - lo) < wrap w (hi - lo)

let range_scalar (w:pos) (r:range) (a:nat) : sval =
  if in_range w r a then Some a else None

let cttz_scalar (w:pos) (zero_is_poison:bool) (arg_range res_range:range) (a:nat) : sval =
  if (a % pow2 w = 0 && zero_is_poison) || not (in_range w arg_range a) then None
  else
    let r = cttz_count w a in
    if in_range w res_range r then Some r else None

(* ---- bit-level layout (little-endian, lane 0 in the low bits) ---- *)

type bit = option bool   (* None is a poison bit *)

let rec to_bits (w:nat) (v:sval) : Tot (list bit) (decreases w) =
  if w = 0 then []
  else
    match v with
    | None -> None :: to_bits (w - 1) None
    | Some x -> Some (x % 2 = 1) :: to_bits (w - 1) (Some (x / 2))

let rec of_bits (bs:list bit) : sval =
  match bs with
  | [] -> Some 0
  | b :: tl ->
    match b, of_bits tl with
    | Some b, Some r -> Some ((if b then 1 else 0) + 2 * r)
    | _ -> None

let rec take (#a:Type) (n:nat) (l:list a) : Tot (list a) (decreases n) =
  if n = 0 then [] else match l with | [] -> [] | h :: t -> h :: take (n - 1) t

let rec drop (#a:Type) (n:nat) (l:list a) : Tot (list a) (decreases n) =
  if n = 0 then l else match l with | [] -> [] | _ :: t -> drop (n - 1) t

let rec chunks (w:pos) (lanes:nat) (bs:list bit) : Tot (list sval) (decreases lanes) =
  if lanes = 0 then [] else of_bits (take w bs) :: chunks w (lanes - 1) (drop w bs)

let rec lanes_bits (w:pos) (xs:list sval) : list bit =
  match xs with
  | [] -> []
  | x :: tl -> to_bits w x @ lanes_bits w tl

let ptr_bits : pos = 64

let total_bits (t:ty) : pos =
  match t with
  | TInt w -> w
  | TVec l w -> l * w
  | TPtr -> ptr_bits

(* A value seen at a type, as lanes of one width. Pointers have no lanes. *)
let lanes_of (t:ty) (v:value) : option (pos & list sval) =
  match t, v with
  | TInt w, VInt x -> Some (w, [x])
  | TVec l w, VVec xs -> if length xs = l then Some (w, xs) else None
  | _ -> None

let rebuild (t:ty) (xs:list sval) : res value =
  match t, xs with
  | TInt _, [x] -> Ok (VInt x)
  | TVec l _, _ -> if length xs = l then Ok (VVec xs) else Bad EStuck
  | _ -> Bad EStuck

let lanes_res (t:ty) (v:value) : res (pos & list sval) =
  match lanes_of t v with
  | Some r -> Ok r
  | None -> Bad EStuck

let unflatten (t:ty) (bs:list bit) : res value =
  match t with
  | TInt w -> Ok (VInt (of_bits (take w bs)))
  | TVec l w -> Ok (VVec (chunks w l bs))
  | TPtr -> Bad EStuck

(* ---- environment and operands ---- *)

type env = list (nat & value)

let rec replicate (#a:Type) (n:nat) (x:a) : list a =
  if n = 0 then [] else x :: replicate (n - 1) x

let const_lane (w:nat) (n:nat) : sval = Some (wrap w n)

let eval_operand (e:env) (t:ty) (o:operand) : res value =
  match o with
  | OReg r ->
    (match assoc r e, t with
     | Some (VPtr p), TPtr -> Ok (VPtr p)
     | Some v, _ -> (match lanes_of t v with | Some _ -> Ok v | None -> Bad EStuck)
     | None, _ -> Bad EStuck)
  | OInt n ->
    (match t with
     | TInt w -> Ok (VInt (Some (wrap w n)))
     | TVec l w -> Ok (VVec (replicate l (Some (wrap w n))))
     | TPtr -> Bad EStuck)
  | OVec ns ->
    (match t with
     | TVec l w -> if length ns = l then Ok (VVec (map (const_lane w) ns)) else Bad EStuck
     | _ -> Bad EStuck)
  | OPoison ->
    (match t with
     | TInt _ -> Ok (VInt None)
     | TVec l _ -> Ok (VVec (replicate l None))
     | TPtr -> Ok (VPtr None))

let lift1 (f:nat -> sval) (a:sval) : sval =
  match a with | Some x -> f x | None -> None

let lift2 (f:nat -> nat -> sval) (a b:sval) : sval =
  match a, b with | Some x, Some y -> f x y | _ -> None

(* One step of a reduction. A poison lane poisons the result, as it would in
   the chain of scalar operations the reduction stands for. *)
let red_step (op:redop) (w:pos) (x y:sval) : sval =
  match op with
  | RAdd -> lift2 (bin_scalar Add no_flags w) x y
  | RAnd -> lift2 (bin_scalar And no_flags w) x y
  | ROr -> lift2 (bin_scalar Or no_flags w) x y
  | RXor -> lift2 (bin_scalar Xor no_flags w) x y
  | _ ->
    (match x, y with
     | Some a, Some b ->
       let take_b =
         match op with
         | RUMax -> a < b
         | RUMin -> b < a
         | RSMax -> to_signed w a < to_signed w b
         | _ -> to_signed w b < to_signed w a
       in
       Some (if take_b then b else a)
     | _ -> None)

let rec red_lanes (op:redop) (w:pos) (acc:sval) (xs:list sval) : Tot sval (decreases xs) =
  match xs with
  | [] -> acc
  | x :: tl -> red_lanes op w (red_step op w acc x) tl

let rec map2 (f:sval -> sval -> sval) (xs ys:list sval) : list sval =
  match xs, ys with
  | x :: xt, y :: yt -> f x y :: map2 f xt yt
  | _ -> []

let rec select_lanes (cs xs ys:list sval) : list sval =
  match cs, xs, ys with
  | c :: ct, x :: xt, y :: yt ->
    (match c with | None -> None | Some c -> if c % 2 = 1 then x else y) :: select_lanes ct xt yt
  | _ -> []

(* ---- memory ---- *)

type memory = list nat   (* bytes; every element is below 256 *)

let rec bytes_bits (bs:list nat) : list bit =
  match bs with
  | [] -> []
  | b :: tl -> to_bits 8 (Some b) @ bytes_bits tl

let load (m:memory) (t:ty) (lg:nat) (p:value) : res value =
  match p with
  | VPtr (Some off) ->
    let bits = total_bits t in
    if t = TPtr || bits % 8 <> 0 then Bad EStuck
    else if off % pow2 lg <> 0 then Bad EUB
    else if off + bits / 8 > length m then Bad EUB
    else unflatten t (bytes_bits (take (bits / 8) (drop off m)))
  | VPtr None -> Bad EUB
  | _ -> Bad EStuck

(* ---- NEON TBL ---- *)

(* The byte at position j of a table, or 0 past its end. *)
let tbl_byte (table:list nat) (j:nat) : nat = if j < length table then index table j else 0

let rec defined_lanes (xs:list sval) : option (list nat) =
  match xs with
  | [] -> Some []
  | Some x :: tl -> (match defined_lanes tl with | Some r -> Some (x :: r) | None -> None)
  | None :: _ -> None

let rec tbl_pick (table:list nat) (idx:list nat) : list sval =
  match idx with
  | [] -> []
  | j :: tl -> Some (tbl_byte table j) :: tbl_pick table tl

let rec all_poison (xs:list sval) : list sval =
  match xs with
  | [] -> []
  | _ :: tl -> None :: all_poison tl

(* A poison lane anywhere in the operands poisons every lane of the result: LLVM treats the
   call as opaque, and on defined operands this is what the instruction computes (the rows of
   PEquiv.Sem.TestTbl were printed by the instruction itself, test/gen-tbl-rows.c). *)
let tbl_lanes (table idx:list sval) : list sval =
  match defined_lanes table, defined_lanes idx with
  | Some tb, Some ix -> tbl_pick tb ix
  | _ -> all_poison idx

let tbl_ty : ty = TVec 16 8

let tbl_shape_ok (t:ty) (n:nat) : bool =
  (t = TVec 8 8 || t = TVec 16 8) && 1 <= n && n <= 4

let rec eval_tables (e:env) (ts:list operand) : res (list sval) =
  match ts with
  | [] -> Ok []
  | o :: tl ->
    let? v = eval_operand e tbl_ty o in
    let? (_, xs) = lanes_res tbl_ty v in
    let? rest = eval_tables e tl in
    Ok (xs @ rest)

(* ---- local objects (alloca) ---- *)

(* The state of a local object (PEquiv.IR.IAlloca): lane 0 is 1 while it is alive, 0 while it is
   dead; then its bytes, poison when uninitialized. Giving life (llvm.lifetime.start) or taking it
   (llvm.lifetime.end) leaves every byte poison: after the start the object holds an uninitialized
   value, and a load from a dead object gives poison (LangRef). A store to a dead object is
   undefined. *)
let fresh_cell (alive:bool) (size:nat) : value =
  VVec (Some (if alive then 1 else 0) :: replicate size None)

(* Whether the object of cell is alive, and its bytes. *)
let slot_state (e:env) (cell:nat) : res (bool & list sval) =
  match assoc cell e with
  | Some (VVec (fl :: bytes)) -> Ok (fl = Some 1, bytes)
  | _ -> Bad EStuck

(* A slot pointer: the offset into its object, an i64. *)
let slot_ptr (e:env) (p:operand) : res sval =
  match eval_operand e (TInt 64) p with
  | Ok (VInt x) -> Ok x
  | Ok _ -> Bad EStuck
  | Bad err -> Bad err

(* The bytes a store of v at type t writes, least significant first: a byte holding a poison bit
   is poison. *)
let slot_bytes (t:ty) (v:value) : res (list sval) =
  let? (w, xs) = lanes_res t v in
  let bits = total_bits t in
  if bits % 8 <> 0 then Bad EStuck else Ok (chunks 8 (bits / 8) (lanes_bits w xs))

(* bytes with ys written from offset o. *)
let store_at (bytes:list sval) (o:nat) (ys:list sval) : list sval =
  take o bytes @ ys @ drop (o + length ys) bytes

(* ---- instructions ---- *)

(* The result of moving a pointer from offset o to offset r, or poison. A
   pointer lives in [0, 2^64). With inbounds, the base and the result must lie
   within the buffer or one past its end. With nuw, the offset must not be
   negative (added as an unsigned number to an in-bounds address, a negative
   offset wraps). *)
let gep_off (n:nat) (inbounds nuw:bool) (o:nat) (r:int) : option nat =
  if r < 0 || r >= pow2 64 || (inbounds && (o > n || r > n)) || (nuw && r < o)
  then None
  else Some r

let gep_result (m:memory) (inbounds nuw:bool) (o:nat) (r:int) : value =
  VPtr (gep_off (length m) inbounds nuw o r)

(* The freeze oracle supplies the arbitrary value chosen for each poison lane. *)
type oracle = nat -> nat

let rec freeze_lanes (orc:oracle) (k:nat) (w:pos) (xs:list sval) : Tot (list sval & nat) (decreases xs) =
  match xs with
  | [] -> ([], k)
  | x :: tl ->
    let (r, k') = freeze_lanes orc (k + 1) w tl in
    ((match x with | Some v -> Some v | None -> Some (wrap w (orc k))) :: r, k')

(* Pointer comparisons. A pointer is an offset from the buffer's base address B, and
   the machine compares B + o1 with B + o2. For offsets in the buffer or one past its
   end the unsigned order and equality of the addresses are those of the offsets,
   because an allocated object does not wrap around the address space. Outside it
   they could differ, and so could signed predicates for a buffer that crosses 2^63:
   such comparisons are outside the subset. A poison operand gives poison. *)
let ptr_pred_ok (p:pred) (fl:flags) : bool =
  not fl.samesign && (match p with | Sgt | Sge | Slt | Sle -> false | _ -> true)

let cmp_ptr (m:memory) (p:pred) (fl:flags) (x y:sval) : res value =
  if not (ptr_pred_ok p fl) then Bad EStuck
  else
    match x, y with
    | Some ox, Some oy ->
      if ox <= length m && oy <= length m then Ok (VInt (cmp_scalar p fl ptr_bits ox oy))
      else Bad EStuck
    | _ -> Ok (VInt None)

let f64_is_nan (x:nat) : bool =
  let x64 = x % pow2 64 in
  let exp = (x64 / pow2 52) % pow2 11 in
  let frac = x64 % pow2 52 in
  exp = 2047 && frac <> 0

let f64_is_zero (x:nat) : bool =
  (x % pow2 63) = 0

(* Order-preserving 64-bit unsigned key for non-NaN IEEE 754 binary64 values:
   -0.0 and +0.0 map to 2^63; negatives map to bitwise NOT (~x); positives map to x + 2^63. *)
let f64_key (x:nat) : nat =
  let x64 = x % pow2 64 in
  if x64 % pow2 63 = 0 then pow2 63
  else if x64 >= pow2 63 then (pow2 64 - 1) - x64
  else x64 + pow2 63

let fcmp_scalar (p:fpred) (a b:nat) : nat =
  let nan = f64_is_nan a || f64_is_nan b in
  let ka = f64_key a in
  let kb = f64_key b in
  let ord_eq = not nan && ka = kb in
  let ord_lt = not nan && ka < kb in
  let ord_gt = not nan && ka > kb in
  let r =
    match p with
    | FFalse -> false
    | FOeq -> ord_eq
    | FOgt -> ord_gt
    | FOge -> ord_gt || ord_eq
    | FOlt -> ord_lt
    | FOle -> ord_lt || ord_eq
    | FOne -> not nan && not ord_eq
    | FOrd -> not nan
    | FUeq -> nan || ord_eq
    | FUgt -> nan || ord_gt
    | FUge -> nan || ord_gt || ord_eq
    | FUlt -> nan || ord_lt
    | FUle -> nan || ord_lt || ord_eq
    | FUne -> nan || not ord_eq
    | FUno -> nan
    | FTrue -> true
  in
  if r then 1 else 0

let exec_instr (m:memory) (orc:oracle) (e:env) (k:nat) (i:instr) : res (env & nat) =
  match i with
  | IBin dst op fl t a b ->
    let? va = eval_operand e t a in
    let? vb = eval_operand e t b in
    let? (w, xs) = lanes_res t va in
    let? (_, ys) = lanes_res t vb in
    let? r = rebuild t (map2 (lift2 (bin_scalar op fl w)) xs ys) in
    Ok ((dst, r) :: e, k)
  | ICmp dst p fl TPtr a b ->
    (match eval_operand e TPtr a, eval_operand e TPtr b with
     | Ok (VPtr x), Ok (VPtr y) -> let? r = cmp_ptr m p fl x y in Ok ((dst, r) :: e, k)
     | Bad err, _ -> Bad err
     | _, Bad err -> Bad err
     | _ -> Bad EStuck)
  | ICmp dst p fl t a b ->
    let? va = eval_operand e t a in
    let? vb = eval_operand e t b in
    let? (w, xs) = lanes_res t va in
    let? (_, ys) = lanes_res t vb in
    let rs = map2 (lift2 (cmp_scalar p fl w)) xs ys in
    let? r = (match t with | TInt _ -> rebuild (TInt 1) rs | TVec l _ -> rebuild (TVec l 1) rs | TPtr -> Bad EStuck) in
    Ok ((dst, r) :: e, k)
  | ICast dst op fl from a into ->
    let? va = eval_operand e from a in
    let? (wf, xs) = lanes_res from va in
    let wt : pos = (match into with | TInt w -> w | TVec _ w -> w | TPtr -> 1) in
    let shape_ok =
      (match from, into with
       | TInt _, TInt _ -> true
       | TVec l1 _, TVec l2 _ -> l1 = l2
       | _ -> false) in
    let width_ok = (match op with | Trunc -> wt < wf | _ -> wf < wt) in
    if not (shape_ok && width_ok) then Bad EStuck
    else
      let? r = rebuild into (map (lift1 (cast_scalar op fl wf wt)) xs) in
      Ok ((dst, r) :: e, k)
  (* Not LLVM IR: bitcast cannot take a pointer, and the translator refuses casts that
     involve pointers. Span certificates use it to read a pointer's offset in the buffer,
     which their invariants have no other way to see. *)
  | IBitcast dst TPtr a (TInt 64) ->
    (match eval_operand e TPtr a with
     | Ok (VPtr x) -> Ok ((dst, VInt x) :: e, k)
     | Ok _ -> Bad EStuck
     | Bad err -> Bad err)
  | IBitcast dst from a into ->
    let? va = eval_operand e from a in
    let? (wf, xs) = lanes_res from va in
    if total_bits from <> total_bits into then Bad EStuck
    else
      let? r = unflatten into (lanes_bits wf xs) in
      Ok ((dst, r) :: e, k)
  | ISelect dst ct c t a b ->
    let? vc = eval_operand e ct c in
    let? va = eval_operand e t a in
    let? vb = eval_operand e t b in
    (match ct, vc with
     | TInt 1, VInt None ->
       let? pv = eval_operand e t OPoison in
       Ok ((dst, pv) :: e, k)
     | TInt 1, VInt (Some cv) -> Ok ((dst, (if cv % 2 = 1 then va else vb)) :: e, k)
     | TVec l 1, VVec cs ->
       let? (_, xs) = lanes_res t va in
       let? (_, ys) = lanes_res t vb in
       (match t with
        | TVec l2 _ ->
          if l <> l2 then Bad EStuck
          else
            let? r = rebuild t (select_lanes cs xs ys) in
            Ok ((dst, r) :: e, k)
        | _ -> Bad EStuck)
     | _ -> Bad EStuck)
  | ILoad dst t p lg ->
    let? vp = eval_operand e TPtr p in
    let? r = load m t lg vp in
    Ok ((dst, r) :: e, k)
  | IGep dst inbounds p off ->
    let? vp = eval_operand e TPtr p in
    (match vp with
     | VPtr None -> Ok ((dst, VPtr None) :: e, k)
     | VPtr (Some o) -> Ok ((dst, gep_result m inbounds false o (o + off)) :: e, k)
     | _ -> Bad EStuck)
  | IGepV dst inbounds nuw p it idx ->
    let? vp = eval_operand e TPtr p in
    let? vi = eval_operand e it idx in
    (match vp, it, vi with
     | VPtr None, TInt _, VInt _ -> Ok ((dst, VPtr None) :: e, k)
     | VPtr (Some _), TInt _, VInt None -> Ok ((dst, VPtr None) :: e, k)
     | VPtr (Some o), TInt w, VInt (Some i) ->
       Ok ((dst, gep_result m inbounds nuw o (o + to_signed w i)) :: e, k)
     | _ -> Bad EStuck)
  | ICttz dst t a zero_is_poison arg_range res_range ->
    let? va = eval_operand e t a in
    let? (w, xs) = lanes_res t va in
    let? r = rebuild t (map (lift1 (cttz_scalar w zero_is_poison arg_range res_range)) xs) in
    Ok ((dst, r) :: e, k)
  | IRange dst t a r ->
    let? va = eval_operand e t a in
    let? (w, xs) = lanes_res t va in
    let? v = rebuild t (map (lift1 (range_scalar w r)) xs) in
    Ok ((dst, v) :: e, k)
  | INoundef t a ->
    let? va = eval_operand e t a in
    let? (_, xs) = lanes_res t va in
    if List.Tot.for_all Some? xs then Ok (e, k) else Bad EUB
  | IFCmp dst p a b ->
    let? va = eval_operand e (TInt 64) a in
    let? vb = eval_operand e (TInt 64) b in
    (match va, vb with
     | VInt sa, VInt sb ->
       let r = match sa, sb with
               | Some x, Some y -> Some (fcmp_scalar p x y)
               | _, _ -> None
       in
       Ok ((dst, VInt r) :: e, k)
     | _, _ -> Bad EStuck)
  | ITbl dst t ts idx ->
    if not (tbl_shape_ok t (length ts)) then Bad EStuck
    else
      let? table = eval_tables e ts in
      let? vi = eval_operand e t idx in
      let? (_, xs) = lanes_res t vi in
      Ok ((dst, VVec (tbl_lanes table xs)) :: e, k)
  | IFreeze dst t a ->
    let? va = eval_operand e t a in
    let? (w, xs) = lanes_res t va in
    let (ys, k') = freeze_lanes orc k w xs in
    let? r = rebuild t ys in
    Ok ((dst, r) :: e, k')
  | IReduce dst op t a ->
    (match t with
     | TVec _ _ ->
       let? va = eval_operand e t a in
       let? (w, xs) = lanes_res t va in
       (match xs with
        | x :: tl -> Ok ((dst, VInt (red_lanes op w x tl)) :: e, k)
        | [] -> Bad EStuck)
     | _ -> Bad EStuck)
  | IUn dst op t a ->
    let? va = eval_operand e t a in
    let? (w, xs) = lanes_res t va in
    if not (un_width_ok op w) then Bad EStuck
    else
      let? r = rebuild t (map (lift1 (un_scalar op w)) xs) in
      Ok ((dst, r) :: e, k)
  | IFsh dst left t a b c ->
    (match t with
     | TInt w ->
       (match eval_operand e t a, eval_operand e t b, eval_operand e t c with
        | Ok (VInt x), Ok (VInt y), Ok (VInt z) -> Ok ((dst, VInt (lift3 (fsh_scalar left w) x y z)) :: e, k)
        | Bad err, _, _ -> Bad err
        | _, Bad err, _ -> Bad err
        | _, _, Bad err -> Bad err
        | _ -> Bad EStuck)
     | _ -> Bad EStuck)
  | ICmp3 dst signed from a b into ->
    (match from, into with
     | TInt wf, TInt wt ->
       if wt < 2 then Bad EStuck
       else
         (match eval_operand e from a, eval_operand e from b with
          | Ok (VInt x), Ok (VInt y) ->
            Ok ((dst, VInt (lift2 (fun p q -> Some (cmp3_scalar signed wf wt p q)) x y)) :: e, k)
          | Bad err, _ -> Bad err
          | _, Bad err -> Bad err
          | _ -> Bad EStuck)
     | _ -> Bad EStuck)
  | ICrc dst poly rt a dt b n ->
    (match rt, dt with
     | TInt wr, TInt wd ->
       if wr < 32 || n > wd then Bad EStuck
       else
         (match eval_operand e rt a, eval_operand e dt b with
          | Ok (VInt x), Ok (VInt y) ->
            Ok ((dst, VInt (lift2 (fun p q -> Some (crc_scalar poly n p q)) x y)) :: e, k)
          | Bad err, _ -> Bad err
          | _, Bad err -> Bad err
          | _ -> Bad EStuck)
     | _ -> Bad EStuck)
  | IDiv dst signed rem exact t a b ->
    (match t with
     | TInt w ->
       (match eval_operand e t a, eval_operand e t b with
        | Ok (VInt x), Ok (VInt y) ->
          let? r = div_scalar signed rem exact w x y in
          Ok ((dst, VInt r) :: e, k)
        | Bad err, _ -> Bad err
        | _, Bad err -> Bad err
        | _ -> Bad EStuck)
     | _ -> Bad EStuck)
  | IAlloca dst cell size live ->
    Ok ((dst, VInt (Some 0)) :: (cell, fresh_cell live size) :: e, k)
  | ILife cell start ->
    let? (_, bytes) = slot_state e cell in
    Ok ((cell, fresh_cell start (length bytes)) :: e, k)
  (* The bounds of inbounds are those of the object, alive or dead. *)
  | ISlotGep dst cell inbounds nuw p it idx ->
    let? (_, bytes) = slot_state e cell in
    let? x = slot_ptr e p in
    let? vi = eval_operand e it idx in
    (match x, it, vi with
     | None, TInt _, VInt _ -> Ok ((dst, VInt None) :: e, k)
     | Some _, TInt _, VInt None -> Ok ((dst, VInt None) :: e, k)
     | Some o, TInt w, VInt (Some i) ->
       Ok ((dst, VInt (gep_off (length bytes) inbounds nuw o (o + to_signed w i))) :: e, k)
     | _ -> Bad EStuck)
  | ISlotLoad dst cell t p lg ->
    let? (_, bytes) = slot_state e cell in
    let? x = slot_ptr e p in
    let bits = total_bits t in
    if t = TPtr || bits % 8 <> 0 then Bad EStuck
    else
      (match x with
       | None -> Bad EUB
       | Some off ->
         if off % pow2 lg <> 0 || off + bits / 8 > length bytes then Bad EUB
         else
           let? r = unflatten t (lanes_bits 8 (take (bits / 8) (drop off bytes))) in
           Ok ((dst, r) :: e, k))
  | IStore cell t a p lg ->
    let? (alive, bytes) = slot_state e cell in
    let? x = slot_ptr e p in
    let? va = eval_operand e t a in
    let? ys = slot_bytes t va in
    (match x with
     | None -> Bad EUB
     | Some off ->
       if not alive || off % pow2 lg <> 0 || off + length ys > length bytes then Bad EUB
       else Ok ((cell, VVec (Some 1 :: store_at bytes off ys)) :: e, k))

let rec exec_body (m:memory) (orc:oracle) (e:env) (k:nat) (is:list instr) : Tot (res (env & nat)) (decreases is) =
  match is with
  | [] -> Ok (e, k)
  | i :: tl ->
    let? (e', k') = exec_instr m orc e k i in
    exec_body m orc e' k' tl

(* All phis of a block read the environment as it was on entry to the block. *)
let rec exec_phis (old:env) (pred:option nat) (ps:list phi) (acc:env) : Tot (res env) (decreases ps) =
  match ps with
  | [] -> Ok acc
  | p :: tl ->
    (match pred with
     | None -> Bad EStuck
     | Some from ->
       match assoc from p.phi_in with
       | None -> Bad EStuck
       | Some o ->
         let? v = eval_operand old p.phi_ty o in
         exec_phis old pred tl ((p.phi_dst, v) :: acc))

let rec run_from (f:func) (m:memory) (orc:oracle) (fuel:nat)
                 (pred:option nat) (cur:nat) (e:env) (k:nat)
  : Tot outcome (decreases fuel) =
  if fuel = 0 then Timeout
  else
    match nth f.blocks cur with
    | None -> Stuck
    | Some b ->
      match exec_phis e pred b.phis e with
      | Bad err -> of_err err
      | Ok e1 ->
        match exec_body m orc e1 k b.body with
        | Bad err -> of_err err
        | Ok (e2, k2) ->
          match b.term with
          | TRet t o ->
            (match eval_operand e2 t o with
             | Ok (VInt (Some x)) ->
               (match t with
                | TInt w -> if in_range w f.ret_range x then Ret (VInt (Some x)) else Ret (VInt None)
                | _ -> Stuck)
             | Ok v -> Ret v
             | Bad err -> of_err err)
          | TBr target -> run_from f m orc (fuel - 1) (Some cur) target e2 k2
          | TCondBr c l1 l2 ->
            (match eval_operand e2 (TInt 1) c with
             | Ok (VInt (Some x)) -> run_from f m orc (fuel - 1) (Some cur) (if x % 2 = 1 then l1 else l2) e2 k2
             | Ok (VInt None) -> UB      (* branching on poison *)
             | Ok _ -> Stuck
             | Bad err -> of_err err)
          | TSwitch w c default cases ->
            (match eval_operand e2 (TInt w) c with
             | Ok (VInt (Some x)) ->
               let target = (match assoc x cases with | Some l -> l | None -> default) in
               run_from f m orc (fuel - 1) (Some cur) target e2 k2
             | Ok (VInt None) -> UB
             | Ok _ -> Stuck
             | Bad err -> of_err err)

let rec bind_args (i:nat) (args:list value) : Tot env (decreases args) =
  match args with
  | [] -> []
  | v :: tl -> (i, v) :: bind_args (i + 1) tl

let run (f:func) (m:memory) (orc:oracle) (fuel:nat) (args:list value) : outcome =
  run_from f m orc fuel None 0 (bind_args 0 args) 0
