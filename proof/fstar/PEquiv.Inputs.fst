(* The inputs of a symbolic run and the assignment that stands for a concrete
   world: input variables for the buffer and the integer arguments, the
   numbering of freeze variables for each side, and the lemmas that relate an
   assignment built from (memory, arguments, oracles) to the symbolic inputs.

   Variable numbering: bit j of byte i is variable 8*i + j. Integer argument i
   starts at 8*n + 64*i. Freeze choice k of side s (0 or 1) uses
   8*n + 64*nargs + 2*(64*k + j) + s. *)
module PEquiv.Inputs

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Circuit.Word
open PEquiv.Sym.Scalar
open PEquiv.Sym.Value
open PEquiv.Sym.Mem
module S = PEquiv.Sem
module E = PEquiv.Equiv
module M = FStar.Math.Lemmas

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
     | Some (c', e) -> Some (c', (i, SPtr ({ bits = zeros 64; poison = LConst false })) :: e))
  | TInt w :: tl ->
    if w > 64 then None
    else
      let (c1, bits) = fresh_bits (arg_var base i) c w 0 in
      (match init_args base c1 tl (i + 1) with
       | None -> None
       | Some (c', e) -> Some (c', (i, SInt ({ bits = bits; poison = LConst false })) :: e))
  | _ -> None

let freeze_var (base:nat) (side:nat) (k j:nat) : nat = base + 2 * (64 * k + j) + side

(* ---- the assignment that stands for a concrete world ---- *)

let bit_of (x:nat) (j:nat) : bool = (x / pow2 j) % 2 = 1

let rec asg_word_bits (asg:assignment) (fv:nat -> nat) (x:nat) (w:nat) (j:nat)
  : Lemma (requires forall (i:nat). j <= i /\ i < j + w ==> asg (fv i) == bit_of x i)
          (ensures asg_word asg fv w j == (x / pow2 j) % pow2 w)
          (decreases w) =
  if w = 0 then ()
  else begin
    asg_word_bits asg fv x (w - 1) (j + 1);
    let y = x / pow2 j in
    M.pow2_double_mult j;
    M.pow2_double_mult (w - 1);
    M.division_multiplication_lemma x (pow2 j) 2;
    assert (x / pow2 (j + 1) == y / 2);
    mod_double (pow2 (w - 1)) y;
    assert (y % pow2 w == y % 2 + 2 * ((y / 2) % pow2 (w - 1)));
    assert (asg (fv j) == bit_of x j);
    assert (b2n (asg (fv j)) == y % 2);
    assert (asg_word asg fv w j == b2n (asg (fv j)) + 2 * asg_word asg fv (w - 1) (j + 1))
  end

let nth0 (m:list nat) (i:nat) : nat =
  match nth m i with
  | Some x -> x
  | None -> 0

let arg_num (args:list S.value) (i:nat) : nat =
  match nth args i with
  | Some (S.VInt (Some x)) -> x
  | _ -> 0

let input_asg (n nargs:nat) (m:S.memory) (args:list S.value) (oa ob:S.oracle) : assignment =
  fun v ->
    if v < 8 * n then bit_of (nth0 m (v / 8)) (v % 8)
    else if v < 8 * n + 64 * nargs then bit_of (arg_num args ((v - 8 * n) / 64)) ((v - 8 * n) % 64)
    else
      let t = v - 8 * n - 64 * nargs in
      bit_of ((if t % 2 = 0 then oa else ob) ((t / 2) / 64)) ((t / 2) % 64)

let rec mem_of (f:nat -> nat) (i n:nat) : Tot (list nat) (decreases n) =
  if n = 0 then [] else f i :: mem_of f (i + 1) (n - 1)

let rec mem_of_nth (m:list nat) (f:nat -> nat) (i:nat)
  : Lemma (requires forall (k:nat). k < length m ==> f (i + k) == nth0 m k)
          (ensures mem_of f i (length m) == m)
          (decreases m) =
  match m with
  | [] -> ()
  | _ :: tl ->
    assert (f (i + 0) == nth0 m 0);
    let aux (k:nat) : Lemma (k < length tl ==> f (i + 1 + k) == nth0 tl k) =
      if k < length tl then begin
        assert (nth0 m (k + 1) == nth0 tl k);
        assert (f (i + (k + 1)) == nth0 m (k + 1))
      end in
    Classical.forall_intro aux;
    mem_of_nth tl f (i + 1)

let rec nth0_byte (m:list nat) (k:nat)
  : Lemma (requires E.bytes_ok m) (ensures nth0 m k < 256) (decreases m) =
  match m with
  | [] -> ()
  | _ :: tl -> if k = 0 then () else nth0_byte tl (k - 1)

let rec init_mem_ok (asg:assignment) (f:nat -> nat) (c:circuit) (n i:nat)
  : Lemma (requires (forall (k j:nat). i <= k /\ k < i + n /\ j < 8 ==> asg (byte_var k j) == bit_of (f k) j) /\
                    (forall (k:nat). f k < 256))
          (ensures (let (c', sm) = init_mem n c i in
                    ext c c' /\ smem_ok c' sm /\ length sm == n /\
                    smem_val asg c' sm == mem_of f i n))
          (decreases n) =
  if n = 0 then ()
  else begin
    let (c1, b) = fresh_bits (byte_var i) c 8 0 in
    fresh_bits_ok asg (byte_var i) c 8 0;
    asg_word_bits asg (byte_var i) (f i) 8 0;
    assert_norm (pow2 8 == 256);
    assert_norm (pow2 0 == 1);
    M.small_mod (f i) 256;
    init_mem_ok asg f c1 (n - 1) (i + 1);
    let (c2, _) = init_mem (n - 1) c1 (i + 1) in
    ext_trans c c1 c2;
    ext_wfs c1 c2 b; ext_bval asg c1 c2 b
  end

#push-options "--z3rlimit 80"
let rec init_args_ok (asg:assignment) (base nargs:nat) (num:nat -> nat) (c:circuit)
                     (ps:list ty) (i:nat) (args:list S.value)
  : Lemma (requires E.args_ok ps args /\ i + length ps <= nargs /\
                    (forall (k j:nat). k < nargs /\ j < 64 ==> asg (arg_var base k j) == bit_of (num k) j) /\
                    (forall (k:nat). k < length args ==>
                       (match nth args k with
                        | Some (S.VInt (Some x)) -> num (i + k) == x
                        | _ -> True)))
          (ensures (match init_args base c ps i with
                    | None -> True
                    | Some (c', e) ->
                      ext c c' /\ senv_ok c' e /\ senv_val asg c' e == S.bind_args i args))
          (decreases ps) =
  match ps, args with
  | [], [] -> ()
  | p :: tl, a :: atl ->
    let shift (k:nat)
      : Lemma (k < length atl ==>
                 (match nth atl k with
                  | Some (S.VInt (Some x)) -> num (i + 1 + k) == x
                  | _ -> True)) =
      if k < length atl then begin
        assert (nth args (k + 1) == nth atl k);
        assert (i + (k + 1) == i + 1 + k)
      end in
    Classical.forall_intro shift;
    (match p with
     | TPtr ->
       init_args_ok asg base nargs num c tl (i + 1) atl;
       (match init_args base c tl (i + 1) with
        | Some (c', _) -> zeros_ok asg c' 64
        | None -> ())
     | TInt w ->
       if w > 64 then ()
       else begin
         let (c1, bits) = fresh_bits (arg_var base i) c w 0 in
         fresh_bits_ok asg (arg_var base i) c w 0;
         asg_word_bits asg (arg_var base i) (num i) w 0;
         assert_norm (pow2 0 == 1);
         assert (nth args 0 == Some a);
         assert (i + 0 == i);
         M.small_mod (num i) (pow2 w);
         init_args_ok asg base nargs num c1 tl (i + 1) atl;
         match init_args base c1 tl (i + 1) with
         | None -> ()
         | Some (c', _) ->
           ext_trans c c1 c';
           ext_wfs c1 c' bits; ext_bval asg c1 c' bits
       end
     | _ -> ())
  | _ -> ()
#pop-options

let side_orc (side:nat) (oa ob:S.oracle) : S.oracle = if side = 0 then oa else ob

#push-options "--z3rlimit 20"
let orc_word (n nargs:nat) (m:S.memory) (args:list S.value) (oa ob:S.oracle) (side:nat{side < 2}) (k w:nat)
  : Lemma (requires w <= max_freeze_width)
          (ensures asg_word (input_asg n nargs m args oa ob) (freeze_var (8 * n + 64 * nargs) side k) w 0 ==
                   S.wrap w (side_orc side oa ob k)) =
  let asg = input_asg n nargs m args oa ob in
  let base = 8 * n + 64 * nargs in
  let fv = freeze_var base side k in
  let x = side_orc side oa ob k in
  let aux (j:nat) : Lemma (j < w ==> asg (fv j) == bit_of x j) =
    if j < w then begin
      let t = 2 * (64 * k + j) + side in
      assert (fv j == base + t);
      assert (t % 2 == side);
      assert (t / 2 == 64 * k + j);
      assert ((64 * k + j) / 64 == k);
      assert ((64 * k + j) % 64 == j)
    end in
  Classical.forall_intro aux;
  asg_word_bits asg fv x w 0;
  assert_norm (pow2 0 == 1);
  assert (x / 1 == x)
#pop-options

let orc_agrees_input (n nargs:nat) (m:S.memory) (args:list S.value) (oa ob:S.oracle) (side:nat{side < 2})
  : Lemma (orc_agrees (input_asg n nargs m args oa ob) (freeze_var (8 * n + 64 * nargs) side) (side_orc side oa ob)) =
  Classical.forall_intro_2 (Classical.move_requires_2 (orc_word n nargs m args oa ob side))

(* ---- the theorem ---- *)

let rec args_len (ps:list ty) (args:list S.value)
  : Lemma (requires E.args_ok ps args) (ensures length ps == length args) =
  match ps, args with
  | _ :: pt, _ :: at -> args_len pt at
  | _ -> ()
