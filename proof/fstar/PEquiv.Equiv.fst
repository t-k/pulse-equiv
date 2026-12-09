(* What a positive verdict means. *)
module PEquiv.Equiv

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Sem

let rec bytes_ok (m:memory) : bool =
  match m with
  | [] -> true
  | b :: tl -> b < 256 && bytes_ok tl

(* The contract on inputs: every pointer argument is the start of the buffer,
   every integer argument is an arbitrary non-poison value of its width. *)
let arg_ok (t:ty) (v:value) : bool =
  match t, v with
  | TPtr, VPtr (Some off) -> off = 0
  | TInt w, VInt (Some x) -> x < pow2 w
  | _ -> false

let rec args_ok (ts:list ty) (vs:list value) : bool =
  match ts, vs with
  | [], [] -> true
  | t :: tt, v :: vt -> arg_ok t v && args_ok tt vt
  | _ -> false

let rec no_poison (xs:list sval) : bool =
  match xs with
  | [] -> true
  | x :: tl -> Some? x && no_poison tl

let defined (o:outcome) : bool =
  match o with
  | Ret (VInt (Some _)) -> true
  | Ret (VVec xs) -> no_poison xs
  | _ -> false

(* Two functions are equivalent on buffers of n readable, initialised bytes
   when, for every such buffer, every argument list and every way of resolving
   freeze, both terminate, both return a fully defined value, and the values
   are equal. A function with undefined behaviour or a poison result on some
   input is equivalent to nothing, itself included. *)
let equivalent (fa fb:func) (n:nat) : prop =
  fa.params == fb.params /\
  (forall (m:memory) (args:list value) (oa ob:oracle).
     (length m = n /\ bytes_ok m /\ args_ok fa.params args) ==>
     (exists (fuel:nat).
        defined (run fa m oa fuel args) /\
        run fa m oa fuel args == run fb m ob fuel args))
