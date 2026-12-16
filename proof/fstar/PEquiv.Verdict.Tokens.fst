(* The entry points of the compiled checker (tools/check-pair.sh): PEquiv.Verdict and
   PEquiv.Refute on the two functions that PEquiv.Decode reads from the translator's number
   lists. The checker is extracted and compiled once, and every pair is data at run time. *)
module PEquiv.Verdict.Tokens

open PEquiv.IR
module D = PEquiv.Decode
module V = PEquiv.Verdict
module R = PEquiv.Refute
module E = PEquiv.Equiv
module S = PEquiv.Sem
module Fp = PEquiv.Footprint

let pair (ta tb:list nat) : option (func & func) =
  match D.func_of_tokens ta, D.func_of_tokens tb with
  | Some fa, Some fb -> Some (fa, fb)
  | _ -> None

let decodes (ta tb:list nat) : bool = Some? (pair ta tb)

let problem (n:nat) (ta tb:list nat) (fuel:nat) : V.problem_result =
  match pair ta tb with
  | Some (fa, fb) -> V.problem n fa fb fuel
  | None -> V.ProbUnsupported

let check (n:nat) (ta tb:list nat) (fuel:nat) (proof:list PEquiv.Lrat.step) : bool =
  match pair ta tb with
  | Some (fa, fb) -> V.check n fa fb fuel proof
  | None -> false

let refute (n:nat) (ta tb:list nat) (fuel:nat) (m:S.memory) (args:list S.value) (oa ob:list nat) : bool =
  match pair ta tb with
  | Some (fa, fb) -> R.refutes n fa fb fuel m args oa ob
  | None -> false

let stuck (n:nat) (ta tb:list nat) (fuel:nat) (m:S.memory) (args:list S.value) (oa ob:list nat) : bool =
  match pair ta tb with
  | Some (fa, fb) -> R.stuck_on n fa fb fuel m args oa ob
  | None -> false

let params (ta:list nat) : list ty =
  match D.func_of_tokens ta with
  | Some f -> f.params
  | None -> []

let footprint_ok (lhs_implied:bool) (win:nat) (ta tb:list nat) : bool =
  match pair ta tb with
  | Some (fa, fb) -> Fp.footprint_ok lhs_implied win fa fb
  | None -> false

(* An accepted proof means the decoded functions are equivalent on buffers of n bytes. *)
let check_sound (n:nat) (ta tb:list nat) (fuel:nat) (proof:list PEquiv.Lrat.step)
  : Lemma (requires check n ta tb fuel proof)
          (ensures (match pair ta tb with
                    | Some (fa, fb) -> E.equivalent fa fb n
                    | None -> False)) =
  match pair ta tb with
  | Some (fa, fb) -> V.check_sound n fa fb fuel proof

(* A replayed witness means the decoded functions are not equivalent. *)
let refute_sound (n:nat) (ta tb:list nat) (fuel:nat) (m:S.memory) (args:list S.value) (oa ob:list nat)
  : Lemma (requires refute n ta tb fuel m args oa ob)
          (ensures (match pair ta tb with
                    | Some (fa, fb) -> ~ (E.equivalent fa fb n)
                    | None -> False)) =
  match pair ta tb with
  | Some (fa, fb) -> R.refutes_sound n fa fb fuel m args oa ob
