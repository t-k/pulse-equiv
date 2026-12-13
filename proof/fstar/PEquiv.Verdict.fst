(* The checker and what its answer means. *)
module PEquiv.Verdict

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Cnf
open PEquiv.Lrat
open PEquiv.Miter
module E = PEquiv.Equiv

(* The clauses whose unsatisfiability is to be shown. `fuel` bounds the number of blocks executed per function, after merging. *)
let cnf_of (n:nat) (fa fb:func) (fuel:nat) : option cnf =
  match miter n fa fb fuel with
  | None -> None
  | Some (c, bad) -> to_cnf c bad

(* (clause variable, input variable) for every input gate. Only used to read
   a witness out of the solver's assignment; nothing is proved about it. *)
let rec in_gates_n (gs:list gate) (n:nat{n == length gs}) : list (nat & nat) =
  match gs with
  | [] -> []
  | g :: tl ->
    (match g with
     | GIn v -> (n, v) :: in_gates_n tl (n - 1)
     | _ -> in_gates_n tl (n - 1))

(* n counts down from the number of gates: the clause variable of a gate is
   its id plus one. *)
let in_gates (c:circuit) : list (nat & nat) = in_gates_n c.gates c.size

type problem_result =
  | ProbOk : cnf -> list (nat & nat) -> problem_result
  | ProbFuelExhausted : problem_result
  | ProbUnsupported : problem_result

(* What the driver needs: the clauses and the input gates, or why problem construction refused. *)
let problem (n:nat) (fa fb:func) (fuel:nat) : problem_result =
  match miter_r n fa fb fuel with
  | MOutOfFuel -> ProbFuelExhausted
  | MUnsupported -> ProbUnsupported
  | MOk c bad ->
    (match to_cnf c bad with
     | None -> ProbUnsupported
     | Some f -> ProbOk f (in_gates c))

let check (n:nat) (fa fb:func) (fuel:nat) (proof:list step) : bool =
  match cnf_of n fa fb fuel with
  | None -> false
  | Some f -> lrat_check f proof

(* If the checker accepts, the two functions are equivalent on buffers of n
   bytes: for every buffer, every argument list and every resolution of
   freeze, both return the same fully defined value. *)
let check_sound (n:nat) (fa fb:func) (fuel:nat) (proof:list step)
  : Lemma (requires check n fa fb fuel proof) (ensures E.equivalent fa fb n) =
  match miter n fa fb fuel with
  | Some (c, bad) ->
    (match to_cnf c bad with
     | Some f ->
       lrat_sound f proof;
       to_cnf_sound c bad;
       miter_sound n fa fb fuel)
