(* The checker and what its answer means. *)
module PEquiv.Verdict

open PEquiv.IR
open PEquiv.Cnf
open PEquiv.Lrat
open PEquiv.MiterM
module E = PEquiv.Equiv

(* The clauses whose unsatisfiability is to be shown. `fuel` bounds the number of blocks executed per function, after merging. *)
let problem (n:nat) (fa fb:func) (fuel:nat) : option cnf =
  match miterm n fa fb fuel with
  | None -> None
  | Some (c, bad) -> to_cnf c bad

let check (n:nat) (fa fb:func) (fuel:nat) (proof:list step) : bool =
  match problem n fa fb fuel with
  | None -> false
  | Some f -> lrat_check f proof

(* If the checker accepts, the two functions are equivalent on buffers of n
   bytes: for every buffer, every argument list and every resolution of
   freeze, both return the same fully defined value. *)
let check_sound (n:nat) (fa fb:func) (fuel:nat) (proof:list step)
  : Lemma (requires check n fa fb fuel proof) (ensures E.equivalent fa fb n) =
  match miterm n fa fb fuel with
  | Some (c, bad) ->
    (match to_cnf c bad with
     | Some f ->
       lrat_sound f proof;
       to_cnf_sound c bad;
       miterm_sound n fa fb fuel)
