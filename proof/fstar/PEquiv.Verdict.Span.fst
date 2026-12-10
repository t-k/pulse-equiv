(* The span-mode checker and what its answer means. Every obligation is a
   circuit of its own, turned into clauses and refuted by its own LRAT proof. *)
module PEquiv.Verdict.Span

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Cnf
open PEquiv.Lrat
open PEquiv.Span.Inv
open PEquiv.Span.Obl
open PEquiv.Span.Thm
module M = PEquiv.Miter
module ES = PEquiv.Equiv.Span
module LP = FStar.List.Tot.Properties

(* The obligations in order: the entry, then one per cut. *)
let obligations (fa fb:func) (ce:cert) : list (option (circuit & lit)) =
  obl_entry fa fb ce.cuts ce.budget ce.entry_width :: map (obl_cut fa fb ce.cuts ce.budget) ce.cuts

(* What the driver needs for each obligation: the clauses and the input gates. *)
let problems (fa fb:func) (ce:cert) : list (option (cnf & list (nat & nat))) =
  map (fun (r:option (circuit & lit)) ->
         match r with
         | None -> None
         | Some (c, bad) ->
           (match to_cnf c bad with
            | None -> None
            | Some f -> Some (f, PEquiv.Verdict.in_gates c)))
      (obligations fa fb ce)

let obl_check (r:option (circuit & lit)) (proof:list step) : bool =
  match r with
  | None -> false
  | Some (c, bad) ->
    (match to_cnf c bad with
     | None -> false
     | Some f -> lrat_check f proof)

let obl_check_sound (r:option (circuit & lit)) (proof:list step)
  : Lemma (requires obl_check r proof) (ensures M.unsat r) =
  match r with
  | Some (c, bad) ->
    (match to_cnf c bad with
     | Some f -> lrat_sound f proof; to_cnf_sound c bad)

let rec all_check (rs:list (option (circuit & lit))) (proofs:list (list step)) : bool =
  match rs, proofs with
  | [], [] -> true
  | r :: rt, p :: pt -> obl_check r p && all_check rt pt
  | _ -> false

let rec all_check_sound (rs:list (option (circuit & lit))) (proofs:list (list step))
  : Lemma (requires all_check rs proofs)
          (ensures forall (r:option (circuit & lit)). memP r rs ==> M.unsat r) =
  match rs, proofs with
  | [], [] -> ()
  | r :: rt, p :: pt -> obl_check_sound r p; all_check_sound rt pt

let check_span (fa fb:func) (ce:cert) (proofs:list (list step)) : bool =
  fa.params = ES.span_params && fb.params = ES.span_params && all_check (obligations fa fb ce) proofs

(* If the checker accepts, the two functions are equivalent on buffers of every
   length below 2^63: called with the buffer and its length, for every
   resolution of freeze, both return the same fully defined value. *)
let check_span_sound (fa fb:func) (ce:cert) (proofs:list (list step))
  : Lemma (requires check_span fa fb ce proofs) (ensures ES.equivalent_span fa fb) =
  let rs = obligations fa fb ce in
  all_check_sound rs proofs;
  let cut_ok (ct:cut)
    : Lemma (requires memP ct ce.cuts) (ensures M.unsat (obl_cut fa fb ce.cuts ce.budget ct)) =
    LP.memP_map_intro (obl_cut fa fb ce.cuts ce.budget) ct ce.cuts in
  Classical.forall_intro (Classical.move_requires cut_ok);
  span_sound fa fb ce
