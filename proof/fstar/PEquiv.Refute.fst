(* The negative verdict: a concrete input on which the two functions do not
   both return the same defined value. The input comes from the solver, which
   is not trusted; this check runs the semantics on it. *)
module PEquiv.Refute

open FStar.List.Tot
open PEquiv.IR
module S = PEquiv.Sem
module E = PEquiv.Equiv
module L = PEquiv.Sem.Lemmas

let list_orc (xs:list nat) : S.oracle =
  fun k -> (match nth xs k with | Some x -> x | None -> 0)

let refutes (n:nat) (fa fb:func) (fuel:nat) (m:S.memory) (args:list S.value) (oa ob:list nat) : bool =
  length m = n && E.bytes_ok m && E.args_ok fa.params args &&
  (let ra = S.run fa m (list_orc oa) fuel args in
   let rb = S.run fb m (list_orc ob) fuel args in
   ra <> S.Timeout && rb <> S.Timeout && ra <> S.Stuck && rb <> S.Stuck &&
   not (E.defined ra && ra = rb))

(* Whether a side is outside the subset on the input. Such an input refutes nothing (the
   semantics says nothing about the program there); the driver reports it as a refusal. *)
let stuck_on (n:nat) (fa fb:func) (fuel:nat) (m:S.memory) (args:list S.value) (oa ob:list nat) : bool =
  S.run fa m (list_orc oa) fuel args = S.Stuck || S.run fb m (list_orc ob) fuel args = S.Stuck

let refutes_sound (n:nat) (fa fb:func) (fuel:nat) (m:S.memory) (args:list S.value) (oa ob:list nat)
  : Lemma (requires refutes n fa fb fuel m args oa ob)
          (ensures ~ (E.equivalent fa fb n)) =
  let orca = list_orc oa in
  let orcb = list_orc ob in
  let ra = S.run fa m orca fuel args in
  let rb = S.run fb m orcb fuel args in
  let contra ()
    : Lemma (requires E.equivalent fa fb n) (ensures False) =
    assert (exists (fuel':nat).
              E.defined (S.run fa m orca fuel' args) /\
              S.run fa m orca fuel' args == S.run fb m orcb fuel' args);
    Classical.exists_elim False #nat
      #(fun fuel' -> E.defined (S.run fa m orca fuel' args) /\
                     S.run fa m orca fuel' args == S.run fb m orcb fuel' args) ()
      (fun (fuel':nat{E.defined (S.run fa m orca fuel' args) /\
                      S.run fa m orca fuel' args == S.run fb m orcb fuel' args}) ->
         L.reach_same fa m orca args fuel fuel';
         L.reach_same fb m orcb args fuel fuel') in
  Classical.move_requires contra ()
