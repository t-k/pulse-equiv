(* Span mode's theorem: if every obligation is unsatisfiable, the two
   functions are equivalent on buffers of every length.

   The cut obligations are joined by strong induction on the rank: from a pair
   of states at a cut with rank r, the obligation of that cut reaches either
   the same return on both sides or a pair of states at a cut with a smaller
   rank, where the induction hypothesis applies. The entry obligation then
   joins the start of both functions to the cuts it reaches. *)
module PEquiv.Span.Thm

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Span.Inv
open PEquiv.Span.Good
open PEquiv.Span.Obl
module S = PEquiv.Sem
module E = PEquiv.Equiv
module ES = PEquiv.Equiv.Span
module M = PEquiv.Miter

(* What a span certificate proposes: the cut points with their invariants,
   how many bytes the entry obligation may read, and how many merged blocks
   each obligation may execute per side. *)
type cert = { cuts : list cut; entry_width : nat; budget : nat }

let cuts_unsat (fa fb:func) (ce:cert) : prop =
  forall (ct:cut). memP ct ce.cuts ==> M.unsat (obl_cut fa fb ce.cuts ce.budget ct)

let span_unsat (fa fb:func) (ce:cert) : prop =
  fa.params == ES.span_params /\ fb.params == ES.span_params /\
  M.unsat (obl_entry fa fb ce.cuts ce.budget ce.entry_width) /\ cuts_unsat fa fb ce

let rec at_rank (fa fb:func) (ce:cert) (m:S.memory) (oa ob:S.oracle) (r:nat)
                (ct:cut) (ea eb:S.env) (ka kb p:nat)
  : Lemma (requires cuts_unsat fa fb ce /\ length m < pow2 63 /\ E.bytes_ok m /\
                    memP ct ce.cuts /\ inv_holds m ct (length m) ea eb r p)
          (ensures goal_abs fa fb m oa ob ct ea eb ka kb)
          (decreases r) =
  let h (ct':cut) (ea' eb':S.env) (ka' kb' r' p':nat)
    : Lemma (requires memP ct' ce.cuts /\ below (Some r) r' /\ inv_holds m ct' (length m) ea' eb' r' p')
            (ensures goal_abs fa fb m oa ob ct' ea' eb' ka' kb') =
    at_rank fa fb ce m oa ob r' ct' ea' eb' ka' kb' p' in
  cut_point fa fb ce.cuts ce.budget ct m oa ob ea eb ka kb r p h

let span_point (fa fb:func) (ce:cert) (m:S.memory) (oa ob:S.oracle)
  : Lemma (requires span_unsat fa fb ce /\ length m < pow2 63 /\ E.bytes_ok m)
          (ensures (let args = ES.span_args (length m) in
                    exists (fuel:nat).
                      E.defined (S.run fa m oa fuel args) /\
                      S.run fa m oa fuel args == S.run fb m ob fuel args)) =
  let h (ct:cut) (ea eb:S.env) (ka kb r p:nat)
    : Lemma (requires memP ct ce.cuts /\ below None r /\ inv_holds m ct (length m) ea eb r p)
            (ensures goal_abs fa fb m oa ob ct ea eb ka kb) =
    at_rank fa fb ce m oa ob r ct ea eb ka kb p in
  entry_point fa fb ce.cuts ce.budget ce.entry_width m oa ob h

let span_sound (fa fb:func) (ce:cert)
  : Lemma (requires span_unsat fa fb ce) (ensures ES.equivalent_span fa fb) =
  let aux (m:S.memory) (oa ob:S.oracle)
    : Lemma ((length m < pow2 63 /\ E.bytes_ok m) ==>
             (exists (fuel:nat).
                E.defined (S.run fa m oa fuel (ES.span_args (length m))) /\
                S.run fa m oa fuel (ES.span_args (length m)) == S.run fb m ob fuel (ES.span_args (length m)))) =
    if length m < pow2 63 && E.bytes_ok m then span_point fa fb ce m oa ob in
  Classical.forall_intro_3 aux
