(* The entry points of the precompiled span checker (tools/check-span.sh):
   PEquiv.Verdict.Span on functions and certificates decoded from number lists.
   Extracted and compiled once into build/span-checker. *)
module PEquiv.Verdict.Span.Tokens

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Span.Inv
open PEquiv.Span.Thm
module D = PEquiv.Decode
module DS = PEquiv.Decode.Span
module VS = PEquiv.Verdict.Span
module ES = PEquiv.Equiv.Span

let triple (ta tb tc:list nat) : option (func & func & cert) =
  match D.func_of_tokens ta, D.func_of_tokens tb, DS.cert_of_tokens tc with
  | Some fa, Some fb, Some ce -> Some (fa, fb, ce)
  | _ -> None

let decodes (ta tb tc:list nat) : bool = Some? (triple ta tb tc)

let problems (ta tb tc:list nat) =
  match triple ta tb tc with
  | Some (fa, fb, ce) -> Some (VS.problems fa fb ce)
  | None -> None

let shape (tc:list nat) : list (nat & nat) =
  match DS.cert_of_tokens tc with
  | Some ce ->
    (0, ce.entry_width) :: map (fun (ct:cut) -> (PEquiv.Span.Obl.lives_len ct, ct.width)) ce.cuts
  | None -> []

let check (ta tb tc:list nat) (proofs:list (list PEquiv.Lrat.step)) : bool =
  match triple ta tb tc with
  | Some (fa, fb, ce) -> VS.check_span fa fb ce proofs
  | None -> false

(* An accepted span proof means the decoded functions are equivalent on buffers of every length < 2^63. *)
let check_sound (ta tb tc:list nat) (proofs:list (list PEquiv.Lrat.step))
  : Lemma (requires check ta tb tc proofs)
          (ensures (match D.func_of_tokens ta, D.func_of_tokens tb with
                    | Some fa, Some fb -> ES.equivalent_span fa fb
                    | _ -> False)) =
  match triple ta tb tc with
  | Some (fa, fb, ce) -> VS.check_span_sound fa fb ce proofs
