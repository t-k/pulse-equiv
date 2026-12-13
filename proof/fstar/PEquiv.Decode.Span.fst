(* Decoding a span certificate from a number list, reusing PEquiv.Decode for
   types and instructions. Soundness of span mode (PEquiv.Verdict.Span.check_span_sound)
   does not mention the certificate in its conclusion, so decoding a certificate
   needs no additional semantics proof. *)
module PEquiv.Decode.Span

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Span.Inv
open PEquiv.Span.Thm
open PEquiv.Decode

let live_entry_ (_:nat) (ts:list nat) : option ((nat & ty) & list nat) =
  let? r = nat_ ts in
  let? t = ty_ (snd r) in
  Some ((fst r, fst t), snd t)

let cut_ (fuel:nat) (ts:list nat) : option (cut & list nat) =
  let? ba = nat_ ts in
  let? bb = nat_ (snd ba) in
  let? la = counted live_entry_ fuel (snd bb) in
  let? lb = counted live_entry_ fuel (snd la) in
  let? w = nat_ (snd lb) in
  let? inv = counted instr_ fuel (snd w) in
  let? ir = nat_ (snd inv) in
  let? rr = nat_ (snd ir) in
  let? org = nat_ (snd rr) in
  Some ({ blk_a = fst ba; blk_b = fst bb; live_a = fst la; live_b = fst lb;
          width = fst w; inv = fst inv; inv_reg = fst ir; rank_reg = fst rr; org_reg = fst org }, snd org)

let cert_ (fuel:nat) (ts:list nat) : option (cert & list nat) =
  let? cs = counted cut_ fuel ts in
  let? ew = nat_ (snd cs) in
  let? bg = nat_ (snd ew) in
  Some ({ cuts = fst cs; entry_width = fst ew; budget = fst bg }, snd bg)

let cert_of_tokens (ts:list nat) : option cert =
  let? c = cert_ (length ts + 1) ts in
  match snd c with
  | [] -> Some (fst c)
  | _ -> None
