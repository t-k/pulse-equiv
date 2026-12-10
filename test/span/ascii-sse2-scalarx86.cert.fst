(* Certificate for span_is_pure_ascii: SSE2 (pequiv_entry, x86-64) against the
   scalar build (span_is_pure_ascii, x86-64). Written by hand; the checker
   trusts nothing in it. *)
let fl0 : flags = { nuw = false; nsw = false; exact = false; disjoint = false; nneg = false; samesign = false }

(* The 16-byte loop. Invariant registers: 0 = N, 1 = A's index, 2 = B's
   index. *)
let cut_body : cut = {
  blk_a = 2; blk_b = 2;
  live_a = [(5, TInt 64)];
  live_b = [(5, TInt 64)];
  width = 16;
  inv = [
    ICmp 3 Eq fl0 (TInt 64) (OReg 1) (OReg 2);
    ICmp 4 Ule fl0 (TInt 64) (OReg 1) (OReg 0);
    IBin 5 Sub fl0 (TInt 64) (OReg 0) (OReg 1);
    ICmp 6 Ugt fl0 (TInt 64) (OReg 5) (OInt 15);
    IBin 7 And fl0 (TInt 1) (OReg 3) (OReg 4);
    IBin 8 And fl0 (TInt 1) (OReg 7) (OReg 6)];
  inv_reg = 8; rank_reg = 5; org_reg = 1;
}

(* The byte-at-a-time tail. Invariant registers: 0 = N, 1 = A's index, 2 = B's
   index. *)
let cut_tail : cut = {
  blk_a = 4; blk_b = 19;
  live_a = [(14, TInt 64)];
  live_b = [(57, TInt 64)];
  width = 1;
  inv = [
    ICmp 3 Eq fl0 (TInt 64) (OReg 1) (OReg 2);
    ICmp 4 Ult fl0 (TInt 64) (OReg 1) (OReg 0);
    IBin 5 And fl0 (TInt 1) (OReg 3) (OReg 4);
    IBin 6 Sub fl0 (TInt 64) (OReg 0) (OReg 1)];
  inv_reg = 5; rank_reg = 6; org_reg = 1;
}

let cert : PEquiv.Span.Thm.cert = { cuts = [cut_body; cut_tail]; entry_width = 0; budget = 64 }
