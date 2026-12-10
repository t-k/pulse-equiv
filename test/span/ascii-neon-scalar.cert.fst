(* Certificate for span_is_pure_ascii: NEON (pequiv_entry, arm64) against the
   scalar build (span_is_pure_ascii, arm64). Written by hand; the checker
   trusts nothing in it. *)
let fl0 : flags = { nuw = false; nsw = false; exact = false; disjoint = false; nneg = false; samesign = false }

(* The 16-byte loop. Invariant registers: 0 = N, 1 = A's N & -16, 2 = A's
   index, 3 = B's N & -16, 4 = B's index. *)
let cut_body : cut = {
  blk_a = 3; blk_b = 3;
  live_a = [(3, TInt 64); (6, TInt 64)];
  live_b = [(3, TInt 64); (6, TInt 64)];
  width = 16;
  inv = [
    ICmp 5 Eq fl0 (TInt 64) (OReg 1) (OReg 3);
    ICmp 6 Eq fl0 (TInt 64) (OReg 2) (OReg 4);
    IBin 7 And fl0 (TInt 64) (OReg 0) (OInt 18446744073709551600);
    ICmp 8 Eq fl0 (TInt 64) (OReg 1) (OReg 7);
    ICmp 9 Ule fl0 (TInt 64) (OReg 2) (OReg 0);
    IBin 10 Sub fl0 (TInt 64) (OReg 0) (OReg 2);
    ICmp 11 Ugt fl0 (TInt 64) (OReg 10) (OInt 15);
    IBin 12 And fl0 (TInt 1) (OReg 5) (OReg 6);
    IBin 13 And fl0 (TInt 1) (OReg 8) (OReg 9);
    IBin 14 And fl0 (TInt 1) (OReg 12) (OReg 13);
    IBin 15 And fl0 (TInt 1) (OReg 14) (OReg 11)];
  inv_reg = 15; rank_reg = 10; org_reg = 2;
}

(* The byte-at-a-time tail. Invariant registers: 0 = N, 1 = A's index, 2 = B's
   index. *)
let cut_tail : cut = {
  blk_a = 5; blk_b = 20;
  live_a = [(18, TInt 64)];
  live_b = [(58, TInt 64)];
  width = 1;
  inv = [
    ICmp 3 Eq fl0 (TInt 64) (OReg 1) (OReg 2);
    ICmp 4 Ult fl0 (TInt 64) (OReg 1) (OReg 0);
    IBin 5 And fl0 (TInt 1) (OReg 3) (OReg 4);
    IBin 6 Sub fl0 (TInt 64) (OReg 0) (OReg 1)];
  inv_reg = 5; rank_reg = 6; org_reg = 1;
}

let cert : PEquiv.Span.Thm.cert = { cuts = [cut_body; cut_tail]; entry_width = 0; budget = 64 }
