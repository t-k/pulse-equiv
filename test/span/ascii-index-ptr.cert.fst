(* Certificate for the scan of test/span/ascii-ptr.c: the index loop (A) against the
   pointer loop (B), both scalar arm64. Written by hand; the checker trusts nothing
   in it. B's live registers are pointers; `IBitcast TPtr ... (TInt 64)` reads a
   pointer's offset in the buffer (certificates only: LLVM has no such bitcast and
   the translator refuses it). *)
let fl0 : flags = { nuw = false; nsw = false; exact = false; disjoint = false; nneg = false; samesign = false }

(* Invariant registers: 0 = N, 1 = A's index, 2 = B's end pointer, 3 = B's pointer. *)
let cut_loop : cut = {
  blk_a = 1; blk_b = 1;
  live_a = [(3, TInt 64)];
  live_b = [(2, TPtr); (4, TPtr)];
  width = 1;
  inv = [
    IBitcast 4 TPtr (OReg 2) (TInt 64);
    IBitcast 5 TPtr (OReg 3) (TInt 64);
    ICmp 6 Eq fl0 (TInt 64) (OReg 4) (OReg 0);
    ICmp 7 Eq fl0 (TInt 64) (OReg 5) (OReg 1);
    ICmp 8 Ult fl0 (TInt 64) (OReg 1) (OReg 0);
    IBin 9 And fl0 (TInt 1) (OReg 6) (OReg 7);
    IBin 10 And fl0 (TInt 1) (OReg 9) (OReg 8);
    IBin 11 Sub fl0 (TInt 64) (OReg 0) (OReg 1)];
  inv_reg = 10; rank_reg = 11; org_reg = 1;
}

let cert : PEquiv.Span.Thm.cert = { cuts = [cut_loop]; entry_width = 0; budget = 64 }
