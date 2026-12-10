(* What a positive verdict in span mode means: the buffer length is an
   argument, so the theorem covers every length, not one fixed n. *)
module PEquiv.Equiv.Span

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Sem
open PEquiv.Equiv

(* A span function takes a pointer to the first byte of a buffer and the
   buffer's length in bytes. *)
let span_params : list ty = [TPtr; TInt 64]

let span_args (n:nat) : list value = [VPtr (Some 0); VInt (Some n)]

(* For every buffer of initialised bytes shorter than 2^63 (LLVM caps an
   allocated object at the largest signed pointer-index value) and every way
   of resolving freeze, both functions terminate and return the same fully
   defined value. *)
let equivalent_span (fa fb:func) : prop =
  fa.params == span_params /\ fb.params == span_params /\
  (forall (m:memory) (oa ob:oracle).
     (length m < pow2 63 /\ bytes_ok m) ==>
     (exists (fuel:nat).
        defined (run fa m oa fuel (span_args (length m))) /\
        run fa m oa fuel (span_args (length m)) == run fb m ob fuel (span_args (length m))))
