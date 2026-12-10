(* Freeze choices are read from the oracle at a counter. Starting the counter
   at k0 + k is the same as starting it at k with the oracle shifted by k0, so
   a run from the middle can be studied with its counter reset to zero. *)
module PEquiv.Sem.Shift

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Sem
module L = PEquiv.Sem.Lemmas

let shift (orc:oracle) (k0:nat) : oracle = fun j -> orc (k0 + j)

let rec freeze_lanes_shift (orc:oracle) (k0 k:nat) (w:pos) (xs:list sval)
  : Lemma (ensures (let (ys, k') = freeze_lanes (shift orc k0) k w xs in
                    freeze_lanes orc (k0 + k) w xs == (ys, k0 + k')))
          (decreases xs) =
  match xs with
  | [] -> ()
  | _ :: tl -> freeze_lanes_shift orc k0 (k + 1) w tl

let shift_res (k0:nat) (r:res (env & nat)) : res (env & nat) =
  match r with
  | Ok (e, k) -> Ok (e, k0 + k)
  | Bad err -> Bad err

#push-options "--z3rlimit 100 --fuel 1 --ifuel 1"
let exec_instr_shift (m:memory) (orc:oracle) (k0 k:nat) (e:env) (i:instr)
  : Lemma (exec_instr m orc e (k0 + k) i == shift_res k0 (exec_instr m (shift orc k0) e k i)) =
  match i with
  | IFreeze dst t a ->
    (match eval_operand e t a with
     | Ok va ->
       (match lanes_res t va with
        | Ok (w, xs) -> freeze_lanes_shift orc k0 k w xs
        | _ -> ())
     | _ -> ())
  | _ -> ()
#pop-options

let rec exec_body_shift (m:memory) (orc:oracle) (k0 k:nat) (e:env) (is:list instr)
  : Lemma (ensures exec_body m orc e (k0 + k) is == shift_res k0 (exec_body m (shift orc k0) e k is))
          (decreases is) =
  match is with
  | [] -> ()
  | i :: tl ->
    exec_instr_shift m orc k0 k e i;
    match exec_instr m (shift orc k0) e k i with
    | Ok (e', k') -> exec_body_shift m orc k0 k' e' tl
    | _ -> ()

#push-options "--z3rlimit 100 --fuel 1 --ifuel 1"
let rec run_from_shift (f:func) (m:memory) (orc:oracle) (k0:nat) (fuel:nat)
                       (pred:option nat) (cur:nat) (e:env) (k:nat)
  : Lemma (ensures run_from f m orc fuel pred cur e (k0 + k) == run_from f m (shift orc k0) fuel pred cur e k)
          (decreases fuel) =
  if fuel = 0 then ()
  else
    match nth f.blocks cur with
    | None -> ()
    | Some b ->
      match exec_phis e pred b.phis e with
      | Bad _ -> ()
      | Ok e1 ->
        exec_body_shift m orc k0 k e1 b.body;
        match exec_body m (shift orc k0) e1 k b.body with
        | Bad _ -> ()
        | Ok (e2, k2) ->
          match b.term with
          | TRet _ _ -> ()
          | TBr target -> run_from_shift f m orc k0 (fuel - 1) (Some cur) target e2 k2
          | TCondBr c l1 l2 ->
            (match eval_operand e2 (TInt 1) c with
             | Ok (VInt (Some x)) ->
               run_from_shift f m orc k0 (fuel - 1) (Some cur) (if x % 2 = 1 then l1 else l2) e2 k2
             | _ -> ())
          | TSwitch w c default cases ->
            (match eval_operand e2 (TInt w) c with
             | Ok (VInt (Some x)) ->
               let target = (match assoc x cases with | Some l -> l | None -> default) in
               run_from_shift f m orc k0 (fuel - 1) (Some cur) target e2 k2
             | _ -> ())

let brun_shift (f:func) (m:memory) (orc:oracle) (k0:nat) (fuel:nat) (cur:nat) (e:env) (k:nat)
  : Lemma (L.brun f m orc fuel cur e (k0 + k) == L.brun f m (shift orc k0) fuel cur e k) =
  match nth f.blocks cur with
  | None -> ()
  | Some b ->
    exec_body_shift m orc k0 k e b.body;
    match exec_body m (shift orc k0) e k b.body with
    | Bad _ -> ()
    | Ok (e2, k2) ->
      match b.term with
      | TRet _ _ -> ()
      | TBr target -> run_from_shift f m orc k0 fuel (Some cur) target e2 k2
      | TCondBr c l1 l2 ->
        (match eval_operand e2 (TInt 1) c with
         | Ok (VInt (Some x)) ->
           run_from_shift f m orc k0 fuel (Some cur) (if x % 2 = 1 then l1 else l2) e2 k2
         | _ -> ())
      | TSwitch w c default cases ->
        (match eval_operand e2 (TInt w) c with
         | Ok (VInt (Some x)) ->
           let target = (match assoc x cases with | Some l -> l | None -> default) in
           run_from_shift f m orc k0 fuel (Some cur) target e2 k2
         | _ -> ())
#pop-options

(* A body without freeze does not read the oracle. *)
let rec no_freeze (is:list instr) : bool =
  match is with
  | [] -> true
  | IFreeze _ _ _ :: _ -> false
  | _ :: tl -> no_freeze tl

#push-options "--z3rlimit 100 --fuel 1 --ifuel 1"
let rec exec_body_orc (m:memory) (orc orc':oracle) (e:env) (k:nat) (is:list instr)
  : Lemma (requires no_freeze is)
          (ensures exec_body m orc e k is == exec_body m orc' e k is)
          (decreases is) =
  match is with
  | [] -> ()
  | i :: tl ->
    assert (exec_instr m orc e k i == exec_instr m orc' e k i);
    match exec_instr m orc e k i with
    | Ok (e', k') -> exec_body_orc m orc orc' e' k' tl
    | _ -> ()
#pop-options

(* ---- more fuel changes nothing once a run has finished ---- *)

#push-options "--z3rlimit 100 --fuel 1 --ifuel 1"
let brun_le (f:func) (m:memory) (orc:oracle) (fuel fuel':nat) (cur:nat) (e:env) (k:nat)
  : Lemma (requires fuel <= fuel' /\ L.brun f m orc fuel cur e k <> Timeout)
          (ensures L.brun f m orc fuel' cur e k == L.brun f m orc fuel cur e k) =
  match nth f.blocks cur with
  | None -> ()
  | Some b ->
    match exec_body m orc e k b.body with
    | Bad _ -> ()
    | Ok (e2, k2) ->
      match b.term with
      | TRet _ _ -> ()
      | TBr target -> L.run_from_le f m orc fuel fuel' (Some cur) target e2 k2
      | TCondBr c l1 l2 ->
        (match eval_operand e2 (TInt 1) c with
         | Ok (VInt (Some x)) ->
           L.run_from_le f m orc fuel fuel' (Some cur) (if x % 2 = 1 then l1 else l2) e2 k2
         | _ -> ())
      | TSwitch w c default cases ->
        (match eval_operand e2 (TInt w) c with
         | Ok (VInt (Some x)) ->
           let target = (match assoc x cases with | Some l -> l | None -> default) in
           L.run_from_le f m orc fuel fuel' (Some cur) target e2 k2
         | _ -> ())
#pop-options

let sreach (f:func) (m:memory) (orc:oracle) (cur:nat) (e:env) (k:nat) (o:outcome) : prop =
  exists (fuel:nat). L.brun f m orc fuel cur e k == o

(* Two runs that reach the same finished outcome reach it with one amount of fuel. *)
let brun_join (fa fb:func) (m:memory) (oa ob:oracle) (ca cb:nat) (ea eb:env) (ka kb:nat) (o:outcome)
  : Lemma (requires o <> Timeout /\ sreach fa m oa ca ea ka o /\ sreach fb m ob cb eb kb o)
          (ensures exists (fuel:nat). L.brun fa m oa fuel ca ea ka == o /\ L.brun fb m ob fuel cb eb kb == o) =
  let goal = exists (fuel:nat). L.brun fa m oa fuel ca ea ka == o /\ L.brun fb m ob fuel cb eb kb == o in
  Classical.exists_elim goal #nat #(fun fa' -> L.brun fa m oa fa' ca ea ka == o) ()
    (fun (fa':nat{L.brun fa m oa fa' ca ea ka == o}) ->
       Classical.exists_elim goal #nat #(fun fb' -> L.brun fb m ob fb' cb eb kb == o) ()
         (fun (fb':nat{L.brun fb m ob fb' cb eb kb == o}) ->
            brun_le fa m oa fa' (fa' + fb') ca ea ka;
            brun_le fb m ob fb' (fa' + fb') cb eb kb))

(* A run from counter k0 + k with the oracle as is, seen from counter k with the oracle shifted. *)
let sreach_shift (f:func) (m:memory) (orc:oracle) (k0:nat) (cur:nat) (e:env) (k:nat) (o:outcome)
  : Lemma (sreach f m orc cur e (k0 + k) o <==> sreach f m (shift orc k0) cur e k o) =
  Classical.forall_intro (fun (fuel:nat) -> brun_shift f m orc k0 fuel cur e k)
