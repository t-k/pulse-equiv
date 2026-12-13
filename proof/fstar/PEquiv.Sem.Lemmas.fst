(* Facts about the semantics that merging symbolic states relies on:
   more fuel never changes a finished run, and an environment with more
   bindings never changes a run that did not get stuck. *)
module PEquiv.Sem.Lemmas

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Sem

(* ---- sub-environments ---- *)

let sub (e' e:env) : prop = forall (r:nat). Some? (assoc r e') ==> assoc r e == assoc r e'

let sub_refl (e:env) : Lemma (sub e e) = ()

let sub_cons (e' e:env) (r:nat) (v:value)
  : Lemma (requires sub e' e) (ensures sub ((r, v) :: e') ((r, v) :: e)) = ()

let eval_mono (e' e:env) (t:ty) (o:operand)
  : Lemma (requires sub e' e)
          (ensures (match eval_operand e' t o with
                    | Ok v -> eval_operand e t o == Ok v
                    | Bad err -> err == EStuck)) = ()

let rec eval_tables_mono (e' e:env) (ts:list operand)
  : Lemma (requires sub e' e)
          (ensures (match eval_tables e' ts with
                    | Ok v -> eval_tables e ts == Ok v
                    | Bad err -> err == EStuck)) =
  match ts with
  | [] -> ()
  | o :: tl -> eval_mono e' e tbl_ty o; eval_tables_mono e' e tl

let not_stuck (#a:Type) (r:res a) : bool =
  match r with
  | Bad EStuck -> false
  | _ -> true

let same_step (r' r:res (env & nat)) : prop =
  match r', r with
  | Ok (e1', k1'), Ok (e1, k1) -> k1 == k1' /\ sub e1' e1
  | Bad EUB, Bad EUB -> True
  | _ -> False

#push-options "--z3rlimit 200 --fuel 1 --ifuel 2"
let exec_instr_mono (m:memory) (orc:oracle) (e' e:env) (k:nat) (i:instr)
  : Lemma (requires sub e' e /\ not_stuck (exec_instr m orc e' k i))
          (ensures same_step (exec_instr m orc e' k i) (exec_instr m orc e k i)) =
  match i with
  | IBin dst _ _ t a b ->
    eval_mono e' e t a; eval_mono e' e t b;
    (match exec_instr m orc e' k i with | Ok ((_, r) :: _, _) -> sub_cons e' e dst r | _ -> ())
  | ICmp dst _ _ t a b ->
    eval_mono e' e t a; eval_mono e' e t b;
    (match exec_instr m orc e' k i with | Ok ((_, r) :: _, _) -> sub_cons e' e dst r | _ -> ())
  | ICast dst _ _ from a _ ->
    eval_mono e' e from a;
    (match exec_instr m orc e' k i with | Ok ((_, r) :: _, _) -> sub_cons e' e dst r | _ -> ())
  | IBitcast dst from a _ ->
    eval_mono e' e from a;
    (match exec_instr m orc e' k i with | Ok ((_, r) :: _, _) -> sub_cons e' e dst r | _ -> ())
  | ISelect dst ct c t a b ->
    eval_mono e' e ct c; eval_mono e' e t a; eval_mono e' e t b;
    (match exec_instr m orc e' k i with | Ok ((_, r) :: _, _) -> sub_cons e' e dst r | _ -> ())
  | ILoad dst _ p _ ->
    eval_mono e' e TPtr p;
    (match exec_instr m orc e' k i with | Ok ((_, r) :: _, _) -> sub_cons e' e dst r | _ -> ())
  | IGep dst _ p _ ->
    eval_mono e' e TPtr p;
    (match exec_instr m orc e' k i with | Ok ((_, r) :: _, _) -> sub_cons e' e dst r | _ -> ())
  | IGepV dst _ _ p it idx ->
    eval_mono e' e TPtr p; eval_mono e' e it idx;
    (match exec_instr m orc e' k i with | Ok ((_, r) :: _, _) -> sub_cons e' e dst r | _ -> ())
  | ICttz dst t a _ _ _ ->
    eval_mono e' e t a;
    (match exec_instr m orc e' k i with | Ok ((_, r) :: _, _) -> sub_cons e' e dst r | _ -> ())
  | IRange dst t a _ ->
    eval_mono e' e t a;
    (match exec_instr m orc e' k i with | Ok ((_, r) :: _, _) -> sub_cons e' e dst r | _ -> ())
  | INoundef t a ->
    eval_mono e' e t a
  | IFCmp dst _ a b ->
    eval_mono e' e (TInt 64) a; eval_mono e' e (TInt 64) b;
    (match exec_instr m orc e' k i with | Ok ((_, r) :: _, _) -> sub_cons e' e dst r | _ -> ())
  | IFreeze dst t a ->
    eval_mono e' e t a;
    (match exec_instr m orc e' k i with | Ok ((_, r) :: _, _) -> sub_cons e' e dst r | _ -> ())
  | IReduce dst _ t a ->
    eval_mono e' e t a;
    (match exec_instr m orc e' k i with | Ok ((_, r) :: _, _) -> sub_cons e' e dst r | _ -> ())
  | IUn dst _ t a ->
    eval_mono e' e t a;
    (match exec_instr m orc e' k i with | Ok ((_, r) :: _, _) -> sub_cons e' e dst r | _ -> ())
  | IFsh dst _ t a b c ->
    eval_mono e' e t a; eval_mono e' e t b; eval_mono e' e t c;
    (match exec_instr m orc e' k i with | Ok ((_, r) :: _, _) -> sub_cons e' e dst r | _ -> ())
  | ICmp3 dst _ from a b _ ->
    eval_mono e' e from a; eval_mono e' e from b;
    (match exec_instr m orc e' k i with | Ok ((_, r) :: _, _) -> sub_cons e' e dst r | _ -> ())
  | ICrc dst _ rt a dt b _ ->
    eval_mono e' e rt a; eval_mono e' e dt b;
    (match exec_instr m orc e' k i with | Ok ((_, r) :: _, _) -> sub_cons e' e dst r | _ -> ())
  | IDiv dst _ _ _ t a b ->
    eval_mono e' e t a; eval_mono e' e t b;
    (match exec_instr m orc e' k i with | Ok ((_, r) :: _, _) -> sub_cons e' e dst r | _ -> ())
  | ITbl dst t ts idx ->
    eval_tables_mono e' e ts; eval_mono e' e t idx;
    (match exec_instr m orc e' k i with | Ok ((_, r) :: _, _) -> sub_cons e' e dst r | _ -> ())
  | IAlloca dst cell size live ->
    sub_cons e' e cell (fresh_cell live size);
    sub_cons ((cell, fresh_cell live size) :: e') ((cell, fresh_cell live size) :: e) dst (VInt (Some 0))
  | ILife cell _ ->
    assert (Some? (assoc cell e') ==> assoc cell e == assoc cell e');
    (match exec_instr m orc e' k i with | Ok ((_, r) :: _, _) -> sub_cons e' e cell r | _ -> ())
  | ISlotGep dst cell _ _ p it idx ->
    assert (Some? (assoc cell e') ==> assoc cell e == assoc cell e');
    eval_mono e' e (TInt 64) p; eval_mono e' e it idx;
    (match exec_instr m orc e' k i with | Ok ((_, r) :: _, _) -> sub_cons e' e dst r | _ -> ())
  | ISlotLoad dst cell _ p _ ->
    assert (Some? (assoc cell e') ==> assoc cell e == assoc cell e');
    eval_mono e' e (TInt 64) p;
    (match exec_instr m orc e' k i with | Ok ((_, r) :: _, _) -> sub_cons e' e dst r | _ -> ())
  | IStore cell t a p _ ->
    assert (Some? (assoc cell e') ==> assoc cell e == assoc cell e');
    eval_mono e' e (TInt 64) p; eval_mono e' e t a;
    (match exec_instr m orc e' k i with | Ok ((_, r) :: _, _) -> sub_cons e' e cell r | _ -> ())
#pop-options

let rec exec_body_mono (m:memory) (orc:oracle) (e' e:env) (k:nat) (is:list instr)
  : Lemma (requires sub e' e /\ not_stuck (exec_body m orc e' k is))
          (ensures same_step (exec_body m orc e' k is) (exec_body m orc e k is))
          (decreases is) =
  match is with
  | [] -> ()
  | i :: tl ->
    exec_instr_mono m orc e' e k i;
    (match exec_instr m orc e' k i, exec_instr m orc e k i with
     | Ok (e1', k1), Ok (e1, _) -> exec_body_mono m orc e1' e1 k1 tl
     | _ -> ())

let rec exec_phis_mono (old' old:env) (pred:option nat) (ps:list phi) (acc' acc:env)
  : Lemma (requires sub old' old /\ sub acc' acc /\ not_stuck (exec_phis old' pred ps acc'))
          (ensures (match exec_phis old' pred ps acc', exec_phis old pred ps acc with
                    | Ok e1', Ok e1 -> sub e1' e1
                    | Bad EUB, Bad EUB -> True
                    | _ -> False))
          (decreases ps) =
  match ps with
  | [] -> ()
  | p :: tl ->
    (match pred with
     | None -> ()
     | Some from ->
       match assoc from p.phi_in with
       | None -> ()
       | Some o ->
         eval_mono old' old p.phi_ty o;
         match eval_operand old' p.phi_ty o with
         | Ok v ->
           sub_cons acc' acc p.phi_dst v;
           exec_phis_mono old' old pred tl ((p.phi_dst, v) :: acc') ((p.phi_dst, v) :: acc)
         | _ -> ())

#push-options "--z3rlimit 200 --fuel 1 --ifuel 2"
let rec run_from_mono (f:func) (m:memory) (orc:oracle) (fuel:nat)
                      (pred:option nat) (cur:nat) (e' e:env) (k:nat)
  : Lemma (requires sub e' e /\ run_from f m orc fuel pred cur e' k <> Stuck)
          (ensures run_from f m orc fuel pred cur e k == run_from f m orc fuel pred cur e' k)
          (decreases fuel) =
  if fuel = 0 then ()
  else
    match nth f.blocks cur with
    | None -> ()
    | Some b ->
      exec_phis_mono e' e pred b.phis e' e;
      match exec_phis e' pred b.phis e', exec_phis e pred b.phis e with
      | Ok e1', Ok e1 ->
        exec_body_mono m orc e1' e1 k b.body;
        (match exec_body m orc e1' k b.body, exec_body m orc e1 k b.body with
         | Ok (e2', k2), Ok (e2, _) ->
           (match b.term with
            | TRet t o -> eval_mono e2' e2 t o
            | TBr target -> run_from_mono f m orc (fuel - 1) (Some cur) target e2' e2 k2
            | TCondBr c l1 l2 ->
              eval_mono e2' e2 (TInt 1) c;
              (match eval_operand e2' (TInt 1) c with
               | Ok (VInt (Some x)) ->
                 run_from_mono f m orc (fuel - 1) (Some cur) (if x % 2 = 1 then l1 else l2) e2' e2 k2
               | _ -> ())
            | TSwitch w c default cases ->
              eval_mono e2' e2 (TInt w) c;
              (match eval_operand e2' (TInt w) c with
               | Ok (VInt (Some x)) ->
                 let target = (match assoc x cases with | Some l -> l | None -> default) in
                 run_from_mono f m orc (fuel - 1) (Some cur) target e2' e2 k2
               | _ -> ()))
         | _ -> ())
      | _ -> ()

(* ---- more fuel ---- *)

let rec run_from_more (f:func) (m:memory) (orc:oracle) (fuel:nat)
                      (pred:option nat) (cur:nat) (e:env) (k:nat)
  : Lemma (requires run_from f m orc fuel pred cur e k <> Timeout)
          (ensures run_from f m orc (fuel + 1) pred cur e k == run_from f m orc fuel pred cur e k)
          (decreases fuel) =
  if fuel = 0 then ()
  else
    match nth f.blocks cur with
    | None -> ()
    | Some b ->
      match exec_phis e pred b.phis e with
      | Bad _ -> ()
      | Ok e1 ->
        match exec_body m orc e1 k b.body with
        | Bad _ -> ()
        | Ok (e2, k2) ->
          match b.term with
          | TRet _ _ -> ()
          | TBr target -> run_from_more f m orc (fuel - 1) (Some cur) target e2 k2
          | TCondBr c l1 l2 ->
            (match eval_operand e2 (TInt 1) c with
             | Ok (VInt (Some x)) ->
               run_from_more f m orc (fuel - 1) (Some cur) (if x % 2 = 1 then l1 else l2) e2 k2
             | _ -> ())
          | TSwitch w c default cases ->
            (match eval_operand e2 (TInt w) c with
             | Ok (VInt (Some x)) ->
               let target = (match assoc x cases with | Some l -> l | None -> default) in
               run_from_more f m orc (fuel - 1) (Some cur) target e2 k2
             | _ -> ())
#pop-options

let rec run_from_le (f:func) (m:memory) (orc:oracle) (fuel fuel':nat)
                    (pred:option nat) (cur:nat) (e:env) (k:nat)
  : Lemma (requires fuel <= fuel' /\ run_from f m orc fuel pred cur e k <> Timeout)
          (ensures run_from f m orc fuel' pred cur e k == run_from f m orc fuel pred cur e k)
          (decreases (fuel' - fuel)) =
  if fuel = fuel' then ()
  else begin
    run_from_more f m orc fuel pred cur e k;
    run_from_le f m orc (fuel + 1) fuel' pred cur e k
  end

(* ---- a run that starts after the phis of a block ---- *)

let term_run (f:func) (m:memory) (orc:oracle) (fuel:nat) (cur:nat) (t:terminator) (e2:env) (k2:nat) : outcome =
  match t with
  | TRet t o ->
    (match eval_operand e2 t o with
     | Ok (VInt (Some x)) ->
       (match t with
        | TInt w -> if in_range w f.ret_range x then Ret (VInt (Some x)) else Ret (VInt None)
        | _ -> Stuck)
     | Ok v -> Ret v
     | Bad err -> of_err err)
  | TBr target -> run_from f m orc fuel (Some cur) target e2 k2
  | TCondBr c l1 l2 ->
    (match eval_operand e2 (TInt 1) c with
     | Ok (VInt (Some x)) -> run_from f m orc fuel (Some cur) (if x % 2 = 1 then l1 else l2) e2 k2
     | Ok (VInt None) -> UB
     | Ok _ -> Stuck
     | Bad err -> of_err err)
  | TSwitch w c default cases ->
    (match eval_operand e2 (TInt w) c with
     | Ok (VInt (Some x)) ->
       let target = (match assoc x cases with | Some l -> l | None -> default) in
       run_from f m orc fuel (Some cur) target e2 k2
     | Ok (VInt None) -> UB
     | Ok _ -> Stuck
     | Bad err -> of_err err)

(* The body and terminator of block cur, then `fuel` more blocks. *)
let brun (f:func) (m:memory) (orc:oracle) (fuel:nat) (cur:nat) (e1:env) (k:nat) : outcome =
  match nth f.blocks cur with
  | None -> Stuck
  | Some b ->
    match exec_body m orc e1 k b.body with
    | Bad err -> of_err err
    | Ok (e2, k2) -> term_run f m orc fuel cur b.term e2 k2

let run_from_unfold (f:func) (m:memory) (orc:oracle) (fuel:pos)
                    (pred:option nat) (cur:nat) (e:env) (k:nat)
  : Lemma (run_from f m orc fuel pred cur e k ==
           (match nth f.blocks cur with
            | None -> Stuck
            | Some b ->
              match exec_phis e pred b.phis e with
              | Bad err -> of_err err
              | Ok e1 -> brun f m orc (fuel - 1) cur e1 k)) = ()

#push-options "--z3rlimit 200 --fuel 1 --ifuel 2"
let brun_mono (f:func) (m:memory) (orc:oracle) (fuel:nat) (cur:nat) (e' e:env) (k:nat)
  : Lemma (requires sub e' e /\ brun f m orc fuel cur e' k <> Stuck)
          (ensures brun f m orc fuel cur e k == brun f m orc fuel cur e' k) =
  match nth f.blocks cur with
  | None -> ()
  | Some b ->
    exec_body_mono m orc e' e k b.body;
    match exec_body m orc e' k b.body, exec_body m orc e k b.body with
    | Ok (e2', k2), Ok (e2, _) ->
      (match b.term with
       | TRet t o -> eval_mono e2' e2 t o
       | TBr target -> run_from_mono f m orc fuel (Some cur) target e2' e2 k2
       | TCondBr c l1 l2 ->
         eval_mono e2' e2 (TInt 1) c;
         (match eval_operand e2' (TInt 1) c with
          | Ok (VInt (Some x)) -> run_from_mono f m orc fuel (Some cur) (if x % 2 = 1 then l1 else l2) e2' e2 k2
          | _ -> ())
       | TSwitch w c default cases ->
         eval_mono e2' e2 (TInt w) c;
         (match eval_operand e2' (TInt w) c with
          | Ok (VInt (Some x)) ->
            let target = (match assoc x cases with | Some l -> l | None -> default) in
            run_from_mono f m orc fuel (Some cur) target e2' e2 k2
          | _ -> ()))
    | _ -> ()
#pop-options

(* ---- outcomes that some amount of fuel reaches ---- *)

let finished (o:outcome) : bool = o <> Timeout && o <> Stuck

let reaches (f:func) (m:memory) (orc:oracle) (args:list value) (o:outcome) : prop =
  exists (fuel:nat). run f m orc fuel args == o

(* Two finished outcomes of the same run are the same outcome, and one amount
   of fuel reaches both. *)
let reach_same (f:func) (m:memory) (orc:oracle) (args:list value) (fuel1 fuel2:nat)
  : Lemma (requires run f m orc fuel1 args <> Timeout /\ run f m orc fuel2 args <> Timeout)
          (ensures run f m orc fuel1 args == run f m orc fuel2 args) =
  if fuel1 <= fuel2
  then run_from_le f m orc fuel1 fuel2 None 0 (bind_args 0 args) 0
  else run_from_le f m orc fuel2 fuel1 None 0 (bind_args 0 args) 0
