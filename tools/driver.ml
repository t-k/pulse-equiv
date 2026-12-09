(* Untrusted glue around the verified checker: writes the clauses, runs the
   SAT solver, parses its LRAT proof and hands it to Kern.check. Only the
   answer of Kern.check (extracted from PEquiv.Verdict.check) is trusted. *)
let now = Unix.gettimeofday

let write_dimacs path (f : Z.t list list) =
  let oc = open_out path in
  let nvars = List.fold_left (List.fold_left (fun m l -> max m (abs (Z.to_int l)))) 0 f in
  Printf.fprintf oc "p cnf %d %d\n" nvars (List.length f);
  List.iter (fun cl -> List.iter (fun l -> output_string oc (Z.to_string l); output_char oc ' ') cl;
                       output_string oc "0\n") f;
  close_out oc;
  (nvars, List.length f)

(* "id lits 0 hints 0"; deletion lines ("id d ...") are dropped. *)
let parse_lrat path =
  let ic = open_in path in
  let steps = ref [] in
  (try
     while true do
       let toks = List.filter (fun s -> s <> "") (String.split_on_char ' ' (input_line ic)) in
       match toks with
       | _ :: "d" :: _ | [] -> ()
       | id :: rest ->
         let rec split acc = function
           | "0" :: tl -> (List.rev acc, tl)
           | x :: tl -> split (Z.of_string x :: acc) tl
           | [] -> (List.rev acc, []) in
         let (lits, rest) = split [] rest in
         let (hints, _) = split [] rest in
         steps := { Kern.id = Z.of_string id; lits; hints } :: !steps
     done
   with End_of_file -> close_in ic);
  List.rev !steps

(* The solver's assignment ("v 1 -2 ... 0" lines), as the set of true variables. *)
let parse_model path =
  let ic = open_in path in
  let truth = Hashtbl.create 1024 in
  (try
     while true do
       match String.split_on_char ' ' (input_line ic) with
       | "v" :: lits -> List.iter (fun l -> match int_of_string_opt l with
                                            | Some x when x > 0 -> Hashtbl.replace truth x ()
                                            | _ -> ()) lits
       | _ -> ()
     done
   with End_of_file -> close_in ic);
  truth

(* Rebuild the concrete input from the assignment. The numbering of input
   variables is the one of PEquiv.Check: bit j of byte i is 8i+j, integer
   argument i starts at 8n+64i, freeze choice k of side s is at
   8n+64*nargs+2(64k+j)+s. Getting this wrong cannot produce a wrong verdict:
   the input is replayed through the semantics by Kern.refute. *)
let rec witness truth (inputs : (Z.t * Z.t) list) n (params : Kern.pEquiv_IR_ty list) =
  let bits = Hashtbl.create 1024 in
  List.iter (fun (gate, var) ->
      let var = Z.to_int var in
      if not (Hashtbl.mem bits var) then Hashtbl.replace bits var (Hashtbl.mem truth (Z.to_int gate))) inputs;
  let bit v = match Hashtbl.find_opt bits v with Some b -> b | None -> false in
  let word base width =
    let r = ref Z.zero in
    for j = width - 1 downto 0 do r := Z.add (Z.shift_left !r 1) (if bit (base + j) then Z.one else Z.zero) done; !r in
  let mem = List.init n (fun i -> word (8 * i) 8) in
  let nargs = List.length params in
  let args = List.mapi (fun i t -> match t with
      | Kern.PEquiv_IR_TInt w -> Kern.PEquiv_Sem_VInt (Some (word (8 * n + 64 * i) (Z.to_int w)))
      | _ -> Kern.PEquiv_Sem_VPtr (Some Z.zero)) params in
  let base = 8 * n + 64 * nargs in
  let top = Hashtbl.fold (fun v _ m -> max v m) bits 0 in
  let choices = if top < base then 0 else (top - base) / 128 + 1 in
  let orc side = List.init choices (fun k -> word_side bits base side k) in
  (mem, args, orc 0, orc 1)
and word_side bits base side k =
  let r = ref Z.zero in
  for j = 63 downto 0 do
    let b = match Hashtbl.find_opt bits (base + 2 * (64 * k + j) + side) with Some b -> b | None -> false in
    r := Z.add (Z.shift_left !r 1) (if b then Z.one else Z.zero)
  done; !r

let () =
  let dir = Sys.argv.(1) and solver = Sys.argv.(2) in
  let t0 = now () in
  match Kern.problem () with
  | None -> print_endline "verdict: Refused (outside the checked fragment)"; exit 3
  | Some (f, inputs) ->
    let cnf = Filename.concat dir "problem.cnf" and proof = Filename.concat dir "proof.lrat" in
    let (nvars, nclauses) = write_dimacs cnf f in
    let t1 = now () in
    let rc = Sys.command (Printf.sprintf "%s -q --lrat --no-binary %s %s > %s 2>&1" solver
                            (Filename.quote cnf) (Filename.quote proof)
                            (Filename.quote (Filename.concat dir "solver.log"))) in
    let t2 = now () in
    Printf.printf "clauses: %d vars, %d clauses (build %.2fs); solver exit %d (%.2fs)\n%!" nvars nclauses (t1 -. t0) rc (t2 -. t1);
    if rc = 10 then begin
      let (mem, args, oa, ob) = witness (parse_model (Filename.concat dir "solver.log")) inputs (Z.to_int Kern.bytes) (Kern.params ()) in
      if Kern.refute mem args oa ob then begin
        Printf.printf "witness: bytes [%s]\n" (String.concat " " (List.map Z.to_string mem));
        print_endline "verdict: NotEqual (replayed)"; exit 1
      end else (print_endline "verdict: Unknown (the solver's assignment did not replay)"; exit 2)
    end
    else if rc <> 20 then (print_endline "verdict: Unknown (solver failed)"; exit 2)
    else begin
      let steps = parse_lrat proof in
      let t3 = now () in
      let ok = Kern.check steps in
      Printf.printf "proof: %d steps (parse %.2fs, check %.2fs)\n" (List.length steps) (t3 -. t2) (now () -. t3);
      if ok then (print_endline "verdict: Equal (checked)"; exit 0)
      else (print_endline "verdict: Unknown (the proof was rejected)"; exit 2)
    end
