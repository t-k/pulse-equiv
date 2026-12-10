(* Untrusted glue around the verified checker: reads the two functions' number
   lists, writes the clauses, runs the SAT solver, parses its LRAT proof and
   hands it to Kern.check. Only the answer of Kern.check (extracted from
   PEquiv.Verdict.Tokens.check) is trusted; it is about the functions that
   PEquiv.Decode reads from the same lists.

   usage: checker DIR SOLVER BYTES FUEL A.tokens B.tokens *)
let now = Unix.gettimeofday

let write_dimacs path (f : Z.t list list) =
  let oc = open_out path in
  let nvars = List.fold_left (List.fold_left (fun m l -> max m (abs (Z.to_int l)))) 0 f in
  Printf.fprintf oc "p cnf %d %d\n" nvars (List.length f);
  List.iter (fun cl -> List.iter (fun l -> output_string oc (Z.to_string l); output_char oc ' ') cl;
                       output_string oc "0\n") f;
  close_out oc;
  (nvars, List.length f)

(* The proof, trimmed to the steps the empty clause needs (Lrat_trim). *)
let parse_lrat path =
  let (rows, _, _) = Lrat_trim.read path in
  List.map (fun (r : Lrat_trim.row) -> { Kern.id = Z.of_int r.id; lits = Lrat_trim.z_list r.lits; hints = Lrat_trim.z_list r.hints }) rows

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

(* Input bits whose gate the solver's model does not mention: they are read as 0, so a model that
   leaves them out gives a witness that may not replay. *)
let unassigned_inputs path (inputs : (Z.t * Z.t) list) =
  let ic = open_in path in
  let seen = Hashtbl.create 1024 in
  (try
     while true do
       match String.split_on_char ' ' (input_line ic) with
       | "v" :: lits -> List.iter (fun l -> match int_of_string_opt l with
                                            | Some x when x <> 0 -> Hashtbl.replace seen (abs x) ()
                                            | _ -> ()) lits
       | _ -> ()
     done
   with End_of_file -> close_in ic);
  List.length (List.filter (fun (gate, _) -> not (Hashtbl.mem seen (Z.to_int gate))) inputs)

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

(* A number list as `pequiv tokens` writes it: decimal numbers separated by spaces and newlines,
   and nothing else. Anything else is refused here rather than read loosely. *)
let max_list_bytes = 64 * 1024 * 1024

let read_tokens path =
  let ic = open_in_bin path in
  let len = in_channel_length ic in
  if len > max_list_bytes then (close_in ic; failwith (path ^ ": the number list is too long"));
  let text = really_input_string ic len in
  close_in ic;
  String.iter (fun c -> match c with
      | '0' .. '9' | ' ' | '\n' -> ()
      | _ -> failwith (path ^ ": the number list has a character other than a digit, space or newline")) text;
  List.map Z.of_string (List.filter (fun w -> w <> "") (String.split_on_char ' ' (String.map (fun c -> if c = '\n' then ' ' else c) text)))

let nat_arg i =
  let a = Sys.argv.(i) in
  if a = "" || String.length a > 9 || not (String.for_all (fun c -> c >= '0' && c <= '9') a) then
    failwith ("argument " ^ string_of_int i ^ " must be a number");
  Z.of_string a

let () =
  if Array.length Sys.argv <> 7 then (prerr_endline "usage: checker DIR SOLVER BYTES FUEL A.tokens B.tokens"; exit 4);
  let dir = Sys.argv.(1) and solver = Sys.argv.(2) in
  let bytes = nat_arg 3 and fuel = nat_arg 4 in
  let (ta, tb) = try (read_tokens Sys.argv.(5), read_tokens Sys.argv.(6))
    with Failure msg -> Printf.printf "verdict: Refused (%s)\n" msg; exit 3 in
  if not (Kern.decodes ta tb) then (print_endline "verdict: Refused (a number list does not decode)"; exit 3);
  let t0 = now () in
  match Kern.problem bytes ta tb fuel with
  | None -> print_endline "verdict: Refused (outside the checked fragment)"; exit 3
  | Some (f, inputs) ->
    let cnf = Filename.concat dir "problem.cnf" and proof = Filename.concat dir "proof.lrat" in
    let (nvars, nclauses) = write_dimacs cnf f in
    let t1 = now () in
    let check_steps steps t2 =
      let t3 = now () in
      let ok = Kern.check bytes ta tb fuel steps in
      Printf.printf "proof: %d steps (parse %.2fs, check %.2fs)\n" (List.length steps) (t3 -. t2) (now () -. t3);
      if ok then (print_endline "verdict: Equal (checked)"; exit 0)
      else (print_endline "verdict: Unknown (the proof was rejected)"; exit 2) in
    match Lrat_trim.empty_clause_step f with
    | Some (id, hint) ->
      Printf.printf "clauses: %d vars, %d clauses (build %.2fs); one is empty, so no solver run\n%!" nvars nclauses (t1 -. t0);
      check_steps [{ Kern.id = Z.of_int id; lits = []; hints = [Z.of_int hint] }] t1
    | None ->
    let rc = Sys.command (Printf.sprintf "%s -q --lrat --no-binary %s %s > %s 2>&1" solver
                            (Filename.quote cnf) (Filename.quote proof)
                            (Filename.quote (Filename.concat dir "solver.log"))) in
    let t2 = now () in
    Printf.printf "clauses: %d vars, %d clauses (build %.2fs); solver exit %d (%.2fs)\n%!" nvars nclauses (t1 -. t0) rc (t2 -. t1);
    if rc = 10 then begin
      let log = Filename.concat dir "solver.log" in
      let missing = unassigned_inputs log inputs in
      if missing > 0 then Printf.printf "note: the solver's model leaves %d input bits unassigned; they are read as 0\n" missing;
      let (mem, args, oa, ob) = witness (parse_model log) inputs (Z.to_int bytes) (Kern.params ta) in
      if Kern.refute bytes ta tb fuel mem args oa ob then begin
        Printf.printf "witness: bytes [%s]\n" (String.concat " " (List.map Z.to_string mem));
        print_endline "verdict: NotEqual (replayed)"; exit 1
      end else if Kern.stuck bytes ta tb fuel mem args oa ob then
        (print_endline "verdict: Refused (outside the checked fragment on the solver's input)"; exit 3)
      else (print_endline "verdict: Unknown (the solver's assignment did not replay)"; exit 2)
    end
    else if rc <> 20 then (print_endline "verdict: Unknown (solver failed)"; exit 2)
    else check_steps (parse_lrat proof) t2
