(* Untrusted glue around the verified span checker: writes one CNF per
   obligation, runs the SAT solver on each, parses the LRAT proofs and hands
   them to Kern.check. Only the answer of Kern.check (extracted from
   PEquiv.Verdict.Span.check_span) is trusted. A satisfiable obligation is not
   a counterexample: the invariant of a cut may just be too weak. *)
let now = Unix.gettimeofday

let mk_step id lits hints = { Kern.id; lits; hints }

let parse_lrat path =
  let (steps, n, kept) = Lrat_trim.read_steps mk_step path in
  Printf.printf "  proof: %d steps, %d kept\n%!" n kept;
  steps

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

(* For a satisfiable obligation, the buffer size, the live slots and the
   window bytes of the assignment (PEquiv.Span.Asg: size at 0..63, slot s bit
   j at 64+65s+j with bit 64 the poison flag, window byte b bit j at
   64+65l+8b+j for l slots). *)
let describe truth (inputs : (Z.t * Z.t) list) (slots, width) =
  let bits = Hashtbl.create 1024 in
  List.iter (fun (gate, var) ->
      Hashtbl.replace bits (Z.to_int var) (Hashtbl.mem truth (Z.to_int gate))) inputs;
  let bit v = match Hashtbl.find_opt bits v with Some b -> b | None -> false in
  let word base width =
    let r = ref Z.zero in
    for j = width - 1 downto 0 do r := Z.add (Z.shift_left !r 1) (if bit (base + j) then Z.one else Z.zero) done; !r in
  Printf.printf "  N = %s\n" (Z.to_string (word 0 64));
  for s = 0 to slots - 1 do
    let base = 64 + 65 * s in
    Printf.printf "  slot %d = %s%s\n" s (Z.to_string (word base 64)) (if bit (base + 64) then " (poison)" else "")
  done;
  if width > 0 then begin
    let base = 64 + 65 * slots in
    Printf.printf "  window =";
    for b = 0 to width - 1 do Printf.printf " %02x" (Z.to_int (word (base + 8 * b) 8)) done;
    print_newline ()
  end

let () =
  if Array.length Sys.argv <> 6 then (prerr_endline "usage: span-checker DIR SOLVER A.tokens B.tokens CERT.fst"; exit 4);
  let dir = Sys.argv.(1) and solver = Sys.argv.(2) in
  let (ta, tb, tc) = try (Lrat_trim.read_tokens Sys.argv.(3), Lrat_trim.read_tokens Sys.argv.(4), Cert_parse.parse_file Sys.argv.(5))
    with Failure msg -> Printf.printf "verdict: Refused (%s)\n" msg; exit 3 in
  if not (Kern.decodes ta tb tc) then (print_endline "verdict: Refused (tokens or certificate do not decode)"; exit 3);
  let probs = match Kern.problems ta tb tc with
    | None -> print_endline "verdict: Refused (outside the checked span fragment)"; exit 3
    | Some ps -> ps in
  let shapes = List.map (fun (l, w) -> (Z.to_int l, Z.to_int w)) (Kern.shape tc) in
  let name i = if i = 0 then "entry" else Printf.sprintf "cut %d" (i - 1) in
  let results = List.mapi (fun i p ->
      match p with
      | None -> `Refused
      | Some (f, inputs) ->
        let cnf = Filename.concat dir (Printf.sprintf "obl%d.cnf" i) in
        let proof = Filename.concat dir (Printf.sprintf "obl%d.lrat" i) in
        let log = Filename.concat dir (Printf.sprintf "obl%d.log" i) in
        let t0 = now () in
        let (nvars, nclauses) = Lrat_trim.write_dimacs cnf f in
        let t1 = now () in
        match Lrat_trim.empty_clause_step f with
        | Some (id, hint) ->
          Printf.printf "%s: %d vars, %d clauses (build %.2fs); one is empty, so no solver run\n%!"
            (name i) nvars nclauses (t1 -. t0);
          `Proof [{ Kern.id = Z.of_int id; lits = []; hints = [Z.of_int hint] }]
        | None ->
        let rc = Sys.command (Printf.sprintf "%s -q --lrat %s %s > %s 2>&1" solver
                                (Filename.quote cnf) (Filename.quote proof) (Filename.quote log)) in
        Printf.printf "%s: %d vars, %d clauses (build %.2fs); solver exit %d (%.2fs)\n%!"
          (name i) nvars nclauses (t1 -. t0) rc (now () -. t1);
        if rc = 20 then `Proof (parse_lrat proof)
        else if rc = 10 then (describe (parse_model log) inputs (List.nth shapes i); `Sat)
        else `Failed) probs in
  let first_bad pred = let rec go i = function [] -> None | r :: tl -> if pred r then Some i else go (i + 1) tl in go 0 results in
  (match first_bad (fun r -> r = `Refused) with
   | Some i -> Printf.printf "verdict: Refused (the %s obligation could not be built)\n" (name i); exit 3
   | None -> ());
  (match first_bad (fun r -> r = `Sat) with
   | Some i -> Printf.printf "verdict: Unknown (the %s obligation is satisfiable: an invariant is too weak or the functions differ)\n" (name i); exit 2
   | None -> ());
  (match first_bad (fun r -> r = `Failed) with
   | Some i -> Printf.printf "verdict: Unknown (the solver failed on the %s obligation)\n" (name i); exit 2
   | None -> ());
  let proofs = List.map (function `Proof p -> p | _ -> []) results in
  let t = now () in
  let ok = Kern.check ta tb tc proofs in
  Printf.printf "proofs: %d obligations, %d steps (check %.2fs)\n" (List.length proofs)
    (List.fold_left (fun a p -> a + List.length p) 0 proofs) (now () -. t);
  if ok then (print_endline "verdict: Equal (checked, every length)"; exit 0)
  else (print_endline "verdict: Unknown (a proof was rejected)"; exit 2)
