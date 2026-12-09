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

let () =
  let dir = Sys.argv.(1) and solver = Sys.argv.(2) in
  let t0 = now () in
  match Kern.problem () with
  | None -> print_endline "verdict: Refused (outside the checked fragment)"; exit 3
  | Some f ->
    let cnf = Filename.concat dir "problem.cnf" and proof = Filename.concat dir "proof.lrat" in
    let (nvars, nclauses) = write_dimacs cnf f in
    let t1 = now () in
    let rc = Sys.command (Printf.sprintf "%s -q --lrat --no-binary %s %s > %s 2>&1" solver
                            (Filename.quote cnf) (Filename.quote proof)
                            (Filename.quote (Filename.concat dir "solver.log"))) in
    let t2 = now () in
    Printf.printf "clauses: %d vars, %d clauses (build %.2fs); solver exit %d (%.2fs)\n%!" nvars nclauses (t1 -. t0) rc (t2 -. t1);
    if rc = 10 then (print_endline "verdict: NotProved (the solver found an assignment)"; exit 1)
    else if rc <> 20 then (print_endline "verdict: Unknown (solver failed)"; exit 2)
    else begin
      let steps = parse_lrat proof in
      let t3 = now () in
      let ok = Kern.check steps in
      Printf.printf "proof: %d steps (parse %.2fs, check %.2fs)\n" (List.length steps) (t3 -. t2) (now () -. t3);
      if ok then (print_endline "verdict: Equal (checked)"; exit 0)
      else (print_endline "verdict: Unknown (the proof was rejected)"; exit 2)
    end
