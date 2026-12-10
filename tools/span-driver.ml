(* Untrusted glue around the verified span checker: writes one CNF per
   obligation, runs the SAT solver on each, parses the LRAT proofs and hands
   them to Kern.check. Only the answer of Kern.check (extracted from
   PEquiv.Verdict.Span.check_span) is trusted. A satisfiable obligation is not
   a counterexample: the invariant of a cut may just be too weak. *)
let now = Unix.gettimeofday

let write_dimacs path (f : Z.t list list) =
  let oc = open_out path in
  let nvars = List.fold_left (List.fold_left (fun m l -> max m (abs (Z.to_int l)))) 0 f in
  Printf.fprintf oc "p cnf %d %d\n" nvars (List.length f);
  List.iter (fun cl -> List.iter (fun l -> output_string oc (Z.to_string l); output_char oc ' ') cl;
                       output_string oc "0\n") f;
  close_out oc;
  (nvars, List.length f)

(* Reads an LRAT proof and keeps only the steps the empty clause depends on,
   walking the hints backwards from it. The result is still a proof in the
   same order; the verified checker accepts or rejects it on its own, so the
   trimming is not trusted. *)
let parse_lrat path =
  let ic = open_in path in
  let rows = ref [] in
  let ints toks =
    let rec split acc = function
      | "0" :: tl -> (Array.of_list (List.rev acc), tl)
      | x :: tl -> split (int_of_string x :: acc) tl
      | [] -> (Array.of_list (List.rev acc), []) in
    split [] toks in
  (try
     while true do
       let toks = List.filter (fun s -> s <> "") (String.split_on_char ' ' (input_line ic)) in
       match toks with
       | _ :: "d" :: _ | [] -> ()
       | id :: rest ->
         let (lits, rest) = ints rest in
         let (hints, _) = ints rest in
         rows := (int_of_string id, lits, hints) :: !rows
     done
   with End_of_file -> close_in ic);
  let rows = Array.of_list (List.rev !rows) in
  let n = Array.length rows in
  let last = let rec go i = if i >= n then n - 1 else (let (_, l, _) = rows.(i) in if l = [||] then i else go (i + 1)) in go 0 in
  let index = Hashtbl.create (2 * n + 1) in
  Array.iteri (fun i (id, _, _) -> Hashtbl.replace index id i) rows;
  let keep = Array.make n false in
  if last >= 0 then keep.(last) <- true;
  for i = last downto 0 do
    if keep.(i) then
      let (_, _, hints) = rows.(i) in
      Array.iter (fun h -> match Hashtbl.find_opt index h with
                           | Some j when j < i -> keep.(j) <- true
                           | _ -> ()) hints
  done;
  let z a = Array.to_list (Array.map Z.of_int a) in
  let out = ref [] and kept = ref 0 in
  for i = last downto 0 do
    if keep.(i) then begin
      let (id, lits, hints) = rows.(i) in
      incr kept;
      out := { Kern.id = Z.of_int id; lits = z lits; hints = z hints } :: !out
    end
  done;
  Printf.printf "  proof: %d steps, %d kept\n%!" n !kept;
  !out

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

(* For a satisfiable obligation, the buffer size and the live slots of the
   assignment (PEquiv.Span.Asg: size at 0..63, slot s bit j at 64+65s+j). *)
let describe truth (inputs : (Z.t * Z.t) list) =
  let bits = Hashtbl.create 1024 in
  List.iter (fun (gate, var) ->
      Hashtbl.replace bits (Z.to_int var) (Hashtbl.mem truth (Z.to_int gate))) inputs;
  let bit v = match Hashtbl.find_opt bits v with Some b -> b | None -> false in
  let word base width =
    let r = ref Z.zero in
    for j = width - 1 downto 0 do r := Z.add (Z.shift_left !r 1) (if bit (base + j) then Z.one else Z.zero) done; !r in
  Printf.printf "  N = %s\n" (Z.to_string (word 0 64));
  let s = ref 0 in
  while Hashtbl.mem bits (64 + 65 * !s) do
    let base = 64 + 65 * !s in
    Printf.printf "  slot %d = %s%s\n" !s (Z.to_string (word base 64)) (if bit (base + 64) then " (poison)" else "");
    incr s
  done

let () =
  let dir = Sys.argv.(1) and solver = Sys.argv.(2) in
  let probs = Kern.problems () in
  let name i = if i = 0 then "entry" else Printf.sprintf "cut %d" (i - 1) in
  let results = List.mapi (fun i p ->
      match p with
      | None -> `Refused
      | Some (f, inputs) ->
        let cnf = Filename.concat dir (Printf.sprintf "obl%d.cnf" i) in
        let proof = Filename.concat dir (Printf.sprintf "obl%d.lrat" i) in
        let log = Filename.concat dir (Printf.sprintf "obl%d.log" i) in
        let t0 = now () in
        let (nvars, nclauses) = write_dimacs cnf f in
        let t1 = now () in
        let rc = Sys.command (Printf.sprintf "%s -q --lrat --no-binary %s %s > %s 2>&1" solver
                                (Filename.quote cnf) (Filename.quote proof) (Filename.quote log)) in
        Printf.printf "%s: %d vars, %d clauses (build %.2fs); solver exit %d (%.2fs)\n%!"
          (name i) nvars nclauses (t1 -. t0) rc (now () -. t1);
        if rc = 20 then `Proof (parse_lrat proof)
        else if rc = 10 then (describe (parse_model log) inputs; `Sat)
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
  let ok = Kern.check proofs in
  Printf.printf "proofs: %d obligations, %d steps (check %.2fs)\n" (List.length proofs)
    (List.fold_left (fun a p -> a + List.length p) 0 proofs) (now () -. t);
  if ok then (print_endline "verdict: Equal (checked, every length)"; exit 0)
  else (print_endline "verdict: Unknown (a proof was rejected)"; exit 2)
