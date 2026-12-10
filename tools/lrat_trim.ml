(* Reading LRAT proofs for the drivers (untrusted).

   A proof line is "id lits 0 hints 0"; deletion lines ("id d ...") are
   dropped. [read] keeps only the steps that the first empty clause depends
   on, walking the hints backwards from it. What remains is still a proof in
   the original order, and the verified checker accepts or rejects it on its
   own, so the trimming is outside the trusted base. A solver proof often has
   most of its steps unused (cadical on the 16-byte loop of
   span_is_pure_ascii: 1,090,834 steps, 311,839 needed). *)

type row = { id : int; lits : int array; hints : int array }

let ints toks =
  let rec split acc = function
    | "0" :: tl -> (Array.of_list (List.rev acc), tl)
    | x :: tl -> split (int_of_string x :: acc) tl
    | [] -> (Array.of_list (List.rev acc), []) in
  split [] toks

let read_rows path =
  let ic = open_in path in
  let rows = ref [] in
  (try
     while true do
       let toks = List.filter (fun s -> s <> "") (String.split_on_char ' ' (input_line ic)) in
       match toks with
       | _ :: "d" :: _ | [] -> ()
       | id :: rest ->
         let (lits, rest) = ints rest in
         let (hints, _) = ints rest in
         rows := { id = int_of_string id; lits; hints } :: !rows
     done
   with End_of_file -> close_in ic);
  Array.of_list (List.rev !rows)

(* The kept steps in order, the number of steps read and the number kept. *)
let read path : row list * int * int =
  let rows = read_rows path in
  let n = Array.length rows in
  let rec first_empty i = if i >= n then n - 1 else if rows.(i).lits = [||] then i else first_empty (i + 1) in
  let last = first_empty 0 in
  let index = Hashtbl.create (2 * n + 1) in
  Array.iteri (fun i r -> Hashtbl.replace index r.id i) rows;
  let keep = Array.make n false in
  if last >= 0 then keep.(last) <- true;
  for i = last downto 0 do
    if keep.(i) then
      Array.iter (fun h -> match Hashtbl.find_opt index h with
                           | Some j when j < i -> keep.(j) <- true
                           | _ -> ()) rows.(i).hints
  done;
  let out = ref [] and kept = ref 0 in
  for i = last downto 0 do
    if keep.(i) then (incr kept; out := rows.(i) :: !out)
  done;
  (!out, n, !kept)

let z_list a = Array.to_list (Array.map Z.of_int a)

(* A formula that contains the empty clause is refuted by one step that cites it.
   Solvers print no proof steps for such a formula, so the drivers write this step
   themselves; the checker verifies it like any other. Clause ids start at 1, as in
   the checker's load. Returns (id of the step, id of the empty clause). *)
let empty_clause_step (f : 'a list list) : (int * int) option =
  let rec go i = function
    | [] -> None
    | [] :: _ -> Some (List.length f + 1, i)
    | _ :: tl -> go (i + 1) tl in
  go 1 f
