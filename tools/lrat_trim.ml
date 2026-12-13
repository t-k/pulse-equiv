(* Reading and trimming LRAT proofs (binary and ASCII) plus fast I/O helpers
   for the untrusted drivers.

   In binary LRAT (CaDiCaL default without --no-binary):
     - 'a' (0x61) id_uleb lits_uleb... 0x00 hints_uleb... 0x00
     - 'd' (0x64) id_uleb... 0x00
     where integers are 7-bit unsigned LEB128 of (2 * |x| + [x < 0]).
     Notice that a literal's LEB128 value is already PEquiv.Lrat's pre-encoded
     U32 representation (2 * v for +v, 2 * v + 1 for -v).
   In ASCII LRAT (fallback for text solvers and fake-solver-unsat.sh):
     - "id lits... 0 hints... 0" or "id d ... 0"

   Only steps reachable from the first empty clause via hints are kept. All
   malformed or truncated inputs fail closed by returning ([], 0, 0), which the
   verified checker rejects. *)

(* Growable flat int buffer (CSR storage for literals and hints). *)
type ibuf = { mutable data : int array; mutable len : int }

let ibuf_create cap = { data = Array.make (max 16 cap) 0; len = 0 }

let ibuf_push b x =
  let n = b.len in
  if n = Array.length b.data then begin
    let next = Array.make (n * 2) 0 in
    Array.blit b.data 0 next 0 n;
    b.data <- next
  end;
  Array.unsafe_set b.data n x;
  b.len <- n + 1

let read_file_bytes path =
  let ic = open_in_bin path in
  let len = in_channel_length ic in
  let s = really_input_string ic len in
  close_in ic;
  s

let max_u32 = 0xffffffff

(* Unsigned LEB128 from string s at !pos. Raises Exit on EOF or overflow. *)
let read_uleb s len pos =
  let rec go acc shift =
    if !pos >= len || shift > 56 then raise Exit;
    let b = Char.code (String.unsafe_get s !pos) in
    incr pos;
    let acc = acc lor ((b land 0x7f) lsl shift) in
    if b land 0x80 = 0 then acc else go acc (shift + 7)
  in
  go 0 0

let parse_binary s row_id lits_buf lits_off hints_buf hints_off =
  let len = String.length s in
  let pos = ref 0 in
  let max_id = ref 0 in
  let first_empty = ref (-1) in
  let rec loop () =
    if !pos < len then begin
      let tag = String.unsafe_get s !pos in
      incr pos;
      if tag = 'd' then begin
        while read_uleb s len pos <> 0 do () done;
        loop ()
      end else if tag = 'a' then begin
        let raw_id = read_uleb s len pos in
        if raw_id = 0 || (raw_id land 1) <> 0 then raise Exit;
        let id = raw_id lsr 1 in
        if id > max_u32 then raise Exit;
        if id > !max_id then max_id := id;
        let ridx = row_id.len in
        ibuf_push row_id id;
        ibuf_push lits_off lits_buf.len;
        let l0 = lits_buf.len in
        let rec rd_lits () =
          let l = read_uleb s len pos in
          if l <> 0 then begin
            if l < 2 then raise Exit;
            let v = l lsr 1 in
            let lit = if (l land 1) = 0 then v else - v in
            ibuf_push lits_buf lit;
            rd_lits ()
          end
        in
        rd_lits ();
        if lits_buf.len = l0 && !first_empty < 0 then first_empty := ridx;
        ibuf_push hints_off hints_buf.len;
        let rec rd_hints () =
          let h = read_uleb s len pos in
          if h <> 0 then begin
            if (h land 1) <> 0 then
              (* Negative hint (RAT step): record sentinel -1; rejected only if kept. *)
              ibuf_push hints_buf (-1)
            else begin
              let hid = h lsr 1 in
              if hid = 0 || hid > max_u32 then raise Exit;
              ibuf_push hints_buf hid
            end;
            rd_hints ()
          end
        in
        rd_hints ();
        loop ()
      end else if tag = ' ' || tag = '\n' || tag = '\r' || tag = '\t' then
        loop ()
      else
        raise Exit
    end
  in
  loop ();
  ibuf_push lits_off lits_buf.len;
  ibuf_push hints_off hints_buf.len;
  (!max_id, !first_empty)

let parse_ascii s row_id lits_buf lits_off hints_buf hints_off =
  let len = String.length s in
  let pos = ref 0 in
  let max_id = ref 0 in
  let first_empty = ref (-1) in
  let skip_hws () =
    while !pos < len && (let c = String.unsafe_get s !pos in c = ' ' || c = '\t' || c = '\r') do
      incr pos
    done
  in
  let skip_line () =
    while !pos < len && String.unsafe_get s !pos <> '\n' do incr pos done;
    if !pos < len then incr pos
  in
  let read_int () =
    skip_hws ();
    if !pos >= len then raise Exit;
    let neg =
      if String.unsafe_get s !pos = '-' then (incr pos; true) else false
    in
    if !pos >= len then raise Exit;
    let c0 = String.unsafe_get s !pos in
    if c0 < '0' || c0 > '9' then raise Exit;
    let acc = ref 0 in
    while !pos < len && (let c = String.unsafe_get s !pos in c >= '0' && c <= '9') do
      acc := !acc * 10 + (Char.code (String.unsafe_get s !pos) - 48);
      if !acc > max_u32 then raise Exit;
      incr pos
    done;
    if neg then - !acc else !acc
  in
  while !pos < len do
    skip_hws ();
    if !pos < len then begin
      let c = String.unsafe_get s !pos in
      if c = '\n' then incr pos
      else begin
        let id = read_int () in
        skip_hws ();
        if !pos < len && String.unsafe_get s !pos = 'd' then
          skip_line ()
        else begin
          if id <= 0 || id > max_u32 then raise Exit;
          if id > !max_id then max_id := id;
          let ridx = row_id.len in
          ibuf_push row_id id;
          ibuf_push lits_off lits_buf.len;
          let l0 = lits_buf.len in
          let rec rd_lits () =
            let x = read_int () in
            if x <> 0 then begin
              ibuf_push lits_buf x;
              rd_lits ()
            end
          in
          rd_lits ();
          if lits_buf.len = l0 && !first_empty < 0 then first_empty := ridx;
          ibuf_push hints_off hints_buf.len;
          let rec rd_hints () =
            let h = read_int () in
            if h <> 0 then begin
              if h < 0 then ibuf_push hints_buf (-1)
              else if h > max_u32 then raise Exit
              else ibuf_push hints_buf h;
              rd_hints ()
            end
          in
          rd_hints ();
          skip_hws ();
          if !pos < len && String.unsafe_get s !pos <> '\n' then raise Exit;
          if !pos < len then incr pos
        end
      end
    end
  done;
  ibuf_push lits_off lits_buf.len;
  ibuf_push hints_off hints_buf.len;
  (!max_id, !first_empty)

let slice_to_z_list (arr : int array) lo hi : Z.t list =
  let rec go i acc =
    if i < lo then acc
    else go (i - 1) (Z.of_int (Array.unsafe_get arr i) :: acc)
  in
  go (hi - 1) []

(* Read, trim to steps needed by the first empty clause, and build Z.t steps.
   Returns (kept_steps, total_steps_read, kept_count). *)
let read_steps (mk : Z.t -> Z.t list -> Z.t list -> 'a) (path : string) : 'a list * int * int =
  let s = try read_file_bytes path with Sys_error _ -> "" in
  let len = String.length s in
  let p = ref 0 in
  while !p < len && (let c = String.unsafe_get s !p in c = ' ' || c = '\n' || c = '\r' || c = '\t') do
    incr p
  done;
  if !p >= len then ([], 0, 0)
  else begin
    let est_rows = max 64 (len / 16) in
    let row_id = ibuf_create est_rows in
    let lits_buf = ibuf_create (est_rows * 4) in
    let lits_off = ibuf_create (est_rows + 1) in
    let hints_buf = ibuf_create (est_rows * 4) in
    let hints_off = ibuf_create (est_rows + 1) in
    let c0 = String.unsafe_get s !p in
    let parsed =
      try
        if c0 = 'a' || c0 = 'd' then
          Some (parse_binary s row_id lits_buf lits_off hints_buf hints_off)
        else if c0 >= '0' && c0 <= '9' then
          Some (parse_ascii s row_id lits_buf lits_off hints_buf hints_off)
        else None
      with Exit -> None
    in
    match parsed with
    | None -> ([], 0, 0)
    | Some (max_id, first_empty) ->
      let n = row_id.len in
      if n = 0 then ([], 0, 0)
      else begin
        let last = if first_empty >= 0 then first_empty else n - 1 in
        let ids = row_id.data in
        let ho = hints_off.data and hb = hints_buf.data in
        let lo = lits_off.data and lb = lits_buf.data in
        let keep = Bytes.make n '\000' in
        Bytes.unsafe_set keep last '\001';
        let bad_kept = ref false in
        if max_id <= 16_777_216 then begin
          let idx = Array.make (max_id + 1) (-1) in
          for i = 0 to last do
            Array.unsafe_set idx (Array.unsafe_get ids i) i
          done;
          for i = last downto 0 do
            if Bytes.unsafe_get keep i <> '\000' then
              for k = Array.unsafe_get ho i to Array.unsafe_get ho (i + 1) - 1 do
                let h = Array.unsafe_get hb k in
                if h < 0 then bad_kept := true
                else if h <= max_id then begin
                  let j = Array.unsafe_get idx h in
                  if j >= 0 && j < i then Bytes.unsafe_set keep j '\001'
                end
              done
          done
        end else begin
          let idx = Hashtbl.create (2 * (last + 1) + 1) in
          for i = 0 to last do
            Hashtbl.replace idx (Array.unsafe_get ids i) i
          done;
          for i = last downto 0 do
            if Bytes.unsafe_get keep i <> '\000' then
              for k = Array.unsafe_get ho i to Array.unsafe_get ho (i + 1) - 1 do
                let h = Array.unsafe_get hb k in
                if h < 0 then bad_kept := true
                else match Hashtbl.find_opt idx h with
                | Some j when j < i -> Bytes.unsafe_set keep j '\001'
                | _ -> ()
              done
          done
        end;
        if !bad_kept then ([], n, 0)
        else begin
          let out = ref [] and kept = ref 0 in
          for i = last downto 0 do
            if Bytes.unsafe_get keep i <> '\000' then begin
              incr kept;
              let st =
                mk (Z.of_int (Array.unsafe_get ids i))
                   (slice_to_z_list lb (Array.unsafe_get lo i) (Array.unsafe_get lo (i + 1)))
                   (slice_to_z_list hb (Array.unsafe_get ho i) (Array.unsafe_get ho (i + 1)))
              in
              out := st :: !out
            end
          done;
          (!out, n, !kept)
        end
      end
  end

(* Buffered DIMACS writer: computes nvars and nclauses in one pass, writes in 64KB chunks. *)
let write_dimacs path (f : Z.t list list) =
  let nvars = ref 0 and nclauses = ref 0 in
  List.iter (fun cl ->
    incr nclauses;
    List.iter (fun l ->
      let v = abs (Z.to_int l) in
      if v > !nvars then nvars := v) cl) f;
  let oc = open_out_bin path in
  let buf = Buffer.create 65536 in
  Printf.bprintf buf "p cnf %d %d\n" !nvars !nclauses;
  List.iter (fun cl ->
    List.iter (fun l ->
      Buffer.add_string buf (string_of_int (Z.to_int l));
      Buffer.add_char buf ' ') cl;
    Buffer.add_string buf "0\n";
    if Buffer.length buf >= 60000 then (Buffer.output_buffer oc buf; Buffer.clear buf)) f;
  if Buffer.length buf > 0 then Buffer.output_buffer oc buf;
  close_out oc;
  (!nvars, !nclauses)

(* Strict byte-scanning token reader: decimal digits, spaces and newlines only. *)
let max_list_bytes = 64 * 1024 * 1024

let read_tokens path =
  let ic = open_in_bin path in
  let len = in_channel_length ic in
  if len > max_list_bytes then (close_in ic; failwith (path ^ ": the number list is too long"));
  let text = really_input_string ic len in
  close_in ic;
  let acc = ref [] in
  let i = ref 0 in
  while !i < len do
    let c = String.unsafe_get text !i in
    if c = ' ' || c = '\n' then incr i
    else if c >= '0' && c <= '9' then begin
      let start = !i in
      while !i < len && (let ch = String.unsafe_get text !i in ch >= '0' && ch <= '9') do
        incr i
      done;
      let dlen = !i - start in
      let z =
        if dlen <= 18 then begin
          let v = ref 0 in
          for k = start to !i - 1 do
            v := !v * 10 + (Char.code (String.unsafe_get text k) - 48)
          done;
          Z.of_int !v
        end else
          Z.of_string (String.sub text start dlen)
      in
      acc := z :: !acc
    end else
      failwith (path ^ ": the number list has a character other than a digit, space or newline")
  done;
  List.rev !acc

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
