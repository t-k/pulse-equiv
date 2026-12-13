(* Untrusted parser for span certificate .cert.fst files into the number list
   accepted by PEquiv.Decode.Span.cert_of_tokens. Because span soundness
   (PEquiv.Verdict.Span.Tokens.check_sound) does not depend on how the
   certificate was produced, any parse error can at worst cause a Refused or
   Unknown verdict, never an unsound Equal. *)

type tok =
  | Id of string
  | Num of Z.t
  | LParen | RParen | LBrack | RBrack | LBrace | RBrace
  | Semi | Colon | Comma | Eq
  | Eof

let tokenize (s : string) : tok array =
  let len = String.length s in
  let i = ref 0 in
  let acc = ref [] in
  let skip_comment () =
    let depth = ref 1 in
    while !i < len && !depth > 0 do
      if !i + 1 < len && s.[!i] = '(' && s.[!i + 1] = '*' then (incr depth; i := !i + 2)
      else if !i + 1 < len && s.[!i] = '*' && s.[!i + 1] = ')' then (decr depth; i := !i + 2)
      else incr i
    done
  in
  while !i < len do
    let c = s.[!i] in
    if c = ' ' || c = '\n' || c = '\r' || c = '\t' then incr i
    else if c = '(' && !i + 1 < len && s.[!i + 1] = '*' then (i := !i + 2; skip_comment ())
    else if c = '(' then (acc := LParen :: !acc; incr i)
    else if c = ')' then (acc := RParen :: !acc; incr i)
    else if c = '[' then (acc := LBrack :: !acc; incr i)
    else if c = ']' then (acc := RBrack :: !acc; incr i)
    else if c = '{' then (acc := LBrace :: !acc; incr i)
    else if c = '}' then (acc := RBrace :: !acc; incr i)
    else if c = ';' then (acc := Semi :: !acc; incr i)
    else if c = ':' then (acc := Colon :: !acc; incr i)
    else if c = ',' then (acc := Comma :: !acc; incr i)
    else if c = '=' then (acc := Eq :: !acc; incr i)
    else if c >= '0' && c <= '9' then begin
      let start = !i in
      while !i < len && s.[!i] >= '0' && s.[!i] <= '9' do incr i done;
      acc := Num (Z.of_string (String.sub s start (!i - start))) :: !acc
    end else if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_' then begin
      let start = !i in
      while !i < len && (let ch = s.[!i] in
        (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') ||
        (ch >= '0' && ch <= '9') || ch = '_' || ch = '.') do incr i done;
      acc := Id (String.sub s start (!i - start)) :: !acc
    end else
      failwith (Printf.sprintf "cert_parse: unexpected character '%c'" c)
  done;
  Array.of_list (List.rev (Eof :: !acc))

type flags_v = bool * bool * bool * bool * bool * bool
type ty_v = Z.t list
type cut_v = Z.t list

let z0 = Z.zero and z1 = Z.one and z2 = Z.of_int 2
let z_of_bool b = if b then z1 else z0

let binop_code = function
  | "Add" -> 0 | "Sub" -> 1 | "Mul" -> 2 | "And" -> 3 | "Or" -> 4 | "Xor" -> 5
  | "Shl" -> 6 | "LShr" -> 7 | "AShr" -> 8 | "UMax" -> 9 | "UMin" -> 10
  | "SMax" -> 11 | "SMin" -> 12 | "UAddSat" -> 13 | "USubSat" -> 14
  | "SAddSat" -> 15 | "SSubSat" -> 16
  | s -> failwith ("cert_parse: unknown binop " ^ s)

let pred_code = function
  | "Eq" -> 0 | "Ne" -> 1 | "Ugt" -> 2 | "Uge" -> 3 | "Ult" -> 4 | "Ule" -> 5
  | "Sgt" -> 6 | "Sge" -> 7 | "Slt" -> 8 | "Sle" -> 9
  | s -> failwith ("cert_parse: unknown pred " ^ s)

let castop_code = function
  | "ZExt" -> 0 | "SExt" -> 1 | "Trunc" -> 2
  | s -> failwith ("cert_parse: unknown castop " ^ s)

let redop_code = function
  | "RAdd" -> 0 | "RAnd" -> 1 | "ROr" -> 2 | "RXor" -> 3
  | "RUMax" -> 4 | "RUMin" -> 5 | "RSMax" -> 6 | "RSMin" -> 7
  | s -> failwith ("cert_parse: unknown redop " ^ s)

let fpred_code = function
  | "FFalse" -> 0 | "FOeq" -> 1 | "FOgt" -> 2 | "FOge" -> 3
  | "FOlt" -> 4 | "FOle" -> 5 | "FOne" -> 6 | "FOrd" -> 7
  | "FUeq" -> 8 | "FUgt" -> 9 | "FUge" -> 10 | "FUlt" -> 11
  | "FUle" -> 12 | "FUne" -> 13 | "FUno" -> 14 | "FTrue" -> 15
  | s -> failwith ("cert_parse: unknown fpred " ^ s)

let parse_file (path : string) : Z.t list =
  let ic = open_in_bin path in
  let len = in_channel_length ic in
  let src = really_input_string ic len in
  close_in ic;
  let toks = tokenize src in
  let pos = ref 0 in
  let peek () = toks.(!pos) in
  let next () = let t = toks.(!pos) in if t <> Eof then incr pos; t in
  let expect t = if next () <> t then failwith "cert_parse: unexpected token" in
  let expect_id () = match next () with Id s -> s | _ -> failwith "cert_parse: expected identifier" in
  let expect_num () = match next () with Num n -> n | _ -> failwith "cert_parse: expected number" in
  let expect_bool () = match expect_id () with "true" -> true | "false" -> false | s -> failwith ("cert_parse: expected bool, got " ^ s) in

  let flags_env : (string, flags_v) Hashtbl.t = Hashtbl.create 8 in
  Hashtbl.replace flags_env "no_flags" (false, false, false, false, false, false);
  Hashtbl.replace flags_env "PEquiv.IR.no_flags" (false, false, false, false, false, false);
  let cuts_env : (string, cut_v) Hashtbl.t = Hashtbl.create 16 in

  let parse_flags_rec () : flags_v =
    expect LBrace;
    let nuw = ref false and nsw = ref false and exact = ref false
    and disjoint = ref false and nneg = ref false and samesign = ref false in
    let rec fields () =
      if peek () = RBrace then (ignore (next ()); (!nuw, !nsw, !exact, !disjoint, !nneg, !samesign))
      else begin
        let k = expect_id () in
        expect Eq;
        let v = expect_bool () in
        (match k with
         | "nuw" -> nuw := v | "nsw" -> nsw := v | "exact" -> exact := v
         | "disjoint" -> disjoint := v | "nneg" -> nneg := v | "samesign" -> samesign := v
         | _ -> failwith ("cert_parse: unknown flags field " ^ k));
        if peek () = Semi then ignore (next ());
        fields ()
      end
    in
    fields ()
  in
  let encode_flags (a, b, c, d, e, f) = List.map z_of_bool [a; b; c; d; e; f] in
  let parse_flags () =
    match peek () with
    | LBrace -> encode_flags (parse_flags_rec ())
    | LParen -> ignore (next ()); let r = encode_flags (parse_flags_rec ()) in expect RParen; r
    | Id name ->
      ignore (next ());
      (match Hashtbl.find_opt flags_env name with
       | Some fl -> encode_flags fl
       | None -> failwith ("cert_parse: unknown flags " ^ name))
    | _ -> failwith "cert_parse: expected flags"
  in

  let rec parse_ty () : ty_v =
    match peek () with
    | LParen -> ignore (next ()); let r = parse_ty () in expect RParen; r
    | Id "TInt" -> ignore (next ()); [z0; expect_num ()]
    | Id "TVec" -> ignore (next ()); let l = expect_num () in let w = expect_num () in [z1; l; w]
    | Id "TPtr" -> ignore (next ()); [z2]
    | _ -> failwith "cert_parse: expected ty"
  in

  let rec parse_list p =
    expect LBrack;
    let rec go acc =
      if peek () = RBrack then (ignore (next ()); List.rev acc)
      else begin
        let x = p () in
        if peek () = Semi then ignore (next ());
        go (x :: acc)
      end
    in
    go []
  in

  let rec parse_operand () : Z.t list =
    match peek () with
    | LParen -> ignore (next ()); let r = parse_operand () in expect RParen; r
    | Id "OReg" -> ignore (next ()); [z0; expect_num ()]
    | Id "OInt" -> ignore (next ()); [z1; expect_num ()]
    | Id "OVec" -> ignore (next ()); let xs = parse_list expect_num in z2 :: Z.of_int (List.length xs) :: xs
    | Id "OPoison" -> ignore (next ()); [Z.of_int 3]
    | _ -> failwith "cert_parse: expected operand"
  in

  let parse_instr () : Z.t list =
    let op = expect_id () in
    match op with
    | "IBin" ->
      let dst = expect_num () in
      let b = Z.of_int (binop_code (expect_id ())) in
      let fl = parse_flags () in
      let ty = parse_ty () in
      let a = parse_operand () in
      let bb = parse_operand () in
      [z0; dst; b] @ fl @ ty @ a @ bb
    | "ICmp" ->
      let dst = expect_num () in
      let p = Z.of_int (pred_code (expect_id ())) in
      let fl = parse_flags () in
      let ty = parse_ty () in
      let a = parse_operand () in
      let bb = parse_operand () in
      [z1; dst; p] @ fl @ ty @ a @ bb
    | "ICast" ->
      let dst = expect_num () in
      let c = Z.of_int (castop_code (expect_id ())) in
      let fl = parse_flags () in
      let from = parse_ty () in
      let a = parse_operand () in
      let into = parse_ty () in
      [z2; dst; c] @ fl @ from @ a @ into
    | "IBitcast" ->
      let dst = expect_num () in
      let from = parse_ty () in
      let a = parse_operand () in
      let into = parse_ty () in
      [Z.of_int 3; dst] @ from @ a @ into
    | "ISelect" ->
      let dst = expect_num () in
      let ct = parse_ty () in
      let c = parse_operand () in
      let ty = parse_ty () in
      let a = parse_operand () in
      let b = parse_operand () in
      [Z.of_int 4; dst] @ ct @ c @ ty @ a @ b
    | "ILoad" ->
      let dst = expect_num () in
      let ty = parse_ty () in
      let p = parse_operand () in
      let lg = expect_num () in
      [Z.of_int 5; dst] @ ty @ p @ [lg]
    | "IGep" ->
      let dst = expect_num () in
      let ib = z_of_bool (expect_bool ()) in
      let p = parse_operand () in
      let off = expect_num () in
      [Z.of_int 6; dst; ib] @ p @ [off]
    | "IGepV" ->
      let dst = expect_num () in
      let ib = z_of_bool (expect_bool ()) in
      let nuw = z_of_bool (expect_bool ()) in
      let p = parse_operand () in
      let it = parse_ty () in
      let idx = parse_operand () in
      [Z.of_int 7; dst; ib; nuw] @ p @ it @ idx
    | "IFreeze" ->
      let dst = expect_num () in
      let ty = parse_ty () in
      let a = parse_operand () in
      [Z.of_int 9; dst] @ ty @ a
    | "ICttz" ->
      let dst = expect_num () in
      let ty = parse_ty () in
      let a = parse_operand () in
      let zp = z_of_bool (expect_bool ()) in
      let parse_range () =
        match peek () with
        | Id "None" -> ignore (next ()); [z0]
        | LParen ->
          ignore (next ());
          let tag = expect_id () in
          if tag = "None" then (expect RParen; [z0])
          else if tag = "Some" then (
            expect LParen; let lo = expect_num () in expect Comma; let hi = expect_num () in expect RParen; expect RParen;
            [z1; lo; hi])
          else failwith ("cert_parse: expected range, got " ^ tag)
        | _ -> failwith "cert_parse: expected range"
      in
      let ar = parse_range () in
      let rr = parse_range () in
      [Z.of_int 8; dst] @ ty @ a @ [zp] @ ar @ rr
    | "IReduce" ->
      let dst = expect_num () in
      let ro = Z.of_int (redop_code (expect_id ())) in
      let ty = parse_ty () in
      let a = parse_operand () in
      [Z.of_int 10; dst; ro] @ ty @ a
    | "IUn" ->
      let dst = expect_num () in
      let uop =
        match peek () with
        | LParen ->
          ignore (next ());
          let u = expect_id () in
          let r = if u = "Abs" then [z2; z_of_bool (expect_bool ())] else failwith ("cert_parse: unknown unop " ^ u) in
          expect RParen; r
        | Id "Bswap" -> ignore (next ()); [z0]
        | Id "Ctpop" -> ignore (next ()); [z1]
        | _ -> failwith "cert_parse: expected unop"
      in
      let ty = parse_ty () in
      let a = parse_operand () in
      [Z.of_int 11; dst] @ uop @ ty @ a
    | "IFsh" ->
      let dst = expect_num () in
      let left = z_of_bool (expect_bool ()) in
      let ty = parse_ty () in
      let a = parse_operand () in
      let b = parse_operand () in
      let c = parse_operand () in
      [Z.of_int 12; dst; left] @ ty @ a @ b @ c
    | "ICmp3" ->
      let dst = expect_num () in
      let sg = z_of_bool (expect_bool ()) in
      let from = parse_ty () in
      let a = parse_operand () in
      let b = parse_operand () in
      let into = parse_ty () in
      [Z.of_int 13; dst; sg] @ from @ a @ b @ into
    | "ICrc" ->
      let dst = expect_num () in
      let poly = expect_num () in
      let rt = parse_ty () in
      let a = parse_operand () in
      let dt = parse_ty () in
      let b = parse_operand () in
      let n = expect_num () in
      [Z.of_int 14; dst; poly] @ rt @ a @ dt @ b @ [n]
    | "IDiv" ->
      let dst = expect_num () in
      let sg = z_of_bool (expect_bool ()) in
      let rm = z_of_bool (expect_bool ()) in
      let ex = z_of_bool (expect_bool ()) in
      let ty = parse_ty () in
      let a = parse_operand () in
      let b = parse_operand () in
      [Z.of_int 15; dst; sg; rm; ex] @ ty @ a @ b
    | "ITbl" ->
      let dst = expect_num () in
      let ty = parse_ty () in
      let ts = parse_list parse_operand in
      let idx = parse_operand () in
      [Z.of_int 17; dst] @ ty @ [Z.of_int (List.length ts)] @ List.concat ts @ idx
    | "INoundef" ->
      let ty = parse_ty () in
      let a = parse_operand () in
      [Z.of_int 23; z0] @ ty @ a
    | "IFCmp" ->
      let dst = expect_num () in
      let fp = Z.of_int (fpred_code (expect_id ())) in
      let a = parse_operand () in
      let b = parse_operand () in
      [Z.of_int 24; dst; fp] @ a @ b
    | s -> failwith ("cert_parse: unsupported instruction in cert: " ^ s)
  in

  let parse_live_entry () : Z.t list =
    expect LParen;
    let r = expect_num () in
    expect Comma;
    let t = parse_ty () in
    expect RParen;
    r :: t
  in

  let parse_cut_rec () : cut_v =
    expect LBrace;
    let blk_a = ref None and blk_b = ref None
    and live_a = ref None and live_b = ref None
    and width = ref None and inv = ref None
    and inv_reg = ref None and rank_reg = ref None and org_reg = ref None in
    let rec fields () =
      if peek () = RBrace then ignore (next ())
      else begin
        let k = expect_id () in
        expect Eq;
        (match k with
         | "blk_a" -> blk_a := Some (expect_num ())
         | "blk_b" -> blk_b := Some (expect_num ())
         | "live_a" -> live_a := Some (parse_list parse_live_entry)
         | "live_b" -> live_b := Some (parse_list parse_live_entry)
         | "width" -> width := Some (expect_num ())
         | "inv" -> inv := Some (parse_list parse_instr)
         | "inv_reg" -> inv_reg := Some (expect_num ())
         | "rank_reg" -> rank_reg := Some (expect_num ())
         | "org_reg" -> org_reg := Some (expect_num ())
         | _ -> failwith ("cert_parse: unknown cut field " ^ k));
        if peek () = Semi then ignore (next ());
        fields ()
      end
    in
    fields ();
    let req name = function Some v -> v | None -> failwith ("cert_parse: missing cut field " ^ name) in
    let la = req "live_a" !live_a and lb = req "live_b" !live_b and iv = req "inv" !inv in
    [req "blk_a" !blk_a; req "blk_b" !blk_b; Z.of_int (List.length la)]
    @ List.concat la
    @ [Z.of_int (List.length lb)]
    @ List.concat lb
    @ [req "width" !width; Z.of_int (List.length iv)]
    @ List.concat iv
    @ [req "inv_reg" !inv_reg; req "rank_reg" !rank_reg; req "org_reg" !org_reg]
  in

  let parse_cert_rec () : Z.t list =
    expect LBrace;
    let cuts = ref None and entry_width = ref None and budget = ref None in
    let rec fields () =
      if peek () = RBrace then ignore (next ())
      else begin
        let k = expect_id () in
        expect Eq;
        (match k with
         | "cuts" ->
           let cs = parse_list (fun () ->
             match peek () with
             | LBrace -> parse_cut_rec ()
             | Id name ->
               ignore (next ());
               (match Hashtbl.find_opt cuts_env name with
                | Some c -> c
                | None -> failwith ("cert_parse: unknown cut " ^ name))
             | _ -> failwith "cert_parse: expected cut") in
           cuts := Some cs
         | "entry_width" -> entry_width := Some (expect_num ())
         | "budget" -> budget := Some (expect_num ())
         | _ -> failwith ("cert_parse: unknown cert field " ^ k));
        if peek () = Semi then ignore (next ());
        fields ()
      end
    in
    fields ();
    let req name = function Some v -> v | None -> failwith ("cert_parse: missing cert field " ^ name) in
    let cs = req "cuts" !cuts in
    [Z.of_int (List.length cs)] @ List.concat cs @ [req "entry_width" !entry_width; req "budget" !budget]
  in

  let result = ref None in
  while peek () <> Eof do
    let kw = expect_id () in
    if kw <> "let" then failwith ("cert_parse: expected 'let', got " ^ kw);
    let name = expect_id () in
    let ty_name =
      if peek () = Colon then (ignore (next ()); Some (expect_id ()))
      else None
    in
    expect Eq;
    match ty_name with
    | Some ("flags" | "PEquiv.IR.flags") ->
      Hashtbl.replace flags_env name (parse_flags_rec ())
    | Some ("cut" | "PEquiv.Span.Inv.cut") ->
      Hashtbl.replace cuts_env name (parse_cut_rec ())
    | Some ("cert" | "PEquiv.Span.Thm.cert") ->
      let c = parse_cert_rec () in
      if name = "cert" then result := Some c
    | None when name = "cert" ->
      result := Some (parse_cert_rec ())
    | None ->
      (* Infer flags vs cut record by peeking at the first field name after '{'. *)
      if peek () = LBrace && !pos + 1 < Array.length toks then
        (match toks.(!pos + 1) with
         | Id ("nuw" | "nsw" | "exact" | "disjoint" | "nneg" | "samesign") ->
           Hashtbl.replace flags_env name (parse_flags_rec ())
         | Id ("blk_a" | "blk_b" | "live_a" | "live_b" | "width" | "inv" | "inv_reg" | "rank_reg" | "org_reg") ->
           Hashtbl.replace cuts_env name (parse_cut_rec ())
         | _ -> failwith ("cert_parse: cannot infer record type for let " ^ name))
      else
        failwith ("cert_parse: unsupported let binding " ^ name)
    | Some t -> failwith ("cert_parse: unsupported let type " ^ t)
  done;
  match !result with
  | Some c -> c
  | None -> failwith "cert_parse: missing 'let cert : PEquiv.Span.Thm.cert = ...'"
