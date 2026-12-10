(* NEON TBL on the circuit, proved against PEquiv.Sem.tbl_lanes. The selection halves the table
   once per index bit, low bit first: bit 0 keeps the odd or the even bytes, bit 1 does the same
   on what is left, and so on; a table that runs out gives zero bytes, so an index past its end
   selects 0. One poison bit, the OR of every operand lane's, covers every result lane. *)
module PEquiv.Sym.Tbl
open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Circuit.Word
open PEquiv.Sym.Scalar
open PEquiv.Sym.Value
open PEquiv.Sym.Lanes
module S = PEquiv.Sem

(* ---- byte lists ---- *)

let rec words_ok (c:circuit) (ws:list (list lit)) : bool =
  match ws with
  | [] -> true
  | w :: tl -> wfs c w && length w = 8 && words_ok c tl

let rec words_val (asg:assignment) (c:circuit) (ws:list (list lit)) : list nat =
  match ws with
  | [] -> []
  | w :: tl -> bval asg c w :: words_val asg c tl

let rec ext_words (asg:assignment) (c c':circuit) (ws:list (list lit))
  : Lemma (requires ext c c' /\ words_ok c ws)
          (ensures words_ok c' ws /\ words_val asg c' ws == words_val asg c ws) =
  match ws with
  | [] -> ()
  | w :: tl -> ext_wfs c c' w; ext_bval asg c c' w; ext_words asg c c' tl

(* ---- one halving ---- *)

let rec halve_spec (b:bool) (xs:list nat) : list nat =
  match xs with
  | [] -> []
  | [x] -> [if b then 0 else x]
  | x :: y :: tl -> (if b then y else x) :: halve_spec b tl

let rec halve_spec_ok (b:bool) (xs:list nat) (q:nat)
  : Lemma (ensures S.tbl_byte (halve_spec b xs) q == S.tbl_byte xs (2 * q + b2n b))
          (decreases xs) =
  match xs with
  | [] -> ()
  | [x] -> ()
  | x :: y :: tl -> if q = 0 then () else halve_spec_ok b tl (q - 1)

let rec halve (c:circuit) (s:lit) (ws:list (list lit)) : Tot (circuit & list (list lit)) (decreases ws) =
  match ws with
  | [] -> (c, [])
  | [x] ->
    let (c1, r) = mux_bits c s (zeros 8) x in
    (c1, [r])
  | x :: y :: tl ->
    let (c1, r) = mux_bits c s y x in
    let (c2, rs) = halve c1 s tl in
    (c2, r :: rs)

let rec halve_ok (asg:assignment) (c:circuit) (s:lit) (ws:list (list lit))
  : Lemma (requires wf c s /\ words_ok c ws)
          (ensures (let (c', rs) = halve c s ws in
                    ext c c' /\ words_ok c' rs /\
                    words_val asg c' rs == halve_spec (lval asg c s) (words_val asg c ws)))
          (decreases ws) =
  match ws with
  | [] -> ()
  | [x] ->
    zeros_ok asg c 8;
    mux_bits_ok asg c s (zeros 8) x
  | x :: y :: tl ->
    mux_bits_ok asg c s y x;
    let (c1, r) = mux_bits c s y x in
    ext_wf c c1 s; ext_lval asg c c1 s;
    ext_words asg c c1 tl;
    halve_ok asg c1 s tl;
    let (c2, _) = halve c1 s tl in
    ext_trans c c1 c2;
    ext_wfs c1 c2 r; ext_bval asg c1 c2 r

(* ---- selection by an index ---- *)

let sel_base (ws:list (list lit)) : list lit =
  match ws with
  | [] -> zeros 8
  | w :: _ -> w

let rec sel (c:circuit) (bs:list lit) (ws:list (list lit)) : Tot (circuit & list lit) (decreases bs) =
  match bs with
  | [] -> (c, sel_base ws)
  | b :: bt ->
    let (c1, ws') = halve c b ws in
    sel c1 bt ws'

let rec sel_ok (asg:assignment) (c:circuit) (bs:list lit) (ws:list (list lit))
  : Lemma (requires wfs c bs /\ words_ok c ws)
          (ensures (let (c', r) = sel c bs ws in
                    ext c c' /\ wfs c' r /\ length r == 8 /\
                    bval asg c' r == S.tbl_byte (words_val asg c ws) (bval asg c bs)))
          (decreases bs) =
  match bs with
  | [] -> zeros_ok asg c 8
  | b :: bt ->
    halve_ok asg c b ws;
    let (c1, ws') = halve c b ws in
    ext_wfs c c1 bt; ext_bval asg c c1 bt;
    sel_ok asg c1 bt ws';
    let (c2, _) = sel c1 bt ws' in
    ext_trans c c1 c2;
    halve_spec_ok (lval asg c b) (words_val asg c ws) (bval asg c bt)

(* ---- poison ---- *)

let rec or_poison (c:circuit) (xs:list sscalar) : Tot (circuit & lit) (decreases xs) =
  match xs with
  | [] -> (c, LConst false)
  | x :: tl ->
    let (c1, r) = or_poison c tl in
    mk_or c1 x.poison r

let rec or_poison_ok (asg:assignment) (c:circuit) (xs:list sscalar)
  : Lemma (requires scs_ok c xs)
          (ensures (let (c', p) = or_poison c xs in
                    ext c c' /\ wf c' p /\
                    (lval asg c' p <==> None? (S.defined_lanes (scs_val asg c xs)))))
          (decreases xs) =
  match xs with
  | [] -> ()
  | x :: tl ->
    or_poison_ok asg c tl;
    let (c1, r) = or_poison c tl in
    ext_sc_ok asg c c1 x;
    mk_or_ok asg c1 x.poison r;
    let (c2, _) = mk_or c1 x.poison r in
    ext_trans c c1 c2

(* The bytes of lanes that are all defined. *)
let rec bits_of (xs:list sscalar) : list (list lit) =
  match xs with
  | [] -> []
  | x :: tl -> x.bits :: bits_of tl

let rec defined_words (asg:assignment) (c:circuit) (xs:list sscalar)
  : Lemma (requires scs_ok c xs /\ widths_ok 8 xs /\ Some? (S.defined_lanes (scs_val asg c xs)))
          (ensures words_ok c (bits_of xs) /\
                   S.defined_lanes (scs_val asg c xs) == Some (words_val asg c (bits_of xs))) =
  match xs with
  | [] -> ()
  | _ :: tl -> defined_words asg c tl

let rec bits_of_ok (c:circuit) (xs:list sscalar)
  : Lemma (requires scs_ok c xs /\ widths_ok 8 xs) (ensures words_ok c (bits_of xs)) =
  match xs with
  | [] -> ()
  | _ :: tl -> bits_of_ok c tl

(* ---- the instruction ---- *)

let rec stbl_lanes (c:circuit) (p:lit) (ws:list (list lit)) (ix:list sscalar)
  : Tot (circuit & list sscalar) (decreases ix) =
  match ix with
  | [] -> (c, [])
  | x :: tl ->
    let (c1, r) = sel c x.bits ws in
    let (c2, rs) = stbl_lanes c1 p ws tl in
    (c2, { bits = r; poison = p } :: rs)

let rec stbl_lanes_ok (asg:assignment) (c:circuit) (p:lit) (ws:list (list lit)) (ix:list sscalar)
  : Lemma (requires wf c p /\ words_ok c ws /\ scs_ok c ix /\ widths_ok 8 ix)
          (ensures (let (c', rs) = stbl_lanes c p ws ix in
                    ext c c' /\ scs_ok c' rs /\ widths_ok 8 rs /\ length rs == length ix /\
                    scs_val asg c' rs ==
                      (if lval asg c p then S.all_poison (scs_val asg c ix)
                       else S.tbl_pick (words_val asg c ws) (words_val asg c (bits_of ix)))))
          (decreases ix) =
  match ix with
  | [] -> ()
  | x :: tl ->
    sel_ok asg c x.bits ws;
    let (c1, r) = sel c x.bits ws in
    ext_wf c c1 p; ext_lval asg c c1 p;
    ext_words asg c c1 ws;
    ext_scs asg c c1 tl;
    bits_of_ok c tl; ext_words asg c c1 (bits_of tl);
    stbl_lanes_ok asg c1 p ws tl;
    let (c2, _) = stbl_lanes c1 p ws tl in
    ext_trans c c1 c2;
    ext_wfs c1 c2 r; ext_bval asg c1 c2 r;
    ext_wf c1 c2 p; ext_lval asg c1 c2 p

let stbl (c:circuit) (table ix:list sscalar) : circuit & list sscalar =
  let (c1, pt) = or_poison c table in
  let (c2, pi) = or_poison c1 ix in
  let (c3, p) = mk_or c2 pt pi in
  stbl_lanes c3 p (bits_of table) ix

#push-options "--z3rlimit 40"
let stbl_ok (asg:assignment) (c:circuit) (table ix:list sscalar)
  : Lemma (requires scs_ok c table /\ widths_ok 8 table /\ scs_ok c ix /\ widths_ok 8 ix)
          (ensures (let (c', rs) = stbl c table ix in
                    ext c c' /\ scs_ok c' rs /\ widths_ok 8 rs /\ length rs == length ix /\
                    scs_val asg c' rs == S.tbl_lanes (scs_val asg c table) (scs_val asg c ix))) =
  or_poison_ok asg c table;
  let (c1, pt) = or_poison c table in
  ext_scs asg c c1 ix; ext_scs asg c c1 table;
  or_poison_ok asg c1 ix;
  let (c2, pi) = or_poison c1 ix in
  ext_trans c c1 c2;
  ext_wf c1 c2 pt; ext_lval asg c1 c2 pt;
  ext_scs asg c1 c2 ix; ext_scs asg c1 c2 table;
  mk_or_ok asg c2 pt pi;
  let (c3, p) = mk_or c2 pt pi in
  ext_trans c c2 c3;
  ext_scs asg c2 c3 ix; ext_scs asg c2 c3 table;
  bits_of_ok c table; bits_of_ok c ix;
  ext_words asg c c3 (bits_of table); ext_words asg c c3 (bits_of ix);
  stbl_lanes_ok asg c3 p (bits_of table) ix;
  let (c4, _) = stbl_lanes c3 p (bits_of table) ix in
  ext_trans c c3 c4;
  if lval asg c3 p then ()
  else begin
    defined_words asg c table;
    defined_words asg c ix
  end
#pop-options

(* ---- the tables ---- *)

let rec seval_tables (e:senv) (ts:list operand) : option (list sscalar) =
  match ts with
  | [] -> Some []
  | o :: tl ->
    (match seval_operand e S.tbl_ty o, seval_tables e tl with
     | Some v, Some rest -> Some (slanes v @ rest)
     | _ -> None)

(* Every table that evaluates is taken: refusing would be sound, but every function that uses the
   lookup would then be refused. *)
let rec seval_tables_some (e:senv) (ts:list operand)
  : Lemma (requires for_all (fun o -> Some? (seval_operand e S.tbl_ty o)) ts)
          (ensures Some? (seval_tables e ts)) =
  match ts with
  | [] -> ()
  | _ :: tl -> seval_tables_some e tl

let rec scs_append (asg:assignment) (c:circuit) (xs ys:list sscalar)
  : Lemma (scs_ok c (xs @ ys) == (scs_ok c xs && scs_ok c ys) /\
           widths_ok 8 (xs @ ys) == (widths_ok 8 xs && widths_ok 8 ys) /\
           scs_val asg c (xs @ ys) == scs_val asg c xs @ scs_val asg c ys) =
  match xs with
  | [] -> ()
  | _ :: tl -> scs_append asg c tl ys

let rec seval_tables_ok (asg:assignment) (c:circuit) (e:senv) (ts:list operand)
  : Lemma (requires senv_ok c e)
          (ensures (match seval_tables e ts with
                    | None -> True
                    | Some xs ->
                      scs_ok c xs /\ widths_ok 8 xs /\
                      S.eval_tables (senv_val asg c e) ts == S.Ok (scs_val asg c xs))) =
  match ts with
  | [] -> ()
  | o :: tl ->
    seval_operand_ok asg c e S.tbl_ty o;
    seval_tables_ok asg c e tl;
    (match seval_operand e S.tbl_ty o, seval_tables e tl with
     | Some v, Some rest ->
       slanes_ok asg c S.tbl_ty v;
       scs_append asg c (slanes v) rest
     | _ -> ())
