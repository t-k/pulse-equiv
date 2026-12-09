(* The bit-level view of values: every bit carries its own poison literal.
   This is what bitcast and load are defined on in PEquiv.Sem (to_bits,
   of_bits, chunks), so the symbolic versions are proved against those. *)
module PEquiv.Sym.Bits

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Circuit.Word
open PEquiv.Sym.Scalar
open PEquiv.Sym.Value
module S = PEquiv.Sem

(* value literal, poison literal *)
type pbit = lit & lit

let pb_ok (c:circuit) (p:pbit) : bool = wf c (fst p) && wf c (snd p)

let pb_val (asg:assignment) (c:circuit) (p:pbit) : S.bit =
  if lval asg c (snd p) then None else Some (lval asg c (fst p))

let rec pbs_ok (c:circuit) (ps:list pbit) : bool =
  match ps with
  | [] -> true
  | p :: tl -> pb_ok c p && pbs_ok c tl

let rec pbs_val (asg:assignment) (c:circuit) (ps:list pbit) : list S.bit =
  match ps with
  | [] -> []
  | p :: tl -> pb_val asg c p :: pbs_val asg c tl

let rec ext_pbs (asg:assignment) (c c':circuit) (ps:list pbit)
  : Lemma (requires ext c c' /\ pbs_ok c ps)
          (ensures pbs_ok c' ps /\ pbs_val asg c' ps == pbs_val asg c ps) =
  match ps with
  | [] -> ()
  | p :: tl ->
    ext_wf c c' (fst p); ext_wf c c' (snd p);
    ext_lval asg c c' (fst p); ext_lval asg c c' (snd p);
    ext_pbs asg c c' tl

let rec pbs_append (asg:assignment) (c:circuit) (xs ys:list pbit)
  : Lemma (pbs_ok c (xs @ ys) == (pbs_ok c xs && pbs_ok c ys) /\
           pbs_val asg c (xs @ ys) == pbs_val asg c xs @ pbs_val asg c ys) =
  match xs with
  | [] -> ()
  | _ :: tl -> pbs_append asg c tl ys

let rec pbs_take (asg:assignment) (c:circuit) (n:nat) (ps:list pbit)
  : Lemma (requires pbs_ok c ps)
          (ensures pbs_ok c (S.take n ps) /\ pbs_val asg c (S.take n ps) == S.take n (pbs_val asg c ps))
          (decreases n) =
  if n = 0 then () else match ps with | [] -> () | _ :: tl -> pbs_take asg c (n - 1) tl

let rec pbs_drop (asg:assignment) (c:circuit) (n:nat) (ps:list pbit)
  : Lemma (requires pbs_ok c ps)
          (ensures pbs_ok c (S.drop n ps) /\ pbs_val asg c (S.drop n ps) == S.drop n (pbs_val asg c ps))
          (decreases n) =
  if n = 0 then () else match ps with | [] -> () | _ :: tl -> pbs_drop asg c (n - 1) tl

(* ---- from lanes to bits ---- *)

let rec tag (p:lit) (bs:list lit) : list pbit =
  match bs with
  | [] -> []
  | b :: tl -> (b, p) :: tag p tl

let rec tag_ok (asg:assignment) (c:circuit) (p:lit) (bs:list lit)
  : Lemma (requires wf c p /\ wfs c bs)
          (ensures pbs_ok c (tag p bs) /\ length (tag p bs) == length bs /\
                   pbs_val asg c (tag p bs) ==
                   S.to_bits (length bs) (sc_val asg c ({ bits = bs; poison = p }))) =
  match bs with
  | [] -> ()
  | b :: tl ->
    tag_ok asg c p tl;
    assert (bval asg c bs == b2n (lval asg c b) + 2 * bval asg c tl)

let rec sflatten (xs:list sscalar) : list pbit =
  match xs with
  | [] -> []
  | x :: tl -> tag x.poison x.bits @ sflatten tl

let rec sflatten_ok (asg:assignment) (c:circuit) (w:pos) (xs:list sscalar)
  : Lemma (requires scs_ok c xs /\ widths_ok w xs)
          (ensures pbs_ok c (sflatten xs) /\ length (sflatten xs) == length xs * w /\
                   pbs_val asg c (sflatten xs) == S.lanes_bits w (scs_val asg c xs)) =
  match xs with
  | [] -> ()
  | x :: tl ->
    tag_ok asg c x.poison x.bits;
    sflatten_ok asg c w tl;
    pbs_append asg c (tag x.poison x.bits) (sflatten tl);
    append_length (tag x.poison x.bits) (sflatten tl)

(* ---- from bits to a scalar ---- *)

let rec values (ps:list pbit) : list lit =
  match ps with
  | [] -> []
  | p :: tl -> fst p :: values tl

let rec any_poison (c:circuit) (ps:list pbit) : Tot (circuit & lit) (decreases ps) =
  match ps with
  | [] -> (c, LConst false)
  | p :: tl ->
    let (c1, r) = any_poison c tl in
    mk_or c1 (snd p) r

let spack (c:circuit) (ps:list pbit) : circuit & sscalar =
  let (c', p) = any_poison c ps in
  (c', { bits = values ps; poison = p })

let rec spack_ok (asg:assignment) (c:circuit) (ps:list pbit)
  : Lemma (requires pbs_ok c ps)
          (ensures (let (c', r) = spack c ps in
                    ext c c' /\ sc_ok c' r /\ length r.bits == length ps /\
                    sc_val asg c' r == S.of_bits (pbs_val asg c ps)))
          (decreases ps) =
  match ps with
  | [] -> ()
  | p :: tl ->
    spack_ok asg c tl;
    let (c1, r) = any_poison c tl in
    ext_wf c c1 (snd p); ext_lval asg c c1 (snd p);
    mk_or_ok asg c1 (snd p) r;
    let (c2, _) = mk_or c1 (snd p) r in
    ext_trans c c1 c2;
    ext_wf c c2 (fst p); ext_lval asg c c2 (fst p);
    ext_wfs c1 c2 (values tl); ext_bval asg c1 c2 (values tl)

let rec schunks (w:pos) (lanes:nat) (c:circuit) (ps:list pbit)
  : Tot (circuit & list sscalar) (decreases lanes) =
  if lanes = 0 then (c, [])
  else
    let (c1, x) = spack c (S.take w ps) in
    let (c2, rest) = schunks w (lanes - 1) c1 (S.drop w ps) in
    (c2, x :: rest)

let rec schunks_ok (asg:assignment) (w:pos) (lanes:nat) (c:circuit) (ps:list pbit)
  : Lemma (requires pbs_ok c ps /\ length ps == lanes * w)
          (ensures (let (c', rs) = schunks w lanes c ps in
                    ext c c' /\ scs_ok c' rs /\ widths_ok w rs /\ length rs == lanes /\
                    scs_val asg c' rs == S.chunks w lanes (pbs_val asg c ps)))
          (decreases lanes) =
  if lanes = 0 then ()
  else begin
    take_drop w ps;
    pbs_take asg c w ps; pbs_drop asg c w ps;
    spack_ok asg c (S.take w ps);
    let (c1, x) = spack c (S.take w ps) in
    ext_pbs asg c c1 (S.drop w ps);
    schunks_ok asg w (lanes - 1) c1 (S.drop w ps);
    let (c2, _) = schunks w (lanes - 1) c1 (S.drop w ps) in
    ext_trans c c1 c2;
    ext_sc_ok asg c1 c2 x
  end

let sunflatten (t:ty) (c:circuit) (ps:list pbit) : option (circuit & svalue) =
  match t with
  | TInt w -> let (c', x) = spack c (S.take w ps) in Some (c', SInt x)
  | TVec l w -> let (c', xs) = schunks w l c ps in Some (c', SVec xs)
  | TPtr -> None

let sunflatten_ok (asg:assignment) (t:ty) (c:circuit) (ps:list pbit)
  : Lemma (requires pbs_ok c ps /\ length ps == S.total_bits t /\ t <> TPtr)
          (ensures (match sunflatten t c ps with
                    | None -> False
                    | Some (c', v) ->
                      ext c c' /\ sv_ok c' v /\ sv_typed t v /\
                      S.unflatten t (pbs_val asg c ps) == S.Ok (sv_val asg c' v))) =
  match t with
  | TInt w ->
    take_drop w ps;
    pbs_take asg c w ps;
    spack_ok asg c (S.take w ps)
  | TVec l w -> schunks_ok asg w l c ps
