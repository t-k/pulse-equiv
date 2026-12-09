(* Lifting scalar symbolic operators over the lanes of a value, and the
   correspondence between symbolic and concrete lane views. *)
module PEquiv.Sym.Lanes

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Sym.Scalar
open PEquiv.Sym.Value
module S = PEquiv.Sem

let lane_width (t:ty) : pos =
  match t with
  | TInt w -> w
  | TVec _ w -> w
  | TPtr -> 1

let lane_count (t:ty) : pos =
  match t with
  | TVec l _ -> l
  | _ -> 1

let slanes (v:svalue) : list sscalar =
  match v with
  | SInt x -> [x]
  | SVec xs -> xs
  | SPtr _ -> []

let slanes_ok (asg:assignment) (c:circuit) (t:ty) (v:svalue)
  : Lemma (requires sv_ok c v /\ sv_typed t v /\ t <> TPtr)
          (ensures scs_ok c (slanes v) /\ widths_ok (lane_width t) (slanes v) /\
                   length (slanes v) == lane_count t /\
                   S.lanes_res t (sv_val asg c v) ==
                   S.Ok (lane_width t, scs_val asg c (slanes v))) = ()

(* The result type keeps the shape of t and takes lanes of any width. *)
let srebuild (t:ty) (rs:list sscalar) : option svalue =
  match t, rs with
  | TInt _, [x] -> Some (SInt x)
  | TVec l _, _ -> if length rs = l then Some (SVec rs) else None
  | _ -> None

let srebuild_ok (asg:assignment) (c:circuit) (t:ty) (wr:pos) (rs:list sscalar)
  : Lemma (requires scs_ok c rs /\ widths_ok wr rs /\ length rs == lane_count t /\ t <> TPtr)
          (ensures (match srebuild t rs with
                    | None -> False
                    | Some v ->
                      sv_ok c v /\
                      sv_typed (match t with | TVec l _ -> TVec l wr | _ -> TInt wr) v /\
                      S.rebuild t (scs_val asg c rs) == S.Ok (sv_val asg c v))) = ()

(* ---- one-operand lift ---- *)

let rec smap1 (f:circuit -> sscalar -> circuit & sscalar) (c:circuit) (xs:list sscalar)
  : Tot (circuit & list sscalar) (decreases xs) =
  match xs with
  | [] -> (c, [])
  | x :: tl ->
    let (c1, r) = f c x in
    let (c2, rs) = smap1 f c1 tl in
    (c2, r :: rs)

let f1_spec (asg:assignment) (w wr:pos) (f:circuit -> sscalar -> circuit & sscalar) (g:nat -> S.sval) : prop =
  forall (c0:circuit) (x:sscalar). {:pattern (f c0 x)}
    sc_wf c0 w x ==>
    (let (c1, r) = f c0 x in
     ext c0 c1 /\ sc_wf c1 wr r /\ sc_val asg c1 r == S.lift1 g (sc_val asg c0 x))

let rec smap1_ok (asg:assignment) (w wr:pos) (f:circuit -> sscalar -> circuit & sscalar) (g:nat -> S.sval)
                 (c:circuit) (xs:list sscalar)
  : Lemma (requires f1_spec asg w wr f g /\ scs_ok c xs /\ widths_ok w xs)
          (ensures (let (c', rs) = smap1 f c xs in
                    ext c c' /\ scs_ok c' rs /\ widths_ok wr rs /\ length rs == length xs /\
                    scs_val asg c' rs == map (S.lift1 g) (scs_val asg c xs)))
          (decreases xs) =
  match xs with
  | [] -> ()
  | x :: tl ->
    let (c1, r) = f c x in
    assert (sc_wf c w x);
    ext_scs asg c c1 tl;
    let (c2, rs) = smap1 f c1 tl in
    smap1_ok asg w wr f g c1 tl;
    ext_trans c c1 c2;
    ext_sc_ok asg c1 c2 r

(* ---- two-operand lift, for operators that may refuse ---- *)

let rec smap2 (f:circuit -> sscalar -> sscalar -> option (circuit & sscalar))
              (c:circuit) (xs ys:list sscalar)
  : Tot (option (circuit & list sscalar)) (decreases xs) =
  match xs, ys with
  | x :: xt, y :: yt ->
    (match f c x y with
     | None -> None
     | Some (c1, r) ->
       match smap2 f c1 xt yt with
       | None -> None
       | Some (c2, rs) -> Some (c2, r :: rs))
  | _ -> Some (c, [])

let f2_spec (asg:assignment) (w wr:pos)
            (f:circuit -> sscalar -> sscalar -> option (circuit & sscalar))
            (g:nat -> nat -> S.sval) : prop =
  forall (c0:circuit) (x y:sscalar). {:pattern (f c0 x y)}
    (sc_wf c0 w x /\ sc_wf c0 w y) ==>
    (match f c0 x y with
     | None -> True
     | Some (c1, r) ->
       ext c0 c1 /\ sc_wf c1 wr r /\
       sc_val asg c1 r == S.lift2 g (sc_val asg c0 x) (sc_val asg c0 y))

let rec smap2_ok (asg:assignment) (w wr:pos)
                 (f:circuit -> sscalar -> sscalar -> option (circuit & sscalar))
                 (g:nat -> nat -> S.sval) (c:circuit) (xs ys:list sscalar)
  : Lemma (requires f2_spec asg w wr f g /\ scs_ok c xs /\ scs_ok c ys /\
                    widths_ok w xs /\ widths_ok w ys /\ length xs == length ys)
          (ensures (match smap2 f c xs ys with
                    | None -> True
                    | Some (c', rs) ->
                      ext c c' /\ scs_ok c' rs /\ widths_ok wr rs /\ length rs == length xs /\
                      scs_val asg c' rs ==
                      S.map2 (S.lift2 g) (scs_val asg c xs) (scs_val asg c ys)))
          (decreases xs) =
  match xs, ys with
  | x :: xt, y :: yt ->
    assert (sc_wf c w x /\ sc_wf c w y);
    (match f c x y with
     | None -> ()
     | Some (c1, r) ->
       ext_scs asg c c1 xt; ext_scs asg c c1 yt;
       smap2_ok asg w wr f g c1 xt yt;
       match smap2 f c1 xt yt with
       | None -> ()
       | Some (c2, rs) ->
         ext_trans c c1 c2;
         ext_sc_ok asg c1 c2 r)
  | _ -> ()

(* ---- lane-wise select ---- *)

let rec sselect_lanes (c:circuit) (cs xs ys:list sscalar)
  : Tot (circuit & list sscalar) (decreases cs) =
  match cs, xs, ys with
  | cd :: ct, x :: xt, y :: yt ->
    let (c1, r) = PEquiv.Sym.Ops.sselect c cd x y in
    let (c2, rs) = sselect_lanes c1 ct xt yt in
    (c2, r :: rs)
  | _ -> (c, [])

let rec sselect_lanes_ok (asg:assignment) (w:pos) (c:circuit) (cs xs ys:list sscalar)
  : Lemma (requires scs_ok c cs /\ scs_ok c xs /\ scs_ok c ys /\
                    widths_ok 1 cs /\ widths_ok w xs /\ widths_ok w ys /\
                    length cs == length xs /\ length xs == length ys)
          (ensures (let (c', rs) = sselect_lanes c cs xs ys in
                    ext c c' /\ scs_ok c' rs /\ widths_ok w rs /\ length rs == length xs /\
                    scs_val asg c' rs ==
                    S.select_lanes (scs_val asg c cs) (scs_val asg c xs) (scs_val asg c ys)))
          (decreases cs) =
  match cs, xs, ys with
  | cd :: ct, x :: xt, y :: yt ->
    PEquiv.Sym.Ops.sselect_ok asg w c cd x y;
    let (c1, r) = PEquiv.Sym.Ops.sselect c cd x y in
    ext_scs asg c c1 ct; ext_scs asg c c1 xt; ext_scs asg c c1 yt;
    sselect_lanes_ok asg w c1 ct xt yt;
    let (c2, rs) = sselect_lanes c1 ct xt yt in
    ext_trans c c1 c2;
    ext_sc_ok asg c1 c2 r
  | _ -> ()
