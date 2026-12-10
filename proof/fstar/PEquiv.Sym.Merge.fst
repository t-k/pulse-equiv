(* Choosing between two symbolic values, and merging two symbolic
   environments under a selector. The merged environment keeps only the
   registers both sides define with the same shape, so its value is a
   sub-environment of whichever side the selector picks. *)
module PEquiv.Sym.Merge

open FStar.List.Tot
open PEquiv.IR
open PEquiv.Circuit
open PEquiv.Sym.Scalar
open PEquiv.Sym.Value
module S = PEquiv.Sem
module L = PEquiv.Sem.Lemmas

let smux_sc (c:circuit) (g:lit) (x y:sscalar) : circuit & sscalar =
  let (c1, bs) = mux_bits c g x.bits y.bits in
  let (c2, p) = mk_mux c1 g x.poison y.poison in
  (c2, { bits = bs; poison = p })

let smux_sc_ok (asg:assignment) (c:circuit) (g:lit) (x y:sscalar)
  : Lemma (requires wf c g /\ sc_ok c x /\ sc_ok c y /\ length x.bits == length y.bits)
          (ensures (let (c', r) = smux_sc c g x y in
                    ext c c' /\ sc_ok c' r /\ length r.bits == length x.bits /\
                    sc_val asg c' r == (if lval asg c g then sc_val asg c x else sc_val asg c y))) =
  let (c1, bs) = mux_bits c g x.bits y.bits in
  mux_bits_ok asg c g x.bits y.bits;
  ext_wf c c1 g; ext_lval asg c c1 g;
  ext_wf c c1 x.poison; ext_lval asg c c1 x.poison;
  ext_wf c c1 y.poison; ext_lval asg c c1 y.poison;
  mk_mux_ok asg c1 g x.poison y.poison;
  let (c2, _) = mk_mux c1 g x.poison y.poison in
  ext_trans c c1 c2;
  ext_wfs c1 c2 bs; ext_bval asg c1 c2 bs

let rec smux_scs (c:circuit) (g:lit) (xs ys:list sscalar)
  : Tot (option (circuit & list sscalar)) (decreases xs) =
  match xs, ys with
  | [], [] -> Some (c, [])
  | x :: xt, y :: yt ->
    if length x.bits <> length y.bits then None
    else
      let (c1, r) = smux_sc c g x y in
      (match smux_scs c1 g xt yt with
       | None -> None
       | Some (c2, rs) -> Some (c2, r :: rs))
  | _ -> None

let rec smux_scs_ok (asg:assignment) (c:circuit) (g:lit) (xs ys:list sscalar)
  : Lemma (requires wf c g /\ scs_ok c xs /\ scs_ok c ys)
          (ensures (match smux_scs c g xs ys with
                    | None -> True
                    | Some (c', rs) ->
                      ext c c' /\ scs_ok c' rs /\
                      scs_val asg c' rs == (if lval asg c g then scs_val asg c xs else scs_val asg c ys)))
          (decreases xs) =
  match xs, ys with
  | x :: xt, y :: yt ->
    if length x.bits <> length y.bits then ()
    else begin
      smux_sc_ok asg c g x y;
      let (c1, r) = smux_sc c g x y in
      ext_wf c c1 g; ext_lval asg c c1 g;
      ext_scs asg c c1 xt; ext_scs asg c c1 yt;
      smux_scs_ok asg c1 g xt yt;
      match smux_scs c1 g xt yt with
      | None -> ()
      | Some (c2, _) -> ext_trans c c1 c2; ext_sc_ok asg c1 c2 r
    end
  | _ -> ()

let smux_sv (c:circuit) (g:lit) (v1 v2:svalue) : option (circuit & svalue) =
  match v1, v2 with
  | SInt x, SInt y ->
    if length x.bits <> length y.bits then None
    else let (c', r) = smux_sc c g x y in Some (c', SInt r)
  | SVec xs, SVec ys ->
    (match smux_scs c g xs ys with
     | None -> None
     | Some (c', rs) -> Some (c', SVec rs))
  | SPtr x, SPtr y ->
    if length x.bits <> length y.bits then None
    else let (c', r) = smux_sc c g x y in Some (c', SPtr r)
  | _ -> None

let smux_sv_ok (asg:assignment) (c:circuit) (g:lit) (v1 v2:svalue)
  : Lemma (requires wf c g /\ sv_ok c v1 /\ sv_ok c v2)
          (ensures (match smux_sv c g v1 v2 with
                    | None -> True
                    | Some (c', r) ->
                      ext c c' /\ sv_ok c' r /\
                      sv_val asg c' r == (if lval asg c g then sv_val asg c v1 else sv_val asg c v2))) =
  match v1, v2 with
  | SInt x, SInt y -> if length x.bits <> length y.bits then () else smux_sc_ok asg c g x y
  | SVec xs, SVec ys -> smux_scs_ok asg c g xs ys
  | SPtr x, SPtr y -> if length x.bits <> length y.bits then () else smux_sc_ok asg c g x y
  | _ -> ()

(* For every register of `rest`: keep it when both environments define it
   compatibly, with the selected value. Lookups go through the whole
   environments, so a shadowed binding is never picked up. *)
let rec merge_env (c:circuit) (g:lit) (e1 e2:senv) (rest:senv) : Tot (circuit & senv) (decreases rest) =
  match rest with
  | [] -> (c, [])
  | (r, _) :: tl ->
    let (c1, out) = merge_env c g e1 e2 tl in
    match assoc r e1, assoc r e2 with
    | Some v1, Some v2 ->
      (match smux_sv c1 g v1 v2 with
       | Some (c2, v) -> (c2, (r, v) :: out)
       | None -> (c1, out))
    | _ -> (c1, out)

#push-options "--z3rlimit 80"
let rec merge_env_ok (asg:assignment) (c:circuit) (g:lit) (e1 e2:senv) (rest:senv)
  : Lemma (requires wf c g /\ senv_ok c e1 /\ senv_ok c e2)
          (ensures (let (c', out) = merge_env c g e1 e2 rest in
                    ext c c' /\ senv_ok c' out /\
                    L.sub (senv_val asg c' out)
                          (if lval asg c g then senv_val asg c e1 else senv_val asg c e2)))
          (decreases rest) =
  match rest with
  | [] -> ()
  | (r, _) :: tl ->
    merge_env_ok asg c g e1 e2 tl;
    let (c1, out) = merge_env c g e1 e2 tl in
    senv_assoc asg c e1 r; senv_assoc asg c e2 r;
    match assoc r e1, assoc r e2 with
    | Some v1, Some v2 ->
      ext_sv asg c c1 v1; ext_sv asg c c1 v2;
      ext_wf c c1 g; ext_lval asg c c1 g;
      smux_sv_ok asg c1 g v1 v2;
      (match smux_sv c1 g v1 v2 with
       | Some (c2, _) ->
         ext_trans c c1 c2;
         ext_senv asg c1 c2 out
       | None -> ())
    | _ -> ()
#pop-options
