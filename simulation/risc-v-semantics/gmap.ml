open Datatypes
open Base
open Countable
open Numbers

type __ = Obj.t
let __ = let rec f _ = Obj.repr f in Obj.repr f

type 'a gmap_dep_ne =
| GNode001 of 'a gmap_dep_ne
| GNode010 of 'a
| GNode011 of 'a * 'a gmap_dep_ne
| GNode100 of 'a gmap_dep_ne
| GNode101 of 'a gmap_dep_ne * 'a gmap_dep_ne
| GNode110 of 'a gmap_dep_ne * 'a
| GNode111 of 'a gmap_dep_ne * 'a * 'a gmap_dep_ne

type 'a gmap_dep =
| GEmpty
| GNodes of 'a gmap_dep_ne

type ('k, 'a) gmap =
  'a gmap_dep
  (* singleton inductive, whose constructor was GMap *)

(** val gmap_dep_ne_case :
    'a1 gmap_dep_ne -> ('a1 gmap_dep -> (__ * 'a1) option -> 'a1 gmap_dep ->
    'a2) -> 'a2 **)

let gmap_dep_ne_case t f =
  match t with
  | GNode001 r -> f GEmpty None (GNodes r)
  | GNode010 x -> f GEmpty (Some (__, x)) GEmpty
  | GNode011 (x, r) -> f GEmpty (Some (__, x)) (GNodes r)
  | GNode100 l -> f (GNodes l) None GEmpty
  | GNode101 (l, r) -> f (GNodes l) None (GNodes r)
  | GNode110 (l, x) -> f (GNodes l) (Some (__, x)) GEmpty
  | GNode111 (l, x, r) -> f (GNodes l) (Some (__, x)) (GNodes r)

(** val gmap_dep_ne_lookup :
    Big_int_Z.big_int -> 'a1 gmap_dep_ne -> 'a1 option **)

let rec gmap_dep_ne_lookup i = function
| GNode001 r ->
  ((fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
     (fun i0 -> gmap_dep_ne_lookup i0 r)
     (fun _ -> None)
     (fun _ -> None)
     i)
| GNode010 x ->
  ((fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
     (fun _ -> None)
     (fun _ -> None)
     (fun _ -> Some x)
     i)
| GNode011 (x, r) ->
  ((fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
     (fun i0 -> gmap_dep_ne_lookup i0 r)
     (fun _ -> None)
     (fun _ -> Some x)
     i)
| GNode100 l ->
  ((fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
     (fun _ -> None)
     (fun i0 -> gmap_dep_ne_lookup i0 l)
     (fun _ -> None)
     i)
| GNode101 (l, r) ->
  ((fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
     (fun i0 -> gmap_dep_ne_lookup i0 r)
     (fun i0 -> gmap_dep_ne_lookup i0 l)
     (fun _ -> None)
     i)
| GNode110 (l, x) ->
  ((fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
     (fun _ -> None)
     (fun i0 -> gmap_dep_ne_lookup i0 l)
     (fun _ -> Some x)
     i)
| GNode111 (l, x, r) ->
  ((fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
     (fun i0 -> gmap_dep_ne_lookup i0 r)
     (fun i0 -> gmap_dep_ne_lookup i0 l)
     (fun _ -> Some x)
     i)

(** val gmap_dep_lookup : Big_int_Z.big_int -> 'a1 gmap_dep -> 'a1 option **)

let gmap_dep_lookup i = function
| GEmpty -> None
| GNodes t -> gmap_dep_ne_lookup i t

(** val gmap_lookup :
    ('a1, 'a1) coq_RelDecision -> 'a1 coq_Countable -> ('a1, 'a2, ('a1, 'a2)
    gmap) coq_Lookup **)

let gmap_lookup _ h k mt =
  gmap_dep_lookup (h.encode k) mt

(** val gmap_empty :
    ('a1, 'a1) coq_RelDecision -> 'a1 coq_Countable -> ('a1, 'a2) gmap
    coq_Empty **)

let gmap_empty _ _ =
  GEmpty

(** val gmap_dep_ne_singleton :
    Big_int_Z.big_int -> 'a1 -> 'a1 gmap_dep_ne **)

let rec gmap_dep_ne_singleton i x =
  (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
    (fun i0 -> GNode001 (gmap_dep_ne_singleton i0 x))
    (fun i0 -> GNode100 (gmap_dep_ne_singleton i0 x))
    (fun _ -> GNode010 x)
    i

(** val gmap_partial_alter_aux :
    (Big_int_Z.big_int -> __ -> 'a1 gmap_dep_ne -> 'a1 gmap_dep) -> ('a1
    option -> 'a1 option) -> Big_int_Z.big_int -> 'a1 gmap_dep -> 'a1 gmap_dep **)

let gmap_partial_alter_aux go f i = function
| GEmpty ->
  (match f None with
   | Some x -> GNodes (gmap_dep_ne_singleton i x)
   | None -> GEmpty)
| GNodes t -> go i __ t

(** val gmap_dep_ne_partial_alter :
    ('a1 option -> 'a1 option) -> Big_int_Z.big_int -> 'a1 gmap_dep_ne -> 'a1
    gmap_dep **)

let rec gmap_dep_ne_partial_alter f i = function
| GNode001 r ->
  ((fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
     (fun i0 ->
     match gmap_dep_ne_partial_alter f i0 r with
     | GEmpty -> GEmpty
     | GNodes r0 -> GNodes (GNode001 r0))
     (fun i0 ->
     match f None with
     | Some x0 ->
       let l = gmap_dep_ne_singleton i0 x0 in GNodes (GNode101 (l, r))
     | None -> GNodes (GNode001 r))
     (fun _ ->
     match f None with
     | Some a ->
       let p0 = (__, a) in let (_, x0) = p0 in GNodes (GNode011 (x0, r))
     | None -> GNodes (GNode001 r))
     i)
| GNode010 x0 ->
  ((fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
     (fun i0 ->
     match f None with
     | Some x1 ->
       let r = gmap_dep_ne_singleton i0 x1 in GNodes (GNode011 (x0, r))
     | None -> GNodes (GNode010 x0))
     (fun i0 ->
     match f None with
     | Some x1 ->
       let l = gmap_dep_ne_singleton i0 x1 in GNodes (GNode110 (l, x0))
     | None -> GNodes (GNode010 x0))
     (fun _ ->
     match f (Some x0) with
     | Some a -> let p0 = (__, a) in let (_, x1) = p0 in GNodes (GNode010 x1)
     | None -> GEmpty)
     i)
| GNode011 (x0, r) ->
  ((fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
     (fun i0 ->
     match gmap_dep_ne_partial_alter f i0 r with
     | GEmpty -> GNodes (GNode010 x0)
     | GNodes r0 -> GNodes (GNode011 (x0, r0)))
     (fun i0 ->
     match f None with
     | Some x1 ->
       let l = gmap_dep_ne_singleton i0 x1 in GNodes (GNode111 (l, x0, r))
     | None -> GNodes (GNode011 (x0, r)))
     (fun _ ->
     match f (Some x0) with
     | Some a ->
       let p0 = (__, a) in let (_, x1) = p0 in GNodes (GNode011 (x1, r))
     | None -> GNodes (GNode001 r))
     i)
| GNode100 l ->
  ((fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
     (fun i0 ->
     match f None with
     | Some x0 ->
       let r = gmap_dep_ne_singleton i0 x0 in GNodes (GNode101 (l, r))
     | None -> GNodes (GNode100 l))
     (fun i0 ->
     match gmap_dep_ne_partial_alter f i0 l with
     | GEmpty -> GEmpty
     | GNodes l0 -> GNodes (GNode100 l0))
     (fun _ ->
     match f None with
     | Some a ->
       let p0 = (__, a) in let (_, x0) = p0 in GNodes (GNode110 (l, x0))
     | None -> GNodes (GNode100 l))
     i)
| GNode101 (l, r) ->
  ((fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
     (fun i0 ->
     match gmap_dep_ne_partial_alter f i0 r with
     | GEmpty -> GNodes (GNode100 l)
     | GNodes r0 -> GNodes (GNode101 (l, r0)))
     (fun i0 ->
     match gmap_dep_ne_partial_alter f i0 l with
     | GEmpty -> GNodes (GNode001 r)
     | GNodes l0 -> GNodes (GNode101 (l0, r)))
     (fun _ ->
     match f None with
     | Some a ->
       let p0 = (__, a) in let (_, x0) = p0 in GNodes (GNode111 (l, x0, r))
     | None -> GNodes (GNode101 (l, r)))
     i)
| GNode110 (l, x0) ->
  ((fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
     (fun i0 ->
     match f None with
     | Some x1 ->
       let r = gmap_dep_ne_singleton i0 x1 in GNodes (GNode111 (l, x0, r))
     | None -> GNodes (GNode110 (l, x0)))
     (fun i0 ->
     match gmap_dep_ne_partial_alter f i0 l with
     | GEmpty -> GNodes (GNode010 x0)
     | GNodes l0 -> GNodes (GNode110 (l0, x0)))
     (fun _ ->
     match f (Some x0) with
     | Some a ->
       let p0 = (__, a) in let (_, x1) = p0 in GNodes (GNode110 (l, x1))
     | None -> GNodes (GNode100 l))
     i)
| GNode111 (l, x0, r) ->
  ((fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
     (fun i0 ->
     match gmap_dep_ne_partial_alter f i0 r with
     | GEmpty -> GNodes (GNode110 (l, x0))
     | GNodes r0 -> GNodes (GNode111 (l, x0, r0)))
     (fun i0 ->
     match gmap_dep_ne_partial_alter f i0 l with
     | GEmpty -> GNodes (GNode011 (x0, r))
     | GNodes l0 -> GNodes (GNode111 (l0, x0, r)))
     (fun _ ->
     match f (Some x0) with
     | Some a ->
       let p0 = (__, a) in let (_, x1) = p0 in GNodes (GNode111 (l, x1, r))
     | None -> GNodes (GNode101 (l, r)))
     i)

(** val gmap_dep_partial_alter :
    ('a1 option -> 'a1 option) -> Big_int_Z.big_int -> 'a1 gmap_dep -> 'a1
    gmap_dep **)

let gmap_dep_partial_alter f i x =
  gmap_partial_alter_aux (fun x0 _ -> gmap_dep_ne_partial_alter f x0) f i x

(** val gmap_partial_alter :
    ('a1, 'a1) coq_RelDecision -> 'a1 coq_Countable -> ('a1, 'a2, ('a1, 'a2)
    gmap) coq_PartialAlter **)

let gmap_partial_alter _ h f k pat =
  gmap_dep_partial_alter f (h.encode k) pat

(** val gmap_fold_aux :
    (Big_int_Z.big_int -> 'a2 -> 'a1 gmap_dep_ne -> 'a2) -> Big_int_Z.big_int
    -> 'a2 -> 'a1 gmap_dep -> 'a2 **)

let gmap_fold_aux go i y = function
| GEmpty -> y
| GNodes t -> go i y t

(** val gmap_dep_ne_fold :
    (Big_int_Z.big_int -> 'a1 -> 'a2 -> 'a2) -> Big_int_Z.big_int -> 'a2 ->
    'a1 gmap_dep_ne -> 'a2 **)

let rec gmap_dep_ne_fold f x x0 x1 =
  gmap_dep_ne_case x1 (fun ml mx mr ->
    gmap_fold_aux (fun x2 x3 x4 -> gmap_dep_ne_fold f x2 x3 x4)
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x)) x)
      (gmap_fold_aux (fun x2 x3 x4 -> gmap_dep_ne_fold f x2 x3 x4)
        (Big_int_Z.mult_int_big_int 2 x)
        (match mx with
         | Some p0 -> let (_, x2) = p0 in f (Pos.reverse x) x2 x0
         | None -> x0)
        ml)
      mr)

(** val gmap_dep_fold :
    (Big_int_Z.big_int -> 'a1 -> 'a2 -> 'a2) -> Big_int_Z.big_int -> 'a2 ->
    'a1 gmap_dep -> 'a2 **)

let gmap_dep_fold f =
  gmap_fold_aux (gmap_dep_ne_fold f)

(** val gmap_fold :
    ('a1, 'a1) coq_RelDecision -> 'a1 coq_Countable -> ('a1 -> 'a2 -> __ ->
    __) -> __ -> ('a1, 'a2) gmap -> __ **)

let gmap_fold _ h f y pat =
  gmap_dep_fold (fun i x ->
    match h.decode i with
    | Some k -> f k x
    | None -> id) Big_int_Z.unit_big_int y pat
