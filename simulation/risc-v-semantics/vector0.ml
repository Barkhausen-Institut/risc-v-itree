open Basics
open Fin
open Vector
open Base

let __ = let rec f _ = Obj.repr f in Obj.repr f

(** val vec_S_inv : int -> ('a1 -> 'a1 t -> 'a2) -> 'a1 t -> 'a2 **)

let vec_S_inv _ hcons = function
| Coq_nil -> Obj.magic () __ hcons
| Coq_cons (x, _, v0) -> hcons x v0

(** val vector_lookup_total : int -> (Fin.t, 'a1, 'a1 t) coq_LookupTotal **)

let rec vector_lookup_total _ = function
| F1 n -> vec_S_inv n (fun x _ -> x)
| FS (n, j) ->
  vec_S_inv n (fun _ v -> lookup_total (vector_lookup_total n) j v)

(** val fun_to_vec : int -> (Fin.t -> 'a1) -> 'a1 t **)

let rec fun_to_vec n f =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> Coq_nil)
    (fun n0 -> Coq_cons ((f (F1 n0)), n0,
    (fun_to_vec n0 (compose f (fun x -> FS (n0, x))))))
    n

(** val vinsert : int -> Fin.t -> 'a1 -> 'a1 t -> 'a1 t **)

let rec vinsert _ i x =
  match i with
  | F1 n0 -> vec_S_inv n0 (fun _ v -> Coq_cons (x, n0, v))
  | FS (n0, i0) ->
    vec_S_inv n0 (fun y v -> Coq_cons (y, n0, (vinsert n0 i0 x v)))
