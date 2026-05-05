open Basics
open Fin
open Vector
open Base

val vec_S_inv : int -> ('a1 -> 'a1 t -> 'a2) -> 'a1 t -> 'a2

val vector_lookup_total : int -> (Fin.t, 'a1, 'a1 t) coq_LookupTotal

val fun_to_vec : int -> (Fin.t -> 'a1) -> 'a1 t

val vinsert : int -> Fin.t -> 'a1 -> 'a1 t -> 'a1 t
