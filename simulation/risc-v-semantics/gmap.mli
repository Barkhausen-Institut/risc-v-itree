open Datatypes
open Base
open Countable
open Numbers

type __ = Obj.t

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

val gmap_dep_ne_case :
  'a1 gmap_dep_ne -> ('a1 gmap_dep -> (__ * 'a1) option -> 'a1 gmap_dep ->
  'a2) -> 'a2

val gmap_dep_ne_lookup : Big_int_Z.big_int -> 'a1 gmap_dep_ne -> 'a1 option

val gmap_dep_lookup : Big_int_Z.big_int -> 'a1 gmap_dep -> 'a1 option

val gmap_lookup :
  ('a1, 'a1) coq_RelDecision -> 'a1 coq_Countable -> ('a1, 'a2, ('a1, 'a2)
  gmap) coq_Lookup

val gmap_empty :
  ('a1, 'a1) coq_RelDecision -> 'a1 coq_Countable -> ('a1, 'a2) gmap coq_Empty

val gmap_dep_ne_singleton : Big_int_Z.big_int -> 'a1 -> 'a1 gmap_dep_ne

val gmap_partial_alter_aux :
  (Big_int_Z.big_int -> __ -> 'a1 gmap_dep_ne -> 'a1 gmap_dep) -> ('a1 option
  -> 'a1 option) -> Big_int_Z.big_int -> 'a1 gmap_dep -> 'a1 gmap_dep

val gmap_dep_ne_partial_alter :
  ('a1 option -> 'a1 option) -> Big_int_Z.big_int -> 'a1 gmap_dep_ne -> 'a1
  gmap_dep

val gmap_dep_partial_alter :
  ('a1 option -> 'a1 option) -> Big_int_Z.big_int -> 'a1 gmap_dep -> 'a1
  gmap_dep

val gmap_partial_alter :
  ('a1, 'a1) coq_RelDecision -> 'a1 coq_Countable -> ('a1, 'a2, ('a1, 'a2)
  gmap) coq_PartialAlter

val gmap_fold_aux :
  (Big_int_Z.big_int -> 'a2 -> 'a1 gmap_dep_ne -> 'a2) -> Big_int_Z.big_int
  -> 'a2 -> 'a1 gmap_dep -> 'a2

val gmap_dep_ne_fold :
  (Big_int_Z.big_int -> 'a1 -> 'a2 -> 'a2) -> Big_int_Z.big_int -> 'a2 -> 'a1
  gmap_dep_ne -> 'a2

val gmap_dep_fold :
  (Big_int_Z.big_int -> 'a1 -> 'a2 -> 'a2) -> Big_int_Z.big_int -> 'a2 -> 'a1
  gmap_dep -> 'a2

val gmap_fold :
  ('a1, 'a1) coq_RelDecision -> 'a1 coq_Countable -> ('a1 -> 'a2 -> __ -> __)
  -> __ -> ('a1, 'a2) gmap -> __
