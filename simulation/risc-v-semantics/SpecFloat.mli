open Datatypes
open IntDef
open PosDef

type spec_float =
| S754_zero of bool
| S754_infinity of bool
| S754_nan
| S754_finite of bool * Big_int_Z.big_int * Big_int_Z.big_int

val emin : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

val fexp :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int

val digits2_pos : Big_int_Z.big_int -> Big_int_Z.big_int

val coq_Zdigits2 : Big_int_Z.big_int -> Big_int_Z.big_int

val iter_pos : ('a1 -> 'a1) -> Big_int_Z.big_int -> 'a1 -> 'a1

type location =
| Coq_loc_Exact
| Coq_loc_Inexact of comparison

type shr_record = { shr_m : Big_int_Z.big_int; shr_r : bool; shr_s : bool }

val shr_1 : shr_record -> shr_record

val loc_of_shr_record : shr_record -> location

val shr_record_of_loc : Big_int_Z.big_int -> location -> shr_record

val shr :
  shr_record -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  shr_record * Big_int_Z.big_int

val shr_fexp :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> location -> shr_record * Big_int_Z.big_int

val shl_align :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int * Big_int_Z.big_int

val coq_SFcompare : spec_float -> spec_float -> comparison option

val cond_Zopp : bool -> Big_int_Z.big_int -> Big_int_Z.big_int

val new_location_even : Big_int_Z.big_int -> Big_int_Z.big_int -> location

val new_location_odd : Big_int_Z.big_int -> Big_int_Z.big_int -> location

val new_location : Big_int_Z.big_int -> Big_int_Z.big_int -> location

val coq_SFdiv_core_binary :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  (Big_int_Z.big_int * Big_int_Z.big_int) * location

val coq_SFsqrt_core_binary :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> (Big_int_Z.big_int * Big_int_Z.big_int) * location
