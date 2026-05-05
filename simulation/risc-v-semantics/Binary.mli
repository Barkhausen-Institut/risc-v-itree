open BinarySingleNaN
open Datatypes

type full_float =
| F754_zero of bool
| F754_infinity of bool
| F754_nan of bool * Big_int_Z.big_int
| F754_finite of bool * Big_int_Z.big_int * Big_int_Z.big_int

type binary_float =
| B754_zero of bool
| B754_infinity of bool
| B754_nan of bool * Big_int_Z.big_int
| B754_finite of bool * Big_int_Z.big_int * Big_int_Z.big_int

val coq_B2BSN :
  Big_int_Z.big_int -> Big_int_Z.big_int -> binary_float ->
  BinarySingleNaN.binary_float

val coq_FF2B :
  Big_int_Z.big_int -> Big_int_Z.big_int -> full_float -> binary_float

val coq_Bsign : Big_int_Z.big_int -> Big_int_Z.big_int -> binary_float -> bool

val is_finite : Big_int_Z.big_int -> Big_int_Z.big_int -> binary_float -> bool

val is_nan : Big_int_Z.big_int -> Big_int_Z.big_int -> binary_float -> bool

val get_nan_pl :
  Big_int_Z.big_int -> Big_int_Z.big_int -> binary_float -> Big_int_Z.big_int

val build_nan :
  Big_int_Z.big_int -> Big_int_Z.big_int -> binary_float -> binary_float

val coq_BSN2B :
  Big_int_Z.big_int -> Big_int_Z.big_int -> binary_float ->
  BinarySingleNaN.binary_float -> binary_float

val coq_BSN2B' :
  Big_int_Z.big_int -> Big_int_Z.big_int -> BinarySingleNaN.binary_float ->
  binary_float

val coq_Bopp :
  Big_int_Z.big_int -> Big_int_Z.big_int -> (binary_float -> binary_float) ->
  binary_float -> binary_float

val coq_Babs :
  Big_int_Z.big_int -> Big_int_Z.big_int -> (binary_float -> binary_float) ->
  binary_float -> binary_float

val coq_Bcompare :
  Big_int_Z.big_int -> Big_int_Z.big_int -> binary_float -> binary_float ->
  comparison option

val coq_Bmult :
  Big_int_Z.big_int -> Big_int_Z.big_int -> (binary_float -> binary_float ->
  binary_float) -> mode -> binary_float -> binary_float -> binary_float

val binary_normalize :
  Big_int_Z.big_int -> Big_int_Z.big_int -> mode -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> bool -> binary_float

val coq_Bplus :
  Big_int_Z.big_int -> Big_int_Z.big_int -> (binary_float -> binary_float ->
  binary_float) -> mode -> binary_float -> binary_float -> binary_float

val coq_Bminus :
  Big_int_Z.big_int -> Big_int_Z.big_int -> (binary_float -> binary_float ->
  binary_float) -> mode -> binary_float -> binary_float -> binary_float

val coq_Bfma :
  Big_int_Z.big_int -> Big_int_Z.big_int -> (binary_float -> binary_float ->
  binary_float -> binary_float) -> mode -> binary_float -> binary_float ->
  binary_float -> binary_float

val coq_Bdiv :
  Big_int_Z.big_int -> Big_int_Z.big_int -> (binary_float -> binary_float ->
  binary_float) -> mode -> binary_float -> binary_float -> binary_float

val coq_Bsqrt :
  Big_int_Z.big_int -> Big_int_Z.big_int -> (binary_float -> binary_float) ->
  mode -> binary_float -> binary_float

val coq_Btrunc :
  Big_int_Z.big_int -> Big_int_Z.big_int -> binary_float -> Big_int_Z.big_int
