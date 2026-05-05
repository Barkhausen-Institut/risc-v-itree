open BinInt
open BinPos
open Bool
open Datatypes
open Defs
open Operations
open Round
open SpecFloat
open Zaux

type binary_float =
| B754_zero of bool
| B754_infinity of bool
| B754_nan
| B754_finite of bool * Big_int_Z.big_int * Big_int_Z.big_int

val coq_SF2B :
  Big_int_Z.big_int -> Big_int_Z.big_int -> spec_float -> binary_float

val coq_B2SF :
  Big_int_Z.big_int -> Big_int_Z.big_int -> binary_float -> spec_float

val coq_Bsign : Big_int_Z.big_int -> Big_int_Z.big_int -> binary_float -> bool

val coq_Bcompare :
  Big_int_Z.big_int -> Big_int_Z.big_int -> binary_float -> binary_float ->
  comparison option

type mode =
| Coq_mode_NE
| Coq_mode_ZR
| Coq_mode_DN
| Coq_mode_UP
| Coq_mode_NA

val choice_mode :
  mode -> bool -> Big_int_Z.big_int -> location -> Big_int_Z.big_int

val overflow_to_inf : mode -> bool -> bool

val binary_overflow :
  Big_int_Z.big_int -> Big_int_Z.big_int -> mode -> bool -> spec_float

val binary_fit_aux :
  Big_int_Z.big_int -> Big_int_Z.big_int -> mode -> bool -> Big_int_Z.big_int
  -> Big_int_Z.big_int -> spec_float

val binary_round_aux :
  Big_int_Z.big_int -> Big_int_Z.big_int -> mode -> bool -> Big_int_Z.big_int
  -> Big_int_Z.big_int -> location -> spec_float

val coq_Bmult :
  Big_int_Z.big_int -> Big_int_Z.big_int -> mode -> binary_float ->
  binary_float -> binary_float

val shl_align_fexp :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> Big_int_Z.big_int * Big_int_Z.big_int

val binary_round :
  Big_int_Z.big_int -> Big_int_Z.big_int -> mode -> bool -> Big_int_Z.big_int
  -> Big_int_Z.big_int -> spec_float

val binary_normalize :
  Big_int_Z.big_int -> Big_int_Z.big_int -> mode -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> bool -> binary_float

val coq_Fplus_naive :
  bool -> Big_int_Z.big_int -> Big_int_Z.big_int -> bool -> Big_int_Z.big_int
  -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

val coq_Bplus :
  Big_int_Z.big_int -> Big_int_Z.big_int -> mode -> binary_float ->
  binary_float -> binary_float

val coq_Bminus :
  Big_int_Z.big_int -> Big_int_Z.big_int -> mode -> binary_float ->
  binary_float -> binary_float

val coq_Bfma_szero :
  Big_int_Z.big_int -> Big_int_Z.big_int -> mode -> binary_float ->
  binary_float -> binary_float -> bool

val coq_Bfma :
  Big_int_Z.big_int -> Big_int_Z.big_int -> mode -> binary_float ->
  binary_float -> binary_float -> binary_float

val coq_Bdiv :
  Big_int_Z.big_int -> Big_int_Z.big_int -> mode -> binary_float ->
  binary_float -> binary_float

val coq_Bsqrt :
  Big_int_Z.big_int -> Big_int_Z.big_int -> mode -> binary_float ->
  binary_float

val coq_SFnearbyint_binary_aux :
  Big_int_Z.big_int -> mode -> bool -> Big_int_Z.big_int -> Big_int_Z.big_int
  -> Big_int_Z.big_int

val coq_Btrunc :
  Big_int_Z.big_int -> Big_int_Z.big_int -> binary_float -> Big_int_Z.big_int
