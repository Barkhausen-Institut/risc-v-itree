open BinInt
open Binary
open SpecFloat

val join_bits :
  Big_int_Z.big_int -> Big_int_Z.big_int -> bool -> Big_int_Z.big_int ->
  Big_int_Z.big_int -> Big_int_Z.big_int

val split_bits :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
  (bool * Big_int_Z.big_int) * Big_int_Z.big_int

val bits_of_binary_float :
  Big_int_Z.big_int -> Big_int_Z.big_int -> binary_float -> Big_int_Z.big_int

val binary_float_of_bits_aux :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int -> full_float

val binary_float_of_bits :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int -> binary_float

type binary32 = binary_float

val b32_of_bits : Big_int_Z.big_int -> binary32

val bits_of_b32 : binary32 -> Big_int_Z.big_int
