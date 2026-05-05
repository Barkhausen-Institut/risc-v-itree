open BinInt
open Defs
open Zaux

val coq_Falign :
  radix -> float -> float ->
  (Big_int_Z.big_int * Big_int_Z.big_int) * Big_int_Z.big_int

val coq_Fplus : radix -> float -> float -> float

val coq_Fmult : radix -> float -> float -> float
