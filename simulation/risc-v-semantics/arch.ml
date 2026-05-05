open BinNat
open Fin

module type Coq_config =
 sig
  val num_regs : int

  val coq_XLEN : Big_int_Z.big_int

  val coq_ILEN : Big_int_Z.big_int
 end

type reg_id = t

type coq_WIDTH =
| Byte
| Half
| Word
| Doubleword

(** val width_to_bytes : coq_WIDTH -> Big_int_Z.big_int **)

let width_to_bytes = function
| Byte -> Big_int_Z.unit_big_int
| Half -> (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
| Word ->
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    Big_int_Z.unit_big_int))
| Doubleword ->
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))

(** val width_to_bits : coq_WIDTH -> Big_int_Z.big_int **)

let width_to_bits w =
  N.mul (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))) (width_to_bytes w)

type coq_ExecResult =
| Retire_Success
| Illegal_Instruction

type 't coq_Result =
| Ok of 't
| Err of coq_ExecResult
