
type radix =
  Big_int_Z.big_int
  (* singleton inductive, whose constructor was Build_radix *)

(** val radix2 : radix **)

let radix2 =
  (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
