open BinNat
open BinPos
open Fin
open Base
open Fin0
open Numbers
open Option

type 'a coq_Countable = { encode : ('a -> Big_int_Z.big_int);
                          decode : (Big_int_Z.big_int -> 'a option) }

val inj_countable :
  ('a1, 'a1) coq_RelDecision -> 'a1 coq_Countable -> ('a2, 'a2)
  coq_RelDecision -> ('a2 -> 'a1) -> ('a1 -> 'a2 option) -> 'a2 coq_Countable

val coq_N_countable : Big_int_Z.big_int coq_Countable

val coq_Z_countable : Big_int_Z.big_int coq_Countable

val nat_countable : int coq_Countable

val fin_countable : int -> t coq_Countable
