open BinInt
open BinNat
open BinPos
open Base

module Nat :
 sig
  val eq_dec : (int, int) coq_RelDecision

  val lt_dec : (int, int) coq_RelDecision
 end

module Pos :
 sig
  val eq_dec : (Big_int_Z.big_int, Big_int_Z.big_int) coq_RelDecision

  val reverse_go : Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int

  val reverse : Big_int_Z.big_int -> Big_int_Z.big_int
 end

module N :
 sig
  val eq_dec : (Big_int_Z.big_int, Big_int_Z.big_int) coq_RelDecision
 end

module Z :
 sig
  val eq_dec : (Big_int_Z.big_int, Big_int_Z.big_int) coq_RelDecision
 end
