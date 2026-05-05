open BinInt
open BinNat
open Fin
open RecordSet
open Vector
open Arch
open Base
open Countable
open Data
open Decidable
open Fin0
open Fin_maps
open Gmap
open Numbers
open Register
open Stdpp_impl
open Vector0

module State :
 functor (Coq_a:Coq_config) ->
 sig
  type regidx = Fin.t

  type state = { pc : bv; next_pc : bv; gp_regs : bv t;
                 fp_regs : (regidx, bv) gmap; zero : bv;
                 memory : (Big_int_Z.big_int, bv) gmap; satp : bv;
                 mstatus : bv; priv : Big_int_Z.big_int;
                 reservation : (Big_int_Z.big_int * coq_WIDTH) option;
                 csrs : (Big_int_Z.big_int, bv) gmap }

  val pc : state -> bv

  val next_pc : state -> bv

  val gp_regs : state -> bv t

  val fp_regs : state -> (regidx, bv) gmap

  val zero : state -> bv

  val memory : state -> (Big_int_Z.big_int, bv) gmap

  val satp : state -> bv

  val mstatus : state -> bv

  val priv : state -> Big_int_Z.big_int

  val reservation : state -> (Big_int_Z.big_int * coq_WIDTH) option

  val csrs : state -> (Big_int_Z.big_int, bv) gmap

  val coq_RiscVBaseRegs : (regidx, state, bv) coq_BaseRegisters

  val initial_regs :
    bv -> bv -> (Fin.t -> bv) -> bv -> bv -> bv -> Big_int_Z.big_int -> state

  val csr_read : Big_int_Z.big_int -> state -> bv option

  val csr_write : Big_int_Z.big_int -> bv -> state -> state

  val get_fp : regidx -> state -> bv

  val set_fp : regidx -> bv -> state -> state

  val csr_min_priv : Big_int_Z.big_int -> Big_int_Z.big_int

  val csr_is_readonly : Big_int_Z.big_int -> bool

  val reg' : int -> regidx

  val get_mxr : state -> bool

  val get_sum : state -> bool

  val get_satp : state -> bv

  val get_priv : state -> Big_int_Z.big_int

  val get_vm_mode : state -> Big_int_Z.big_int

  val get_reservation : state -> (Big_int_Z.big_int * coq_WIDTH) option

  val set_reservation : Big_int_Z.big_int -> coq_WIDTH -> state -> state

  val clear_reservation : state -> state

  val check_reservation : Big_int_Z.big_int -> coq_WIDTH -> state -> bool

  val fin_eq : int -> Fin.t -> Fin.t -> bool
 end
