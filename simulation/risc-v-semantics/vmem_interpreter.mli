open Basics0
open BinNat
open CategoryOps
open Datatypes
open Fin
open Function
open ITreeDefinition
open PageTableWalk
open SATP
open State
open Subevent
open Translation
open VMConfig
open Vector
open Arch
open Data
open Gmap
open Register
open Stdpp_impl
open Vec_interpreter

type __ = Obj.t

module VMem_Interpreter :
 functor (Coq_a:Coq_config) ->
 sig
  module Coq_vec_interp :
   sig
    module Coq_state_mod :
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
        bv -> bv -> (Fin.t -> bv) -> bv -> bv -> bv -> Big_int_Z.big_int ->
        state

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

    module Coq_events :
     sig
      type regidx = Fin.t

      type 'x coq_ProcessorE =
      | RegRead of regidx
      | RegWrite of regidx * bv
      | FPRegRead of regidx
      | FPRegWrite of regidx * bv
      | NextPCWrite of bv
      | NextPCRead
      | PCRead
      | PCWrite of bv
      | CSRRead of bv
      | CSRWrite of bv * bv
      | PrivRead
      | PrivWrite of Big_int_Z.big_int

      type 'x coq_VMemE =
      | VMemRead of bv * bv * coq_WIDTH * bool
      | VMemWrite of bv * bv * coq_WIDTH * bv * bool
      | VMemInstrFetch of bv

      type 'x coq_VMemAddrE =
      | VMemReadAddr of bv * bv * coq_WIDTH * Events.coq_AccessType * 
         bool * bool * bool
      | VMemWriteAddr of bv * bv * coq_WIDTH * bv * Events.coq_AccessType
         * bool * bool * bool
      | VMemAddrInstrFetch of bv
     end

    type 'a stateT = (Coq_state_mod.state, (__, __) itree, 'a) Monads.stateT

    type regidx = reg_id

    val check_csr_privilege : Big_int_Z.big_int -> Coq_state_mod.state -> bool

    val read_fcsr_internal : Coq_state_mod.state -> Big_int_Z.big_int

    val read_csr : Big_int_Z.big_int -> Coq_state_mod.state -> bv

    val write_csr :
      Big_int_Z.big_int -> bv -> Coq_state_mod.state -> Coq_state_mod.state

    val processor_event_handler :
      'a1 Coq_events.coq_ProcessorE -> (Coq_state_mod.state, (__, __) itree,
      'a1) Monads.stateT

    val width_to_bytes : coq_WIDTH -> Big_int_Z.big_int

    val is_aligned : Big_int_Z.big_int -> coq_WIDTH -> bool

    val read_byte : Big_int_Z.big_int -> Coq_state_mod.state -> bv option

    val read_half : Big_int_Z.big_int -> Coq_state_mod.state -> bv option

    val read_word : Big_int_Z.big_int -> Coq_state_mod.state -> bv option

    val read_doubleword :
      Big_int_Z.big_int -> Coq_state_mod.state -> bv option

    val write_byte :
      Big_int_Z.big_int -> bv -> Coq_state_mod.state -> Coq_state_mod.state

    val write_half :
      Big_int_Z.big_int -> bv -> Coq_state_mod.state -> Coq_state_mod.state

    val write_word :
      Big_int_Z.big_int -> bv -> Coq_state_mod.state -> Coq_state_mod.state

    val write_doubleword :
      Big_int_Z.big_int -> bv -> Coq_state_mod.state -> Coq_state_mod.state

    val coq_N_to_privilege : Big_int_Z.big_int -> coq_Privilege

    val pmem_event_handler :
      Big_int_Z.big_int -> 'a1 Events.coq_PMemE -> (Coq_state_mod.state, (__,
      __) itree, 'a1) Monads.stateT
   end

  module Coq_state_mod :
   sig
    type regidx = Fin.t

    type state = Coq_vec_interp.Coq_state_mod.state = { pc : bv;
                                                        next_pc : bv;
                                                        gp_regs : bv t;
                                                        fp_regs : (regidx,
                                                                  bv) gmap;
                                                        zero : bv;
                                                        memory : (Big_int_Z.big_int,
                                                                 bv) gmap;
                                                        satp : bv;
                                                        mstatus : bv;
                                                        priv : Big_int_Z.big_int;
                                                        reservation : 
                                                        (Big_int_Z.big_int * coq_WIDTH)
                                                        option;
                                                        csrs : (Big_int_Z.big_int,
                                                               bv) gmap }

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
      bv -> bv -> (Fin.t -> bv) -> bv -> bv -> bv -> Big_int_Z.big_int ->
      state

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

  module Coq_events :
   sig
    type regidx = Fin.t

    type 'x coq_ProcessorE = 'x Coq_vec_interp.Coq_events.coq_ProcessorE =
    | RegRead of regidx
    | RegWrite of regidx * bv
    | FPRegRead of regidx
    | FPRegWrite of regidx * bv
    | NextPCWrite of bv
    | NextPCRead
    | PCRead
    | PCWrite of bv
    | CSRRead of bv
    | CSRWrite of bv * bv
    | PrivRead
    | PrivWrite of Big_int_Z.big_int

    type 'x coq_VMemE = 'x Coq_vec_interp.Coq_events.coq_VMemE =
    | VMemRead of bv * bv * coq_WIDTH * bool
    | VMemWrite of bv * bv * coq_WIDTH * bv * bool
    | VMemInstrFetch of bv

    type 'x coq_VMemAddrE = 'x Coq_vec_interp.Coq_events.coq_VMemAddrE =
    | VMemReadAddr of bv * bv * coq_WIDTH * Events.coq_AccessType * bool
       * bool * bool
    | VMemWriteAddr of bv * bv * coq_WIDTH * bv * Events.coq_AccessType
       * bool * bool * bool
    | VMemAddrInstrFetch of bv
   end

  type state = Coq_state_mod.state

  type ('e, 'x) stateT = (state, ('e, __) itree, 'x) Monads.stateT

  type regidx = reg_id

  val processor_event_handler :
    'a1 Coq_vec_interp.Coq_events.coq_ProcessorE ->
    (Coq_vec_interp.Coq_state_mod.state, (__, __) itree, 'a1) Monads.stateT

  val canonical_mode : vm_mode

  val canonical_vm_cfg : coq_VMConfig

  val coq_N_to_privilege : Big_int_Z.big_int -> coq_Privilege

  val satp_bv_to_mode_size : vm_mode -> bv -> bv

  val addr_bv_to_vaddr_size : vm_mode -> coq_VMConfig -> bv -> bv

  val vmemaddr_event_handler :
    vm_mode -> coq_VMConfig -> 'a1 Coq_events.coq_VMemAddrE -> (state, (__
    Events.coq_PMemE, __) itree, 'a1) Monads.stateT

  val vmem_event_handler :
    'a1 Coq_events.coq_VMemE -> (state, (__ Coq_events.coq_VMemAddrE, __)
    itree, 'a1) Monads.stateT

  val combined_vmem_handler :
    vm_mode -> coq_VMConfig -> 'a1 Coq_events.coq_VMemE -> (state, (__, __)
    itree, 'a1) Monads.stateT
 end
