open Basics0
open Fin
open ITreeDefinition
open PageTableWalk
open Sum
open VMConfig
open Vector
open Arch
open Base_insts1
open Base_insts3
open Base_insts
open Base_insts0
open Base_insts2
open Data
open Fp_ops
open Gmap
open Instruction
open Register
open Vmem_interpreter

type __ = Obj.t

module RISCV64 :
 sig
  val num_regs : int

  val coq_XLEN : Big_int_Z.big_int

  val coq_ILEN : Big_int_Z.big_int
 end

module RV64I_interp :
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

module RV64I_step :
 sig
  module Coq_instr_mod :
   sig
    module Coq_base_inst :
     sig
      val coq_XLEN_BYTES : coq_WIDTH

      type regidx = Fin.t

      module Coq_events :
       sig
        type regidx = Fin.t

        type 'x coq_ProcessorE = 'x RV64I_interp.Coq_vec_interp.Coq_events.coq_ProcessorE =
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

        type 'x coq_VMemE = 'x RV64I_interp.Coq_vec_interp.Coq_events.coq_VMemE =
        | VMemRead of bv * bv * coq_WIDTH * bool
        | VMemWrite of bv * bv * coq_WIDTH * bv * bool
        | VMemInstrFetch of bv

        type 'x coq_VMemAddrE = 'x RV64I_interp.Coq_vec_interp.Coq_events.coq_VMemAddrE =
        | VMemReadAddr of bv * bv * coq_WIDTH * Events.coq_AccessType * 
           bool * bool * bool
        | VMemWriteAddr of bv * bv * coq_WIDTH * bv * Events.coq_AccessType
           * bool * bool * bool
        | VMemAddrInstrFetch of bv
       end

      val coq_ITYPE_aux :
        coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx -> (bv ->
        bv -> bv) -> ((__ Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE,
        __) sum1, coq_ExecResult) itree

      val exec_ITYPE :
        coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx ->
        itype_op_type -> ((__ Coq_events.coq_ProcessorE, __
        Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

      val coq_RTYPE_aux :
        coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
        Coq_events.regidx -> (bv -> bv -> bv) -> ((__
        Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree

      val exec_RTYPE :
        coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
        Coq_events.regidx -> rtype_op_type -> ((__ Coq_events.coq_ProcessorE,
        __ Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

      val jump_to :
        coq_BitVec -> bv -> ((__ Coq_events.coq_ProcessorE, __
        Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

      val exec_BType :
        coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx ->
        btype_op_type -> ((__ Coq_events.coq_ProcessorE, __
        Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

      val exec_UType :
        coq_BitVec -> bv -> Coq_events.regidx -> ui_op_type -> ((__
        Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree

      val exec_SHIFTIOP :
        coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx ->
        shifti_op_type -> ((__ Coq_events.coq_ProcessorE, __
        Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

      val exec_JALOP :
        coq_BitVec -> bv -> Coq_events.regidx -> ((__
        Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree

      val exec_JALROP :
        coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx -> ((__
        Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree

      val exec_ADDIWOP :
        coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx -> ((__
        Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree

      val coq_RTYPEW_aux :
        coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
        Coq_events.regidx -> (bv -> bv -> bv) -> ((__
        Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree

      val exec_RTYPEW :
        coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
        Coq_events.regidx -> rtypew_op_type -> ((__
        Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree

      val exec_LOAD :
        coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx -> bool ->
        coq_WIDTH -> ((__ Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE,
        __) sum1, coq_ExecResult) itree

      val exec_STORE :
        coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx ->
        coq_WIDTH -> ((__ Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE,
        __) sum1, coq_ExecResult) itree

      val exec_MRET :
        coq_BitVec -> ((__ Coq_events.coq_ProcessorE, __
        Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

      val exec_FENCE :
        coq_BitVec -> bv -> bv -> ((__ Coq_events.coq_ProcessorE, __
        Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree
     end

    module Coq_m_inst :
     sig
      type regidx = Fin.t

      module Coq_events :
       sig
        type regidx = Fin.t

        type 'x coq_ProcessorE = 'x RV64I_interp.Coq_vec_interp.Coq_events.coq_ProcessorE =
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

        type 'x coq_VMemE = 'x RV64I_interp.Coq_vec_interp.Coq_events.coq_VMemE =
        | VMemRead of bv * bv * coq_WIDTH * bool
        | VMemWrite of bv * bv * coq_WIDTH * bv * bool
        | VMemInstrFetch of bv

        type 'x coq_VMemAddrE = 'x RV64I_interp.Coq_vec_interp.Coq_events.coq_VMemAddrE =
        | VMemReadAddr of bv * bv * coq_WIDTH * Events.coq_AccessType * 
           bool * bool * bool
        | VMemWriteAddr of bv * bv * coq_WIDTH * bv * Events.coq_AccessType
           * bool * bool * bool
        | VMemAddrInstrFetch of bv
       end

      val coq_DOUBLE_XLEN : Big_int_Z.big_int

      val is_zero : coq_BitVec -> bv -> bool

      val is_signed_div_overflow : coq_BitVec -> bv -> bv -> bool

      val mulh_signed : coq_BitVec -> bv -> bv -> bv

      val mulhsu_signed_unsigned : coq_BitVec -> bv -> bv -> bv

      val mulhu_unsigned : coq_BitVec -> bv -> bv -> bv

      val exec_MTYPE :
        coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
        Coq_events.regidx -> mtype_op_type -> ((__ Coq_events.coq_ProcessorE,
        __ Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

      val is_signed_div_overflow_32 : coq_BitVec -> bv -> bv -> bool

      val is_zero_32 : coq_BitVec -> bv -> bool

      val exec_MTYPEW :
        coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
        Coq_events.regidx -> mtypew_op_type -> ((__
        Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree
     end

    module Coq_a_inst :
     sig
      type regidx = Fin.t

      module Coq_events :
       sig
        type regidx = Fin.t

        type 'x coq_ProcessorE = 'x RV64I_interp.Coq_vec_interp.Coq_events.coq_ProcessorE =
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

        type 'x coq_VMemE = 'x RV64I_interp.Coq_vec_interp.Coq_events.coq_VMemE =
        | VMemRead of bv * bv * coq_WIDTH * bool
        | VMemWrite of bv * bv * coq_WIDTH * bv * bool
        | VMemInstrFetch of bv

        type 'x coq_VMemAddrE = 'x RV64I_interp.Coq_vec_interp.Coq_events.coq_VMemAddrE =
        | VMemReadAddr of bv * bv * coq_WIDTH * Events.coq_AccessType * 
           bool * bool * bool
        | VMemWriteAddr of bv * bv * coq_WIDTH * bv * Events.coq_AccessType
           * bool * bool * bool
        | VMemAddrInstrFetch of bv
       end

      val zero_offset : coq_BitVec -> bv

      val bv_mins : coq_BitVec -> bv -> bv -> bv

      val bv_maxs : coq_BitVec -> bv -> bv -> bv

      val bv_minu : coq_BitVec -> bv -> bv -> bv

      val bv_maxu : coq_BitVec -> bv -> bv -> bv

      val bv_mins_32 : coq_BitVec -> bv -> bv -> bv

      val bv_maxs_32 : coq_BitVec -> bv -> bv -> bv

      val bv_minu_32 : coq_BitVec -> bv -> bv -> bv

      val bv_maxu_32 : coq_BitVec -> bv -> bv -> bv

      val sign_extend_load : coq_BitVec -> coq_WIDTH -> bv -> bv

      val amo_op_word : coq_BitVec -> amo_op_type -> bv -> bv -> bv

      val amo_op_dword : coq_BitVec -> amo_op_type -> bv -> bv -> bv

      val exec_LR :
        coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> coq_WIDTH ->
        bool -> bool -> ((__ Coq_events.coq_ProcessorE, __
        Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

      val exec_SC :
        coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
        Coq_events.regidx -> coq_WIDTH -> bool -> bool -> ((__
        Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree

      val exec_AMO :
        coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
        Coq_events.regidx -> coq_WIDTH -> bool -> bool -> amo_op_type -> ((__
        Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree

      val exec_ATYPE :
        coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
        Coq_events.regidx -> coq_WIDTH -> bool -> bool -> amo_op_type -> ((__
        Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree
     end

    module Coq_zicsr_inst :
     sig
      type regidx = Fin.t

      module Coq_events :
       sig
        type regidx = Fin.t

        type 'x coq_ProcessorE = 'x RV64I_interp.Coq_vec_interp.Coq_events.coq_ProcessorE =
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

        type 'x coq_VMemE = 'x RV64I_interp.Coq_vec_interp.Coq_events.coq_VMemE =
        | VMemRead of bv * bv * coq_WIDTH * bool
        | VMemWrite of bv * bv * coq_WIDTH * bv * bool
        | VMemInstrFetch of bv

        type 'x coq_VMemAddrE = 'x RV64I_interp.Coq_vec_interp.Coq_events.coq_VMemAddrE =
        | VMemReadAddr of bv * bv * coq_WIDTH * Events.coq_AccessType * 
           bool * bool * bool
        | VMemWriteAddr of bv * bv * coq_WIDTH * bv * Events.coq_AccessType
           * bool * bool * bool
        | VMemAddrInstrFetch of bv
       end

      val exec_CSRRW :
        coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx -> ((__
        Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree

      val exec_CSRRS :
        coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx -> ((__
        Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree

      val exec_CSRRC :
        coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx -> ((__
        Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree

      val exec_CSRRWI :
        coq_BitVec -> bv -> bv -> Coq_events.regidx -> ((__
        Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree

      val exec_CSRRSI :
        coq_BitVec -> bv -> bv -> Coq_events.regidx -> ((__
        Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree

      val exec_CSRRCI :
        coq_BitVec -> bv -> bv -> Coq_events.regidx -> ((__
        Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree

      val exec_CSRTYPE :
        coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx ->
        csrtype_op_type -> ((__ Coq_events.coq_ProcessorE, __
        Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

      val exec_CSRITYPE :
        coq_BitVec -> bv -> bv -> Coq_events.regidx -> csritype_op_type ->
        ((__ Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree
     end

    module Coq_f_inst :
     sig
      type regidx = Fin.t

      module Coq_events :
       sig
        type regidx = Fin.t

        type 'x coq_ProcessorE = 'x RV64I_interp.Coq_vec_interp.Coq_events.coq_ProcessorE =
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

        type 'x coq_VMemE = 'x RV64I_interp.Coq_vec_interp.Coq_events.coq_VMemE =
        | VMemRead of bv * bv * coq_WIDTH * bool
        | VMemWrite of bv * bv * coq_WIDTH * bv * bool
        | VMemInstrFetch of bv

        type 'x coq_VMemAddrE = 'x RV64I_interp.Coq_vec_interp.Coq_events.coq_VMemAddrE =
        | VMemReadAddr of bv * bv * coq_WIDTH * Events.coq_AccessType * 
           bool * bool * bool
        | VMemWriteAddr of bv * bv * coq_WIDTH * bv * Events.coq_AccessType
           * bool * bool * bool
        | VMemAddrInstrFetch of bv
       end

      val coq_CSR_FFLAGS_ADDR : coq_BitVec -> bv

      val coq_CSR_FRM_ADDR : coq_BitVec -> bv

      val rm_from_bits : coq_BitVec -> bv -> rounding_mode

      val get_rounding_mode :
        coq_BitVec -> bv -> ((__ Coq_events.coq_ProcessorE, __
        Coq_events.coq_VMemE, __) sum1, rounding_mode) itree

      val update_fflags :
        coq_BitVec -> fp_flags -> ((__ Coq_events.coq_ProcessorE, __
        Coq_events.coq_VMemE, __) sum1, unit) itree

      val exec_FLOAD :
        coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx -> ((__
        Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree

      val exec_FSTORE :
        coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx -> ((__
        Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree

      val exec_FARITH :
        coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
        Coq_events.regidx -> bv -> ftype_arith_op -> ((__
        Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree

      val exec_FSQRT :
        coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> bv -> ((__
        Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree

      val exec_FFMA :
        coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
        Coq_events.regidx -> Coq_events.regidx -> bv -> ftype_fma_op -> ((__
        Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree

      val exec_FSGNJ :
        coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
        Coq_events.regidx -> ftype_sgnj_op -> ((__ Coq_events.coq_ProcessorE,
        __ Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

      val exec_FMINMAX :
        coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
        Coq_events.regidx -> ftype_minmax_op -> ((__
        Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree

      val exec_FCMP :
        coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
        Coq_events.regidx -> ftype_cmp_op -> ((__ Coq_events.coq_ProcessorE,
        __ Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

      val exec_FCVT_F2I :
        coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> bv ->
        ftype_cvt_f2i_op -> ((__ Coq_events.coq_ProcessorE, __
        Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

      val fcvt_i2f_compute :
        coq_BitVec -> bv -> rounding_mode -> ftype_cvt_i2f_op -> bv * fp_flags

      val exec_FCVT_I2F :
        coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> bv ->
        ftype_cvt_i2f_op -> ((__ Coq_events.coq_ProcessorE, __
        Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

      val exec_FCVT_F2I64 :
        coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> bv ->
        ftype_cvt_f2i64_op -> ((__ Coq_events.coq_ProcessorE, __
        Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

      val fcvt_i642f_compute :
        coq_BitVec -> bv -> rounding_mode -> ftype_cvt_i642f_op ->
        bv * fp_flags

      val exec_FCVT_I642F :
        coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> bv ->
        ftype_cvt_i642f_op -> ((__ Coq_events.coq_ProcessorE, __
        Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

      val exec_FMV_X_W :
        coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> ((__
        Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree

      val exec_FMV_W_X :
        coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> ((__
        Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree

      val exec_FCLASS :
        coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> ((__
        Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
        coq_ExecResult) itree
     end

    module Coq_events :
     sig
      type regidx = Fin.t

      type 'x coq_ProcessorE = 'x RV64I_interp.Coq_vec_interp.Coq_events.coq_ProcessorE =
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

      type 'x coq_VMemE = 'x RV64I_interp.Coq_vec_interp.Coq_events.coq_VMemE =
      | VMemRead of bv * bv * coq_WIDTH * bool
      | VMemWrite of bv * bv * coq_WIDTH * bv * bool
      | VMemInstrFetch of bv

      type 'x coq_VMemAddrE = 'x RV64I_interp.Coq_vec_interp.Coq_events.coq_VMemAddrE =
      | VMemReadAddr of bv * bv * coq_WIDTH * Events.coq_AccessType * 
         bool * bool * bool
      | VMemWriteAddr of bv * bv * coq_WIDTH * bv * Events.coq_AccessType
         * bool * bool * bool
      | VMemAddrInstrFetch of bv
     end

    type regidx = reg_id

    type instr_t = regidx instr

    val execute :
      coq_BitVec -> instr_t -> ((__ Coq_events.coq_ProcessorE, __
      Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree
   end

  module Coq_events :
   sig
    type regidx = Fin.t

    type 'x coq_ProcessorE = 'x RV64I_interp.Coq_vec_interp.Coq_events.coq_ProcessorE =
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

    type 'x coq_VMemE = 'x RV64I_interp.Coq_vec_interp.Coq_events.coq_VMemE =
    | VMemRead of bv * bv * coq_WIDTH * bool
    | VMemWrite of bv * bv * coq_WIDTH * bv * bool
    | VMemInstrFetch of bv

    type 'x coq_VMemAddrE = 'x RV64I_interp.Coq_vec_interp.Coq_events.coq_VMemAddrE =
    | VMemReadAddr of bv * bv * coq_WIDTH * Events.coq_AccessType * bool
       * bool * bool
    | VMemWriteAddr of bv * bv * coq_WIDTH * bv * Events.coq_AccessType
       * bool * bool * bool
    | VMemAddrInstrFetch of bv
   end

  type regidx = Fin.t

  type instr_t = regidx instr

  type coq_StepResult =
  | Step_Fetch_Failure of bv
  | Step_Execute of coq_ExecResult

  val fetch :
    coq_BitVec -> bv -> ((__ Coq_events.coq_ProcessorE, __
    Coq_events.coq_VMemE, __) sum1, instr_t option) itree

  val run_hart_active :
    coq_BitVec -> ((__ Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE,
    __) sum1, coq_StepResult) itree

  val tick_pc :
    coq_BitVec -> ((__ Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE,
    __) sum1, unit) itree

  val try_step :
    coq_BitVec -> ((__ Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE,
    __) sum1, bool) itree

  val loop :
    coq_BitVec -> int -> ((__ Coq_events.coq_ProcessorE, __
    Coq_events.coq_VMemE, __) sum1, unit) itree
 end
