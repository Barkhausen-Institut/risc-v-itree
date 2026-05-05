open BinInt
open CategoryOps
open Fin
open Function
open ITreeDefinition
open Subevent
open Sum
open VMConfig
open Arch
open Csr_addrs
open Data
open Fp_ops

type __ = Obj.t

type ftype_arith_op =
| FADD_S
| FSUB_S
| FMUL_S
| FDIV_S

type ftype_fma_op =
| FMADD_S
| FMSUB_S
| FNMADD_S
| FNMSUB_S

type ftype_sgnj_op =
| FSGNJ_S
| FSGNJN_S
| FSGNJX_S

type ftype_minmax_op =
| FMIN_S
| FMAX_S

type ftype_cmp_op =
| FEQ_S
| FLT_S
| FLE_S

type ftype_cvt_f2i_op =
| FCVT_W_S
| FCVT_WU_S

type ftype_cvt_f2i64_op =
| FCVT_L_S
| FCVT_LU_S

type ftype_cvt_i2f_op =
| FCVT_S_W
| FCVT_S_WU

type ftype_cvt_i642f_op =
| FCVT_S_L
| FCVT_S_LU

module FInst :
 functor (Coq_config:Coq_config) ->
 functor (Coq_interpreter:sig
  module Coq_events :
   sig
    type regidx = t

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
    | VMemReadAddr of bv * bv * coq_WIDTH * Events.coq_AccessType * bool
       * bool * bool
    | VMemWriteAddr of bv * bv * coq_WIDTH * bv * Events.coq_AccessType
       * bool * bool * bool
    | VMemAddrInstrFetch of bv
   end

  type regidx = reg_id

  type state

  type ('x0, 'x) stateT

  val processor_event_handler :
    'a1 Coq_events.coq_ProcessorE -> (__, 'a1) stateT

  val vmem_event_handler :
    'a1 Coq_events.coq_VMemE -> (__ Coq_events.coq_VMemAddrE, 'a1) stateT

  val vmemaddr_event_handler :
    vm_mode -> coq_VMConfig -> 'a1 Coq_events.coq_VMemAddrE -> (__
    Events.coq_PMemE, 'a1) stateT
 end) ->
 sig
  type regidx = t

  module Coq_events :
   sig
    type regidx = t

    type 'x coq_ProcessorE = 'x Coq_interpreter.Coq_events.coq_ProcessorE =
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

    type 'x coq_VMemE = 'x Coq_interpreter.Coq_events.coq_VMemE =
    | VMemRead of bv * bv * coq_WIDTH * bool
    | VMemWrite of bv * bv * coq_WIDTH * bv * bool
    | VMemInstrFetch of bv

    type 'x coq_VMemAddrE = 'x Coq_interpreter.Coq_events.coq_VMemAddrE =
    | VMemReadAddr of bv * bv * coq_WIDTH * Events.coq_AccessType * bool
       * bool * bool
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
    coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> Coq_events.regidx
    -> bv -> ftype_arith_op -> ((__ Coq_events.coq_ProcessorE, __
    Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

  val exec_FSQRT :
    coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> bv -> ((__
    Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
    coq_ExecResult) itree

  val exec_FFMA :
    coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> Coq_events.regidx
    -> Coq_events.regidx -> bv -> ftype_fma_op -> ((__
    Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
    coq_ExecResult) itree

  val exec_FSGNJ :
    coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> Coq_events.regidx
    -> ftype_sgnj_op -> ((__ Coq_events.coq_ProcessorE, __
    Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

  val exec_FMINMAX :
    coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> Coq_events.regidx
    -> ftype_minmax_op -> ((__ Coq_events.coq_ProcessorE, __
    Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

  val exec_FCMP :
    coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> Coq_events.regidx
    -> ftype_cmp_op -> ((__ Coq_events.coq_ProcessorE, __
    Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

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
    coq_BitVec -> bv -> rounding_mode -> ftype_cvt_i642f_op -> bv * fp_flags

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
