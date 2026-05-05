open BinNat
open CategoryOps
open Datatypes
open Fin
open Function
open ITreeDefinition
open Monad
open Subevent
open Sum
open VMConfig
open Arch
open Csr_addrs
open Data

type __ = Obj.t

type itype_op_type =
| ADDI
| SLTI
| SLTIU
| ANDI
| ORI
| XORI

type rtype_op_type =
| ADD
| SUB
| SLT
| SLTU
| AND
| OR
| XOR
| SLL
| SRL
| SRA

type btype_op_type =
| BEQ
| BNE
| BLT
| BGE
| BLTU
| BGEU

type rtypew_op_type =
| ADDW
| SUBW
| SLLW
| SRLW
| SRAW

type ui_op_type =
| LUI
| AUIPC

type shifti_op_type =
| SLLI
| SRLI
| SRAI

module Inst :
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
  val coq_XLEN_BYTES : coq_WIDTH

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

  val coq_ITYPE_aux :
    coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx -> (bv -> bv
    -> bv) -> ((__ Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __)
    sum1, coq_ExecResult) itree

  val exec_ITYPE :
    coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx ->
    itype_op_type -> ((__ Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE,
    __) sum1, coq_ExecResult) itree

  val coq_RTYPE_aux :
    coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> Coq_events.regidx
    -> (bv -> bv -> bv) -> ((__ Coq_events.coq_ProcessorE, __
    Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

  val exec_RTYPE :
    coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> Coq_events.regidx
    -> rtype_op_type -> ((__ Coq_events.coq_ProcessorE, __
    Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

  val jump_to :
    coq_BitVec -> bv -> ((__ Coq_events.coq_ProcessorE, __
    Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

  val exec_BType :
    coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx ->
    btype_op_type -> ((__ Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE,
    __) sum1, coq_ExecResult) itree

  val exec_UType :
    coq_BitVec -> bv -> Coq_events.regidx -> ui_op_type -> ((__
    Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
    coq_ExecResult) itree

  val exec_SHIFTIOP :
    coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx ->
    shifti_op_type -> ((__ Coq_events.coq_ProcessorE, __
    Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

  val exec_JALOP :
    coq_BitVec -> bv -> Coq_events.regidx -> ((__ Coq_events.coq_ProcessorE,
    __ Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

  val exec_JALROP :
    coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx -> ((__
    Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
    coq_ExecResult) itree

  val exec_ADDIWOP :
    coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx -> ((__
    Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
    coq_ExecResult) itree

  val coq_RTYPEW_aux :
    coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> Coq_events.regidx
    -> (bv -> bv -> bv) -> ((__ Coq_events.coq_ProcessorE, __
    Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

  val exec_RTYPEW :
    coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> Coq_events.regidx
    -> rtypew_op_type -> ((__ Coq_events.coq_ProcessorE, __
    Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

  val exec_LOAD :
    coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx -> bool ->
    coq_WIDTH -> ((__ Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __)
    sum1, coq_ExecResult) itree

  val exec_STORE :
    coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx -> coq_WIDTH
    -> ((__ Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
    coq_ExecResult) itree

  val exec_MRET :
    coq_BitVec -> ((__ Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE,
    __) sum1, coq_ExecResult) itree

  val exec_FENCE :
    coq_BitVec -> bv -> bv -> ((__ Coq_events.coq_ProcessorE, __
    Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree
 end
