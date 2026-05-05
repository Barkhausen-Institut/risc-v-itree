open CategoryOps
open Fin
open Function
open ITreeDefinition
open Monad
open Subevent
open Sum
open VMConfig
open Arch
open Data

type __ = Obj.t

type amo_op_type =
| LR
| SC
| AMOSWAP
| AMOADD
| AMOXOR
| AMOAND
| AMOOR
| AMOMIN
| AMOMAX
| AMOMINU
| AMOMAXU

module AInst :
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
    coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> coq_WIDTH -> bool
    -> bool -> ((__ Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __)
    sum1, coq_ExecResult) itree

  val exec_SC :
    coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> Coq_events.regidx
    -> coq_WIDTH -> bool -> bool -> ((__ Coq_events.coq_ProcessorE, __
    Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree

  val exec_AMO :
    coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> Coq_events.regidx
    -> coq_WIDTH -> bool -> bool -> amo_op_type -> ((__
    Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
    coq_ExecResult) itree

  val exec_ATYPE :
    coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> Coq_events.regidx
    -> coq_WIDTH -> bool -> bool -> amo_op_type -> ((__
    Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
    coq_ExecResult) itree
 end
