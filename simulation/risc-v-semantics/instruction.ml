open Fin
open ITreeDefinition
open Sum
open VMConfig
open Arch
open Base_insts1
open Base_insts3
open Base_insts
open Base_insts0
open Base_insts2
open Data
open Fp_ops

type __ = Obj.t

type 'regidx instr =
| ITYPE of bv * 'regidx * 'regidx * itype_op_type
| RTYPE of 'regidx * 'regidx * 'regidx * rtype_op_type
| BTYPE of bv * 'regidx * 'regidx * btype_op_type
| UTYPE of bv * 'regidx * ui_op_type
| SHIFTIOP of bv * 'regidx * 'regidx * shifti_op_type
| ADDIWOP of bv * 'regidx * 'regidx
| RTYPEW of 'regidx * 'regidx * 'regidx * rtypew_op_type
| JALTYPE of bv * 'regidx
| JALRTYPE of bv * 'regidx * 'regidx
| LOAD of bv * 'regidx * 'regidx * bool * coq_WIDTH
| STORE of bv * 'regidx * 'regidx * coq_WIDTH
| MTYPE of 'regidx * 'regidx * 'regidx * mtype_op_type
| MTYPEW of 'regidx * 'regidx * 'regidx * mtypew_op_type
| ATYPE of 'regidx * 'regidx * 'regidx * coq_WIDTH * bool * bool
   * amo_op_type
| CSRTYPE of bv * 'regidx * 'regidx * csrtype_op_type
| CSRITYPE of bv * bv * 'regidx * csritype_op_type
| MRET
| FENCE of bv * bv
| FLOAD of bv * 'regidx * 'regidx
| FSTORE of bv * 'regidx * 'regidx
| FARITH of 'regidx * 'regidx * 'regidx * bv * ftype_arith_op
| FSQRT of 'regidx * 'regidx * bv
| FFMA of 'regidx * 'regidx * 'regidx * 'regidx * bv * ftype_fma_op
| FSGNJ of 'regidx * 'regidx * 'regidx * ftype_sgnj_op
| FMINMAX of 'regidx * 'regidx * 'regidx * ftype_minmax_op
| FCMP of 'regidx * 'regidx * 'regidx * ftype_cmp_op
| FCVT_F2I of 'regidx * 'regidx * bv * ftype_cvt_f2i_op
| FCVT_I2F of 'regidx * 'regidx * bv * ftype_cvt_i2f_op
| FMV_X_W of 'regidx * 'regidx
| FMV_W_X of 'regidx * 'regidx
| FCLASS of 'regidx * 'regidx
| FCVT_F2I64 of 'regidx * 'regidx * bv * ftype_cvt_f2i64_op
| FCVT_I642F of 'regidx * 'regidx * bv * ftype_cvt_i642f_op
| ILLEGAL

module InstrIR =
 functor (Coq_a:Coq_config) ->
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
 struct
  module Coq_base_inst = Inst(Coq_a)(Coq_interpreter)

  module Coq_m_inst = MInst(Coq_a)(Coq_interpreter)

  module Coq_a_inst = AInst(Coq_a)(Coq_interpreter)

  module Coq_zicsr_inst = ZicsrInst(Coq_a)(Coq_interpreter)

  module Coq_f_inst = FInst(Coq_a)(Coq_interpreter)

  module Coq_events = Coq_base_inst.Coq_events

  type regidx = reg_id

  type instr_t = regidx instr

  (** val execute :
      coq_BitVec -> instr_t -> ((__ Coq_events.coq_ProcessorE, __
      Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree **)

  let execute h = function
  | ITYPE (imm, rs1, rd, op) -> Coq_base_inst.exec_ITYPE h imm rs1 rd op
  | RTYPE (rs1, rs2, rd, op) -> Coq_base_inst.exec_RTYPE h rs1 rs2 rd op
  | BTYPE (imm, rs1, rs2, op) -> Coq_base_inst.exec_BType h imm rs1 rs2 op
  | UTYPE (imm, rd, op) -> Coq_base_inst.exec_UType h imm rd op
  | SHIFTIOP (shamt, rs1, rd, op) ->
    Coq_base_inst.exec_SHIFTIOP h shamt rs1 rd op
  | ADDIWOP (imm, rs1, rd) -> Coq_base_inst.exec_ADDIWOP h imm rs1 rd
  | RTYPEW (rs1, rs2, rd, op) -> Coq_base_inst.exec_RTYPEW h rs1 rs2 rd op
  | JALTYPE (imm, rd) -> Coq_base_inst.exec_JALOP h imm rd
  | JALRTYPE (imm, rs1, rd) -> Coq_base_inst.exec_JALROP h imm rs1 rd
  | LOAD (imm, rs1, rd, is_unsigned, width) ->
    Coq_base_inst.exec_LOAD h imm rs1 rd is_unsigned width
  | STORE (imm, rs1, rs2, width) ->
    Coq_base_inst.exec_STORE h imm rs1 rs2 width
  | MTYPE (rs1, rs2, rd, op) -> Coq_m_inst.exec_MTYPE h rs1 rs2 rd op
  | MTYPEW (rs1, rs2, rd, op) -> Coq_m_inst.exec_MTYPEW h rs1 rs2 rd op
  | ATYPE (rs1, rs2, rd, width, aq, rl, op) ->
    Coq_a_inst.exec_ATYPE h rs1 rs2 rd width aq rl op
  | CSRTYPE (csr, rs1, rd, op) -> Coq_zicsr_inst.exec_CSRTYPE h csr rs1 rd op
  | CSRITYPE (csr, uimm, rd, op) ->
    Coq_zicsr_inst.exec_CSRITYPE h csr uimm rd op
  | MRET -> Coq_base_inst.exec_MRET h
  | FENCE (pred, succ) -> Coq_base_inst.exec_FENCE h pred succ
  | FLOAD (imm, rs1, fd) -> Coq_f_inst.exec_FLOAD h imm rs1 fd
  | FSTORE (imm, rs1, fs2) -> Coq_f_inst.exec_FSTORE h imm rs1 fs2
  | FARITH (fs1, fs2, fd, rm, op) -> Coq_f_inst.exec_FARITH h fs1 fs2 fd rm op
  | FSQRT (fs1, fd, rm) -> Coq_f_inst.exec_FSQRT h fs1 fd rm
  | FFMA (fs1, fs2, fs3, fd, rm, op) ->
    Coq_f_inst.exec_FFMA h fs1 fs2 fs3 fd rm op
  | FSGNJ (fs1, fs2, fd, op) -> Coq_f_inst.exec_FSGNJ h fs1 fs2 fd op
  | FMINMAX (fs1, fs2, fd, op) -> Coq_f_inst.exec_FMINMAX h fs1 fs2 fd op
  | FCMP (fs1, fs2, rd, op) -> Coq_f_inst.exec_FCMP h fs1 fs2 rd op
  | FCVT_F2I (fs1, rd, rm, op) -> Coq_f_inst.exec_FCVT_F2I h fs1 rd rm op
  | FCVT_I2F (rs1, fd, rm, op) -> Coq_f_inst.exec_FCVT_I2F h rs1 fd rm op
  | FMV_X_W (fs1, rd) -> Coq_f_inst.exec_FMV_X_W h fs1 rd
  | FMV_W_X (rs1, fd) -> Coq_f_inst.exec_FMV_W_X h rs1 fd
  | FCLASS (fs1, rd) -> Coq_f_inst.exec_FCLASS h fs1 rd
  | FCVT_F2I64 (fs1, rd, rm, op) -> Coq_f_inst.exec_FCVT_F2I64 h fs1 rd rm op
  | FCVT_I642F (rs1, fd, rm, op) -> Coq_f_inst.exec_FCVT_I642F h rs1 fd rm op
  | ILLEGAL -> lazy (Coq_go (RetF Illegal_Instruction))
 end
