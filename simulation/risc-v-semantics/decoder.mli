open BinInt
open Datatypes
open Fin
open Arch
open Base
open Base_insts1
open Base_insts3
open Base_insts
open Base_insts0
open Base_insts2
open Data
open Instruction
open Numbers
open Opcodes
open Option

val extract_opcode : coq_BitVec -> bv -> bv

val extract_rd : coq_BitVec -> bv -> bv

val extract_funct3 : coq_BitVec -> bv -> bv

val extract_rs1 : coq_BitVec -> bv -> bv

val extract_rs2 : coq_BitVec -> bv -> bv

val extract_funct7 : coq_BitVec -> bv -> bv

val extract_funct5 : coq_BitVec -> bv -> bv

val extract_aq : coq_BitVec -> bv -> bool

val extract_rl : coq_BitVec -> bv -> bool

val extract_rs3 : coq_BitVec -> bv -> bv

val extract_fmt : coq_BitVec -> bv -> bv

val extract_rm : coq_BitVec -> bv -> bv

val reconstruct_imm_i : coq_BitVec -> bv -> bv

val reconstruct_imm_s : coq_BitVec -> bv -> bv

val reconstruct_imm_b : coq_BitVec -> bv -> bv

val reconstruct_imm_u : coq_BitVec -> bv -> bv

val reconstruct_imm_j : coq_BitVec -> bv -> bv

val bv5_to_reg_id : coq_BitVec -> int -> bv -> reg_id option

val bv_eq_const :
  coq_BitVec -> Big_int_Z.big_int -> bv -> Big_int_Z.big_int -> bool

val decode_rtype : coq_BitVec -> int -> bv -> reg_id instr option

val decode_itype : coq_BitVec -> int -> bv -> reg_id instr option

val decode_shiftiop : coq_BitVec -> bool -> int -> bv -> reg_id instr option

val decode_btype : coq_BitVec -> int -> bv -> reg_id instr option

val decode_utype : coq_BitVec -> int -> bv -> bv -> reg_id instr option

val decode_jtype : coq_BitVec -> int -> bv -> reg_id instr option

val decode_addiwop : coq_BitVec -> int -> bv -> reg_id instr option

val decode_rtypew : coq_BitVec -> int -> bv -> reg_id instr option

val decode_load : coq_BitVec -> bool -> int -> bv -> reg_id instr option

val decode_store : coq_BitVec -> bool -> int -> bv -> reg_id instr option

val decode_jalr : coq_BitVec -> int -> bv -> reg_id instr option

val decode_mtype : coq_BitVec -> int -> bv -> reg_id instr option

val decode_mtypew : coq_BitVec -> int -> bv -> reg_id instr option

val decode_atype : coq_BitVec -> bool -> int -> bv -> reg_id instr option

val decode_priv : coq_BitVec -> int -> bv -> reg_id instr option

val decode_fence : coq_BitVec -> int -> bv -> reg_id instr option

val decode_csrtype : coq_BitVec -> int -> bv -> reg_id instr option

val decode_fload : coq_BitVec -> int -> bv -> reg_id instr option

val decode_fstore : coq_BitVec -> int -> bv -> reg_id instr option

val decode_ffma : coq_BitVec -> int -> bv -> bv -> reg_id instr option

val decode_op_fp : coq_BitVec -> int -> bv -> reg_id instr option

val option_to_instr : coq_BitVec -> int -> reg_id instr option -> reg_id instr

val decode : coq_BitVec -> bool -> int -> bv -> reg_id instr option
