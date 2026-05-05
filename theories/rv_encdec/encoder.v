(** RISC-V 32-bit Instruction Encoder

    This module provides encoding functions for RISC-V 32-bit binary instructions.
    It supports all major instruction formats: R-type, I-type, B-type, U-type, and
    shift immediate operations.

    The main `encode` function converts a structured `instr` type back to its
    32-bit binary representation, providing the inverse operation to decode.
*)

Require Import RiscVITree.arch.
Require Import RiscVITree.data.
Require Import RiscVITree.instruction.
Require Import RiscVITree.interpreter.
Require Import RiscVITree.interpreters.vec_interpreter.
Require Import RiscVITree.data.stdpp_impl.
Require Import RiscVITree.extensions.I.base_insts.
Require Import RiscVITree.extensions.M.base_insts.
Require Import RiscVITree.extensions.A.base_insts.
Require Import RiscVITree.extensions.Zicsr.base_insts.
Require Import RiscVITree.extensions.F.base_insts.
Require Import RiscVITree.rv_encdec.opcodes.
From Stdlib Require Import ZArith.
Require Import stdpp.fin.

Local Open Scope Z_scope.

Section HelperFunctions.
  Context `{BitVec}.

  (** Helper Functions for Binary Encoding *)

  (** Encode R-type instruction: funct7 | rs2 | rs1 | funct3 | rd | opcode
      Layout: bits [6:0]=opcode, [11:7]=rd, [14:12]=funct3, [19:15]=rs1, [24:20]=rs2, [31:25]=funct7
  *)
  Definition encode_rtype (opcode funct3 funct7 : Z) (rd rs1 rs2 : Z) : bv 32 :=
    let op := Z_to_bv 7 opcode in
    let rd_bv := Z_to_bv 5 rd in
    let f3 := Z_to_bv 3 funct3 in
    let rs1_bv := Z_to_bv 5 rs1 in
    let rs2_bv := Z_to_bv 5 rs2 in
    let f7 := Z_to_bv 7 funct7 in
    (* Build from LSB to MSB: opcode ++ rd ++ funct3 ++ rs1 ++ rs2 ++ funct7 *)
    let bits_0_6 := op in                                    (* 7 bits *)
    let bits_0_11 := bv_concat 12 rd_bv bits_0_6 in        (* 12 bits *)
    let bits_0_14 := bv_concat 15 f3 bits_0_11 in          (* 15 bits *)
    let bits_0_19 := bv_concat 20 rs1_bv bits_0_14 in      (* 20 bits *)
    let bits_0_24 := bv_concat 25 rs2_bv bits_0_19 in      (* 25 bits *)
    bv_concat 32 f7 bits_0_24.                              (* 32 bits *)

  (** Encode I-type instruction: imm[11:0] | rs1 | funct3 | rd | opcode
      Layout: bits [6:0]=opcode, [11:7]=rd, [14:12]=funct3, [19:15]=rs1, [31:20]=imm
  *)
  Definition encode_itype (opcode funct3 : Z) (rd rs1 : Z) (imm : Z) : bv 32 :=
    let op := Z_to_bv 7 opcode in
    let rd_bv := Z_to_bv 5 rd in
    let f3 := Z_to_bv 3 funct3 in
    let rs1_bv := Z_to_bv 5 rs1 in
    let imm_bv := Z_to_bv 12 imm in
    (* Build from LSB to MSB: opcode ++ rd ++ funct3 ++ rs1 ++ imm *)
    let bits_0_6 := op in
    let bits_0_11 := bv_concat 12 rd_bv bits_0_6 in
    let bits_0_14 := bv_concat 15 f3 bits_0_11 in
    let bits_0_19 := bv_concat 20 rs1_bv bits_0_14 in
    bv_concat 32 imm_bv bits_0_19.

(** Encode shift immediate as I-type: imm[11:0] | rs1 | funct3 | rd | opcode
    Layout: bits [6:0]=opcode, [11:7]=rd, [14:12]=funct3, [19:15]=rs1, [31:20]=imm
    For RV32I shifts: imm = funct6 ++ 0 ++ shamt[4:0]
      - imm[11:6] = funct6 (0b000000 for logical, 0b010000 for arithmetic)
      - imm[5] = 0 (bit must be 0 for RV32I)
      - imm[4:0] = shamt[4:0] (only 5 bits, shamt[5] must be 0)
    For RV64I shifts: imm = funct6 ++ shamt[5:0]
      - imm[11:6] = funct6 (0b000000 for logical, 0b010000 for arithmetic)
      - imm[5:0] = shamt[5:0] (all 6 bits)
*)
Definition encode_shiftiop (is_rv64 : bool) (opcode funct3 funct6 : Z) (rd rs1 : Z) (shamt : Z) : bv 32 :=
  let op := Z_to_bv 7 opcode in
  let rd_bv := Z_to_bv 5 rd in
  let f3 := Z_to_bv 3 funct3 in
  let rs1_bv := Z_to_bv 5 rs1 in
  let f6 := Z_to_bv 6 funct6 in
  (* Build 12-bit immediate based on RV32I or RV64I *)
  let imm :=
    if is_rv64 then
      (* RV64I: funct6 ++ shamt[5:0] *)
      let shamt_bv := Z_to_bv 6 shamt in
      bv_concat 12 f6 shamt_bv
    else
      (* RV32I: funct6 ++ 0 ++ shamt[4:0] *)
      let zero := Z_to_bv 1 0 in
      let shamt_bv := Z_to_bv 5 shamt in
      bv_concat 12 f6 (bv_concat 6 zero shamt_bv)
  in
  (* Build from LSB to MSB: opcode ++ rd ++ funct3 ++ rs1 ++ imm *)
  let bits_0_6 := op in
  let bits_0_11 := bv_concat 12 rd_bv bits_0_6 in
  let bits_0_14 := bv_concat 15 f3 bits_0_11 in
  let bits_0_19 := bv_concat 20 rs1_bv bits_0_14 in
  bv_concat 32 imm bits_0_19.

(** Encode B-type instruction: imm[12|10:5] | rs2 | rs1 | funct3 | imm[4:1|11] | opcode
    Layout: bits [6:0]=opcode, [11:8]=imm[4:1], [7]=imm[11], [14:12]=funct3,
            [19:15]=rs1, [24:20]=rs2, [30:25]=imm[10:5], [31]=imm[12]
*)
Definition encode_btype (opcode funct3 : Z) (rs1 rs2 : Z) (imm : Z) : bv 32 :=
  let op := Z_to_bv 7 opcode in
  let imm_bv := Z_to_bv 13 imm in
  (* Extract imm bits: imm[12:0] where bit 0 is always 0 *)
  let imm_12 := bv_extract 12 1 imm_bv in      (* bit [12] → inst[31] *)
  let imm_11 := bv_extract 11 1 imm_bv in      (* bit [11] → inst[7] *)
  let imm_10_5 := bv_extract 5 6 imm_bv in     (* bits [10:5] → inst[30:25] *)
  let imm_4_1 := bv_extract 1 4 imm_bv in      (* bits [4:1] → inst[11:8] *)
  let rs1_bv := Z_to_bv 5 rs1 in
  let rs2_bv := Z_to_bv 5 rs2 in
  let f3 := Z_to_bv 3 funct3 in
  (* Build from LSB to MSB: opcode ++ imm[11] ++ imm[4:1] ++ funct3 ++ rs1 ++ rs2 ++ imm[10:5] ++ imm[12] *)
  let bits_0_6 := op in
  let bits_0_7 := bv_concat 8 imm_11 bits_0_6 in
  let bits_0_11 := bv_concat 12 imm_4_1 bits_0_7 in
  let bits_0_14 := bv_concat 15 f3 bits_0_11 in
  let bits_0_19 := bv_concat 20 rs1_bv bits_0_14 in
  let bits_0_24 := bv_concat 25 rs2_bv bits_0_19 in
  let bits_0_30 := bv_concat 31 imm_10_5 bits_0_24 in
  bv_concat 32 imm_12 bits_0_30.

(** Encode U-type instruction: imm[31:12] | rd | opcode
    Layout: bits [6:0]=opcode, [11:7]=rd, [31:12]=imm
*)
Definition encode_utype (opcode : Z) (rd : Z) (imm : Z) : bv 32 :=
  let op := Z_to_bv 7 opcode in
  let rd_bv := Z_to_bv 5 rd in
  let imm_bv := Z_to_bv 20 imm in
  (* Build from LSB to MSB: opcode ++ rd ++ imm *)
  let bits_0_6 := op in
  let bits_0_11 := bv_concat 12 rd_bv bits_0_6 in
  bv_concat 32 imm_bv bits_0_11.

(** Encode J-type instruction (JAL): imm[20|10:1|11|19:12] | rd | opcode
    Layout: bits [6:0]=opcode, [11:7]=rd, [31:12]=imm rearranged
    imm encoding: inst[31]=imm[20], inst[30:21]=imm[10:1], inst[20]=imm[11], inst[19:12]=imm[19:12]
*)
Definition encode_jtype (opcode : Z) (rd : Z) (imm : Z) : bv 32 :=
  let op := Z_to_bv 7 opcode in
  let rd_bv := Z_to_bv 5 rd in
  let imm_bv := Z_to_bv 21 imm in
  (* Extract immediate bits *)
  let imm_20 := bv_extract 20 1 imm_bv in       (* bit [20] → inst[31] *)
  let imm_19_12 := bv_extract 12 8 imm_bv in    (* bits [19:12] → inst[19:12] *)
  let imm_11 := bv_extract 11 1 imm_bv in       (* bit [11] → inst[20] *)
  let imm_10_1 := bv_extract 1 10 imm_bv in     (* bits [10:1] → inst[30:21] *)
  (* Build from LSB to MSB: opcode ++ rd ++ imm[19:12] ++ imm[11] ++ imm[10:1] ++ imm[20] *)
  let bits_0_6 := op in
  let bits_0_11 := bv_concat 12 rd_bv bits_0_6 in
  let bits_0_19 := bv_concat 20 imm_19_12 bits_0_11 in
  let bits_0_20 := bv_concat 21 imm_11 bits_0_19 in
  let bits_0_30 := bv_concat 31 imm_10_1 bits_0_20 in
  bv_concat 32 imm_20 bits_0_30.

(** Encode S-type instruction (STORE): imm[11:5] | rs2 | rs1 | funct3 | imm[4:0] | opcode
    Layout: bits [6:0]=opcode, [11:7]=imm[4:0], [14:12]=funct3,
            [19:15]=rs1, [24:20]=rs2, [31:25]=imm[11:5]

    Sail encoding: imm[11:5] @ rs2 @ rs1 @ 0b0 @ width_enc(width) @ imm[4:0] @ 0b0100011
*)
Definition encode_stype (opcode funct3 : Z) (rs1 rs2 : Z) (imm : Z) : bv 32 :=
  let op := Z_to_bv 7 opcode in
  let imm_bv := Z_to_bv 12 imm in
  let imm_11_5 := bv_extract 5 7 imm_bv in    (* bits [11:5] → inst[31:25] *)
  let imm_4_0 := bv_extract 0 5 imm_bv in     (* bits [4:0] → inst[11:7] *)
  let rs1_bv := Z_to_bv 5 rs1 in
  let rs2_bv := Z_to_bv 5 rs2 in
  let f3 := Z_to_bv 3 funct3 in
  (* Build from LSB to MSB: opcode ++ imm[4:0] ++ funct3 ++ rs1 ++ rs2 ++ imm[11:5] *)
  let bits_0_6 := op in
  let bits_0_11 := bv_concat 12 imm_4_0 bits_0_6 in
  let bits_0_14 := bv_concat 15 f3 bits_0_11 in
  let bits_0_19 := bv_concat 20 rs1_bv bits_0_14 in
  let bits_0_24 := bv_concat 25 rs2_bv bits_0_19 in
  bv_concat 32 imm_11_5 bits_0_24.

  (** Encode R4-type instruction (F extension FMA): rs3 | fmt | rs2 | rs1 | rm | rd | opcode
      Layout: bits [6:0]=opcode, [11:7]=rd, [14:12]=rm (rounding mode), [19:15]=rs1, [24:20]=rs2,
              [26:25]=fmt (format), [31:27]=rs3
  *)
  Definition encode_r4type (opcode : Z) (rd rs1 rs2 rs3 : Z) (rm : Z) (fmt : Z) : bv 32 :=
    let op := Z_to_bv 7 opcode in
    let rd_bv := Z_to_bv 5 rd in
    let rm_bv := Z_to_bv 3 rm in
    let rs1_bv := Z_to_bv 5 rs1 in
    let rs2_bv := Z_to_bv 5 rs2 in
    let fmt_bv := Z_to_bv 2 fmt in
    let rs3_bv := Z_to_bv 5 rs3 in
    (* Build from LSB to MSB: opcode ++ rd ++ rm ++ rs1 ++ rs2 ++ fmt ++ rs3 *)
    let bits_0_6 := op in                                    (* 7 bits *)
    let bits_0_11 := bv_concat 12 rd_bv bits_0_6 in         (* 12 bits *)
    let bits_0_14 := bv_concat 15 rm_bv bits_0_11 in        (* 15 bits *)
    let bits_0_19 := bv_concat 20 rs1_bv bits_0_14 in       (* 20 bits *)
    let bits_0_24 := bv_concat 25 rs2_bv bits_0_19 in       (* 25 bits *)
    let bits_0_26 := bv_concat 27 fmt_bv bits_0_24 in       (* 27 bits *)
    bv_concat 32 rs3_bv bits_0_26.                           (* 32 bits *)

  (** Encode A-type instruction: funct5 | aq | rl | rs2 | rs1 | funct3 | rd | opcode
      Layout: bits [6:0]=opcode, [11:7]=rd, [14:12]=funct3, [19:15]=rs1, [24:20]=rs2,
              [25]=rl, [26]=aq, [31:27]=funct5
  *)
  Definition encode_atype (funct5 : Z) (aq rl : bool) (rd rs1 rs2 : Z) (funct3 : Z) : bv 32 :=
    let op := Z_to_bv 7 AMO_OP in
    let rd_bv := Z_to_bv 5 rd in
    let f3 := Z_to_bv 3 funct3 in
    let rs1_bv := Z_to_bv 5 rs1 in
    let rs2_bv := Z_to_bv 5 rs2 in
    let rl_bv := Z_to_bv 1 (if rl then 1 else 0) in
    let aq_bv := Z_to_bv 1 (if aq then 1 else 0) in
    let f5 := Z_to_bv 5 funct5 in
    (* Build from LSB to MSB: opcode ++ rd ++ funct3 ++ rs1 ++ rs2 ++ rl ++ aq ++ funct5 *)
    let bits_0_6 := op in                                    (* 7 bits *)
    let bits_0_11 := bv_concat 12 rd_bv bits_0_6 in         (* 12 bits *)
    let bits_0_14 := bv_concat 15 f3 bits_0_11 in           (* 15 bits *)
    let bits_0_19 := bv_concat 20 rs1_bv bits_0_14 in       (* 20 bits *)
    let bits_0_24 := bv_concat 25 rs2_bv bits_0_19 in       (* 25 bits *)
    let bits_0_25 := bv_concat 26 rl_bv bits_0_24 in        (* 26 bits *)
    let bits_0_26 := bv_concat 27 aq_bv bits_0_25 in        (* 27 bits *)
    bv_concat 32 f5 bits_0_26.                               (* 32 bits *)

End HelperFunctions.

(** * High-Level Encoder Module
    Note: All opcode, funct3, and funct7 constants are imported from RiscVITree.opcodes

    Provides encoding from structured `instr` type to 32-bit binary.
    This is the inverse of the decoder's `decode` function.
*)

Section Encoder.
  Context `{BitVec}.

  (** Convert register ID to Z value for encoding *)
  Definition reg_id_to_Z {n : nat} (r : reg_id n) : Z :=
    Z.of_nat (fin_to_nat r).

  (** Convert bitvector to Z value *)
  Definition bv_to_imm_Z {n} (imm : bv n) : Z :=
    bv_to_Z imm.

    (** * Main Encode Function

        Encode a structured instr type to 32-bit binary representation.
        Returns all-zeros for ILLEGAL instructions.
    *)
    Definition encode {n : nat} (is_rv64 : bool) (i : instr (reg_id n)) : bv 32 :=
      match i with
      | ITYPE _ imm rs1 rd op =>
          let imm_z := bv_to_imm_Z imm in
          let rs1_z := reg_id_to_Z rs1 in
          let rd_z := reg_id_to_Z rd in
          match op with
          | ADDI  => encode_itype OP_IMM F3_ADD rd_z rs1_z imm_z
          | SLTI  => encode_itype OP_IMM F3_SLT rd_z rs1_z imm_z
          | SLTIU => encode_itype OP_IMM F3_SLTU rd_z rs1_z imm_z
          | ANDI  => encode_itype OP_IMM F3_AND rd_z rs1_z imm_z
          | ORI   => encode_itype OP_IMM F3_OR rd_z rs1_z imm_z
          | XORI  => encode_itype OP_IMM F3_XOR rd_z rs1_z imm_z
          end

      | RTYPE _ rs1 rs2 rd op =>
          let rs1_z := reg_id_to_Z rs1 in
          let rs2_z := reg_id_to_Z rs2 in
          let rd_z := reg_id_to_Z rd in
          match op with
          | ADD  => encode_rtype OP F3_ADD F7_NORM rd_z rs1_z rs2_z
          | SUB  => encode_rtype OP F3_ADD F7_ALT rd_z rs1_z rs2_z
          | SLT  => encode_rtype OP F3_SLT F7_NORM rd_z rs1_z rs2_z
          | SLTU => encode_rtype OP F3_SLTU F7_NORM rd_z rs1_z rs2_z
          | AND  => encode_rtype OP F3_AND F7_NORM rd_z rs1_z rs2_z
          | OR   => encode_rtype OP F3_OR F7_NORM rd_z rs1_z rs2_z
          | XOR  => encode_rtype OP F3_XOR F7_NORM rd_z rs1_z rs2_z
          | SLL  => encode_rtype OP F3_SLL F7_NORM rd_z rs1_z rs2_z
          | SRL  => encode_rtype OP F3_SR F7_NORM rd_z rs1_z rs2_z
          | SRA  => encode_rtype OP F3_SR F7_ALT rd_z rs1_z rs2_z
          end

      | BTYPE _ imm rs1 rs2 op =>
          let imm_z := bv_to_imm_Z imm in
          let rs1_z := reg_id_to_Z rs1 in
          let rs2_z := reg_id_to_Z rs2 in
          match op with
          | BEQ  => encode_btype BRANCH F3_BEQ rs1_z rs2_z imm_z
          | BNE  => encode_btype BRANCH F3_BNE rs1_z rs2_z imm_z
          | BLT  => encode_btype BRANCH F3_BLT rs1_z rs2_z imm_z
          | BGE  => encode_btype BRANCH F3_BGE rs1_z rs2_z imm_z
          | BLTU => encode_btype BRANCH F3_BLTU rs1_z rs2_z imm_z
          | BGEU => encode_btype BRANCH F3_BGEU rs1_z rs2_z imm_z
          end

      | UTYPE _ imm rd op =>
          let imm_z := bv_to_imm_Z imm in
          let rd_z := reg_id_to_Z rd in
          match op with
          | LUI   => encode_utype LUI_OP rd_z imm_z
          | AUIPC => encode_utype AUIPC_OP rd_z imm_z
          end

      | SHIFTIOP _ shamt rs1 rd op =>
          let shamt_z := bv_to_imm_Z shamt in
          let rs1_z := reg_id_to_Z rs1 in
          let rd_z := reg_id_to_Z rd in
          match op with
          | SLLI => encode_shiftiop is_rv64 OP_IMM F3_SLL F6_NORM rd_z rs1_z shamt_z
          | SRLI => encode_shiftiop is_rv64 OP_IMM F3_SR F6_NORM rd_z rs1_z shamt_z
          | SRAI => encode_shiftiop is_rv64 OP_IMM F3_SR F6_ALT rd_z rs1_z shamt_z
          end
      | JALTYPE _ imm rd =>
          let imm_z := bv_to_imm_Z imm in
          let rd_z := reg_id_to_Z rd in
          encode_jtype JAL_OP rd_z imm_z

      | JALRTYPE _ imm rs1 rd =>
          let imm_z := bv_to_imm_Z imm in
          let rs1_z := reg_id_to_Z rs1 in
          let rd_z := reg_id_to_Z rd in
          encode_itype JALR_OP 0 rd_z rs1_z imm_z

      | ADDIWOP _ imm rs1 rd =>
          let imm_z := bv_to_imm_Z imm in
          let rs1_z := reg_id_to_Z rs1 in
          let rd_z := reg_id_to_Z rd in
          encode_itype OP_IMM_32 F3_ADD rd_z rs1_z imm_z

      | RTYPEW _ rs1 rs2 rd op =>
          let rs1_z := reg_id_to_Z rs1 in
          let rs2_z := reg_id_to_Z rs2 in
          let rd_z := reg_id_to_Z rd in
          match op with
          | ADDW => encode_rtype OP_32 F3_ADD F7_NORM rd_z rs1_z rs2_z
          | SUBW => encode_rtype OP_32 F3_ADD F7_ALT rd_z rs1_z rs2_z
          | SLLW => encode_rtype OP_32 F3_SLL F7_NORM rd_z rs1_z rs2_z
          | SRLW => encode_rtype OP_32 F3_SR F7_NORM rd_z rs1_z rs2_z
          | SRAW => encode_rtype OP_32 F3_SR F7_ALT rd_z rs1_z rs2_z
          end

      | LOAD _ imm rs1 rd is_unsigned width =>
          let imm_z := bv_to_imm_Z imm in
          let rs1_z := reg_id_to_Z rs1 in
          let rd_z := reg_id_to_Z rd in
          (* funct3 = bool_bit(is_unsigned) @ width_enc(width) *)
          let funct3 := match width, is_unsigned with
                        | arch.Byte, false => F3_LB
                        | arch.Byte, true => F3_LBU
                        | arch.Half, false => F3_LH
                        | arch.Half, true => F3_LHU
                        | arch.Word, false => F3_LW
                        | arch.Word, true => F3_LWU
                        | arch.Doubleword, _ => F3_LD
                        end in
          encode_itype LOAD_OP funct3 rd_z rs1_z imm_z

      | STORE _ imm rs1 rs2 width =>
          let imm_z := bv_to_imm_Z imm in
          let rs1_z := reg_id_to_Z rs1 in
          let rs2_z := reg_id_to_Z rs2 in
          (* funct3 = 0b0 @ width_enc(width) *)
          let funct3 := match width with
                        | arch.Byte => F3_SB
                        | arch.Half => F3_SH
                        | arch.Word => F3_SW
                        | arch.Doubleword => F3_SD
                        end in
          encode_stype STORE_OP funct3 rs1_z rs2_z imm_z

      | MTYPE _ rs1 rs2 rd op =>
          let rs1_z := reg_id_to_Z rs1 in
          let rs2_z := reg_id_to_Z rs2 in
          let rd_z := reg_id_to_Z rd in
          let funct3 := match op with
                        | MUL    => F3_MUL
                        | MULH   => F3_MULH
                        | MULHSU => F3_MULHSU
                        | MULHU  => F3_MULHU
                        | DIV    => F3_DIV
                        | DIVU   => F3_DIVU
                        | REM    => F3_REM
                        | REMU   => F3_REMU
                        end in
          encode_rtype OP funct3 F7_MULDIV rd_z rs1_z rs2_z

      | MTYPEW _ rs1 rs2 rd op =>
          let rs1_z := reg_id_to_Z rs1 in
          let rs2_z := reg_id_to_Z rs2 in
          let rd_z := reg_id_to_Z rd in
          let funct3 := match op with
                        | MULW  => F3_MUL
                        | DIVW  => F3_DIV
                        | DIVUW => F3_DIVU
                        | REMW  => F3_REM
                        | REMUW => F3_REMU
                        end in
          encode_rtype OP_32 funct3 F7_MULDIV rd_z rs1_z rs2_z

      | ATYPE _ rs1 rs2 rd width aq rl op =>
          let rs1_z := reg_id_to_Z rs1 in
          let rs2_z := reg_id_to_Z rs2 in
          let rd_z := reg_id_to_Z rd in
          let funct3 := match width with
                        | arch.Word => F3_AMO_W
                        | arch.Doubleword => F3_AMO_D
                        | _ => F3_AMO_W  (* default to Word for invalid widths *)
                        end in
          let funct5 := match op with
                        | LR      => F5_LR
                        | SC      => F5_SC
                        | AMOSWAP => F5_AMOSWAP
                        | AMOADD  => F5_AMOADD
                        | AMOXOR  => F5_AMOXOR
                        | AMOAND  => F5_AMOAND
                        | AMOOR   => F5_AMOOR
                        | AMOMIN  => F5_AMOMIN
                        | AMOMAX  => F5_AMOMAX
                        | AMOMINU => F5_AMOMINU
                        | AMOMAXU => F5_AMOMAXU
                        end in
          encode_atype funct5 aq rl rd_z rs1_z rs2_z funct3

      | CSRTYPE _ csr rs1 rd op =>
          (* CSR instructions use I-type format: csr[11:0] | rs1 | funct3 | rd | SYSTEM *)
          let csr_z := bv_to_imm_Z csr in
          let rs1_z := reg_id_to_Z rs1 in
          let rd_z := reg_id_to_Z rd in
          let funct3 := match op with
                        | CSRRW => F3_CSRRW
                        | CSRRS => F3_CSRRS
                        | CSRRC => F3_CSRRC
                        end in
          encode_itype SYSTEM_OP funct3 rd_z rs1_z csr_z

      | CSRITYPE _ csr uimm rd op =>
          (* CSR immediate instructions: csr[11:0] | uimm[4:0] | funct3 | rd | SYSTEM *)
          let csr_z := bv_to_imm_Z csr in
          let uimm_z := bv_to_imm_Z uimm in
          let rd_z := reg_id_to_Z rd in
          let funct3 := match op with
                        | CSRRWI => F3_CSRRWI
                        | CSRRSI => F3_CSRRSI
                        | CSRRCI => F3_CSRRCI
                        end in
          encode_itype SYSTEM_OP funct3 rd_z uimm_z csr_z

      (* MRET: Machine-mode return - encoded as funct12 | rs1=0 | funct3=0 | rd=0 | SYSTEM *)
      | MRET _ =>
          encode_itype SYSTEM_OP F3_PRIV 0 0 F12_MRET

      (* FENCE: Memory ordering - encoded as fm(4) | pred(4) | succ(4) | rs1=0 | funct3=0 | rd=0 | MISC_MEM
         The 12-bit immediate encodes: fm(upper 4) | pred(middle 4) | succ(lower 4)
         We set fm=0 (standard fence) *)
      | FENCE _ pred succ =>
          let pred_z := bv_to_imm_Z pred in
          let succ_z := bv_to_imm_Z succ in
          let imm := Z.shiftl pred_z 4 + succ_z in  (* fm=0, so imm = pred << 4 | succ *)
          encode_itype MISC_MEM F3_FENCE 0 0 imm

      (* F extension: Load floating-point word (I-type) *)
      | FLOAD _ imm rs1 fd =>
          let imm_z := bv_to_imm_Z imm in
          let rs1_z := reg_id_to_Z rs1 in
          let fd_z := reg_id_to_Z fd in
          encode_itype LOAD_FP F3_FLW fd_z rs1_z imm_z

      (* F extension: Store floating-point word (S-type) *)
      | FSTORE _ imm rs1 fs2 =>
          let imm_z := bv_to_imm_Z imm in
          let rs1_z := reg_id_to_Z rs1 in
          let fs2_z := reg_id_to_Z fs2 in
          encode_stype STORE_FP F3_FSW rs1_z fs2_z imm_z

      (* F extension: Floating-point arithmetic (R-type) *)
      | FARITH _ fs1 fs2 fd rm op =>
          let fs1_z := reg_id_to_Z fs1 in
          let fs2_z := reg_id_to_Z fs2 in
          let fd_z := reg_id_to_Z fd in
          let rm_z := bv_to_imm_Z rm in
          let funct7 := match op with
                        | FADD_S => F7_FADD_S
                        | FSUB_S => F7_FSUB_S
                        | FMUL_S => F7_FMUL_S
                        | FDIV_S => F7_FDIV_S
                        end in
          encode_rtype OP_FP rm_z funct7 fd_z fs1_z fs2_z

      (* F extension: Floating-point square root (R-type, rs2=0) *)
      | FSQRT _ fs1 fd rm =>
          let fs1_z := reg_id_to_Z fs1 in
          let fd_z := reg_id_to_Z fd in
          let rm_z := bv_to_imm_Z rm in
          encode_rtype OP_FP rm_z F7_FSQRT_S fd_z fs1_z 0

      (* F extension: FMA operations (R4-type) *)
      | FFMA _ fs1 fs2 fs3 fd rm op =>
          let fs1_z := reg_id_to_Z fs1 in
          let fs2_z := reg_id_to_Z fs2 in
          let fs3_z := reg_id_to_Z fs3 in
          let fd_z := reg_id_to_Z fd in
          let rm_z := bv_to_imm_Z rm in
          let opcode := match op with
                        | FMADD_S => MADD
                        | FMSUB_S => MSUB
                        | FNMADD_S => NMADD
                        | FNMSUB_S => NMSUB
                        end in
          encode_r4type opcode fd_z fs1_z fs2_z fs3_z rm_z FMT_S

      (* F extension: Sign injection (R-type) *)
      | FSGNJ _ fs1 fs2 fd op =>
          let fs1_z := reg_id_to_Z fs1 in
          let fs2_z := reg_id_to_Z fs2 in
          let fd_z := reg_id_to_Z fd in
          let funct3 := match op with
                        | FSGNJ_S => F3_FSGNJ_S
                        | FSGNJN_S => F3_FSGNJN_S
                        | FSGNJX_S => F3_FSGNJX_S
                        end in
          encode_rtype OP_FP funct3 F7_FSGNJ_S fd_z fs1_z fs2_z

      (* F extension: Min/Max (R-type) *)
      | FMINMAX _ fs1 fs2 fd op =>
          let fs1_z := reg_id_to_Z fs1 in
          let fs2_z := reg_id_to_Z fs2 in
          let fd_z := reg_id_to_Z fd in
          let funct3 := match op with
                        | FMIN_S => F3_FMIN_S
                        | FMAX_S => F3_FMAX_S
                        end in
          encode_rtype OP_FP funct3 F7_FMINMAX_S fd_z fs1_z fs2_z

      (* F extension: Comparison (R-type, result to integer register) *)
      | FCMP _ fs1 fs2 rd op =>
          let fs1_z := reg_id_to_Z fs1 in
          let fs2_z := reg_id_to_Z fs2 in
          let rd_z := reg_id_to_Z rd in
          let funct3 := match op with
                        | FEQ_S => F3_FEQ_S
                        | FLT_S => F3_FLT_S
                        | FLE_S => F3_FLE_S
                        end in
          encode_rtype OP_FP funct3 F7_FCMP_S rd_z fs1_z fs2_z

      (* F extension: Float-to-int conversion (R-type) *)
      | FCVT_F2I _ fs1 rd rm op =>
          let fs1_z := reg_id_to_Z fs1 in
          let rd_z := reg_id_to_Z rd in
          let rm_z := bv_to_imm_Z rm in
          let rs2_z := match op with
                       | FCVT_W_S => RS2_FCVT_W
                       | FCVT_WU_S => RS2_FCVT_WU
                       end in
          encode_rtype OP_FP rm_z F7_FCVT_W_S rd_z fs1_z rs2_z

      (* F extension: Int-to-float conversion (R-type) *)
      | FCVT_I2F _ rs1 fd rm op =>
          let rs1_z := reg_id_to_Z rs1 in
          let fd_z := reg_id_to_Z fd in
          let rm_z := bv_to_imm_Z rm in
          let rs2_z := match op with
                       | FCVT_S_W => RS2_FCVT_W
                       | FCVT_S_WU => RS2_FCVT_WU
                       end in
          encode_rtype OP_FP rm_z F7_FCVT_S_W fd_z rs1_z rs2_z

      (* F extension: Move FP bits to integer register (R-type) *)
      | FMV_X_W _ fs1 rd =>
          let fs1_z := reg_id_to_Z fs1 in
          let rd_z := reg_id_to_Z rd in
          encode_rtype OP_FP F3_FMV_X_W F7_FMV_X_W rd_z fs1_z 0

      (* F extension: Move integer bits to FP register (R-type) *)
      | FMV_W_X _ rs1 fd =>
          let rs1_z := reg_id_to_Z rs1 in
          let fd_z := reg_id_to_Z fd in
          encode_rtype OP_FP F3_FMV_X_W F7_FMV_W_X fd_z rs1_z 0

      (* F extension: Classify floating-point value (R-type) *)
      | FCLASS _ fs1 rd =>
          let fs1_z := reg_id_to_Z fs1 in
          let rd_z := reg_id_to_Z rd in
          encode_rtype OP_FP F3_FCLASS_S F7_FMV_X_W rd_z fs1_z 0

      (* RV64F extension: Float-to-64bit-int conversion (R-type) *)
      | FCVT_F2I64 _ fs1 rd rm op =>
          let fs1_z := reg_id_to_Z fs1 in
          let rd_z := reg_id_to_Z rd in
          let rm_z := bv_to_imm_Z rm in
          let rs2_z := match op with
                       | FCVT_L_S => RS2_FCVT_L
                       | FCVT_LU_S => RS2_FCVT_LU
                       end in
          encode_rtype OP_FP rm_z F7_FCVT_W_S rd_z fs1_z rs2_z

      (* RV64F extension: 64bit-int-to-float conversion (R-type) *)
      | FCVT_I642F _ rs1 fd rm op =>
          let rs1_z := reg_id_to_Z rs1 in
          let fd_z := reg_id_to_Z fd in
          let rm_z := bv_to_imm_Z rm in
          let rs2_z := match op with
                       | FCVT_S_L => RS2_FCVT_L
                       | FCVT_S_LU => RS2_FCVT_LU
                       end in
          encode_rtype OP_FP rm_z F7_FCVT_S_W fd_z rs1_z rs2_z

      | ILLEGAL _ =>
          Z_to_bv 32 0  (* Return all-zeros for illegal instructions *)
      end.

  End Encoder.

