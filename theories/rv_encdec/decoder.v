(** Binary Instruction Decode Module

    This module provides instruction decoding for binary 32-bit RISC-V instructions.

    It provides:
    - Bit field extraction from 32-bit instruction words
    - Immediate reconstruction for all RISC-V instruction formats
    - Decoding from binary to the structured instr type
*)

Require Import RiscVITree.arch.
Require Import RiscVITree.instruction.
Require Import RiscVITree.data.
Require Import RiscVITree.events.
Require Import RiscVITree.interpreter.
Require Import RiscVITree.data.stdpp_impl.
Require Import RiscVITree.extensions.I.base_insts.
Require Import RiscVITree.extensions.M.base_insts.
Require Import RiscVITree.extensions.A.base_insts.
Require Import RiscVITree.extensions.Zicsr.base_insts.
Require Import RiscVITree.extensions.F.base_insts.
Require Import RiscVITree.rv_encdec.opcodes.
From Stdlib Require Import NArith.NArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lists.List.
Require Import stdpp.fin.
Require Import stdpp.option.
Import ListNotations.

Local Open Scope N_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.

Section Decoder.
  Context `{BitVec}.

  Definition instruction : Type := bv 32.

  (** * Bit Field Extraction Functions

      These functions extract specific bit fields from a 32-bit
      instruction word according to RISC-V instruction formats.
  *)

  (** Extract opcode field (bits 6:0) *)
  Definition extract_opcode (inst : bv 32) : bv 7 :=
    bv_extract 0 7 inst.

  (** Extract rd field (bits 11:7) *)
  Definition extract_rd (inst : bv 32) : bv 5 :=
    bv_extract 7 5 inst.

  (** Extract funct3 field (bits 14:12) *)
  Definition extract_funct3 (inst : bv 32) : bv 3 :=
    bv_extract 12 3 inst.

  (** Extract rs1 field (bits 19:15) *)
  Definition extract_rs1 (inst : bv 32) : bv 5 :=
    bv_extract 15 5 inst.

  (** Extract rs2 field (bits 24:20) *)
  Definition extract_rs2 (inst : bv 32) : bv 5 :=
    bv_extract 20 5 inst.

  (** Extract funct7 field (bits 31:25) *)
  Definition extract_funct7 (inst : bv 32) : bv 7 :=
    bv_extract 25 7 inst.

  (** Extract funct5 field (bits 31:27) - used for A extension *)
  Definition extract_funct5 (inst : bv 32) : bv 5 :=
    bv_extract 27 5 inst.

  (** Extract aq (acquire) bit (bit 26) - used for A extension *)
  Definition extract_aq (inst : bv 32) : bool :=
    bv_test_bit inst 26.

  (** Extract rl (release) bit (bit 25) - used for A extension *)
  Definition extract_rl (inst : bv 32) : bool :=
    bv_test_bit inst 25.

  (** Extract rs3 field (bits 31:27) - used for F extension R4-type *)
  Definition extract_rs3 (inst : bv 32) : bv 5 :=
    bv_extract 27 5 inst.

  (** Extract format field (bits 26:25) - used for F extension *)
  Definition extract_fmt (inst : bv 32) : bv 2 :=
    bv_extract 25 2 inst.

  (** Extract rounding mode field (bits 14:12) - same as funct3, used for F extension *)
  Definition extract_rm (inst : bv 32) : bv 3 :=
    bv_extract 12 3 inst.

  (** * Immediate Reconstruction Functions

      RISC-V instruction formats encode immediates in scrambled
      bit positions. These functions reconstruct the immediates
      in their proper order.
  *)

  (** Reconstruct I-type immediate (bits 31:20)
      Used for: ADDI, SLTI, SLTIU, ANDI, ORI, XORI, loads, JALR
  *)
  Definition reconstruct_imm_i (inst : bv 32) : bv 12 :=
    bv_extract 20 12 inst.

  (** Reconstruct S-type immediate: {bits[31:25], bits[11:7]}
      Used for: SB, SH, SW (store instructions)
  *)
  Definition reconstruct_imm_s (inst : bv 32) : bv 12 :=
    let imm_11_5 := bv_extract 25 7 inst in
    let imm_4_0 := bv_extract 7 5 inst in
    bv_concat 12 imm_11_5 imm_4_0.

  (** Reconstruct B-type immediate: {bit[31], bit[7], bits[30:25], bits[11:8], 0}
      Used for: BEQ, BNE, BLT, BGE, BLTU, BGEU

      Encoding from Sail RISC-V:
        inst[31]    = imm[11]  (sign bit)
        inst[7]     = imm[10]
        inst[30:25] = imm[9:4]
        inst[11:8]  = imm[3:0]
        imm[0]      = 0 (implicit, for 2-byte alignment)

      Result: 13-bit signed immediate with range [-4096, 4094]
  *)
  Definition reconstruct_imm_b (inst : bv 32) : bv 13 :=
    let imm_12 := bv_extract 31 1 inst in       (* bit 31 → imm[11] *)
    let imm_11 := bv_extract 7 1 inst in        (* bit 7 → imm[10] *)
    let imm_10_5 := bv_extract 25 6 inst in      (* bits 30:25 → imm[9:4] *)
    let imm_4_1 := bv_extract 8 4 inst in       (* bits 11:8 → imm[3:0] *)
    let imm_0 := Z_to_bv 1 0 in                 (* imm[0] = 0 *)
    (* Concatenate: {imm[11], imm[10], imm[9:4], imm[3:0], imm[0]} *)
    bv_concat 13
      (bv_concat 12
        (bv_concat 8
          (bv_concat 2 imm_12 imm_11)
          imm_10_5)
        imm_4_1)
      imm_0.

  (** Reconstruct U-type immediate: bits[31:12]
      Used for: LUI, AUIPC
      Note: The lower 12 bits are implicitly zero
  *)
  Definition reconstruct_imm_u (inst : bv 32) : bv 20 :=
    bv_extract 12 20 inst.

  (** Reconstruct J-type immediate: {bit[31], bits[19:12], bit[20], bits[30:21], 0}
      Used for: JAL

      Encoding from Sail RISC-V:
        inst[31]    = imm[20]  (sign bit)
        inst[19:12] = imm[19:12]
        inst[20]    = imm[11]
        inst[30:21] = imm[10:1]
        imm[0]      = 0 (implicit, for 2-byte alignment)

      Result: 21-bit signed immediate with range [-1048576, 1048574]
  *)
  Definition reconstruct_imm_j (inst : bv 32) : bv 21 :=
    let imm_20 := bv_extract 31 1 inst in       (* bit 31 → imm[20] *)
    let imm_19_12 := bv_extract 12 8 inst in    (* bits 19:12 → imm[19:12] *)
    let imm_11 := bv_extract 20 1 inst in       (* bit 20 → imm[11] *)
    let imm_10_1 := bv_extract 21 10 inst in    (* bits 30:21 → imm[10:1] *)
    let imm_0 := Z_to_bv 1 0 in                 (* imm[0] = 0 *)
    (* Concatenate: {imm[20], imm[19:12], imm[11], imm[10:1], imm[0]} *)
    bv_concat 21
      (bv_concat 20
        (bv_concat 10
          (bv_concat 9 imm_20 imm_19_12)
          imm_11)
        imm_10_1)
      imm_0.

  (** * Helper Functions *)

  (** Convert 5-bit register field to reg_id with bounds checking.
        Returns None if the register number is >= num_regs.
  *)
  Definition bv5_to_reg_id (nregs : nat) (r : bv 5) : option (reg_id nregs) :=
    let n := Z.to_nat (bv_to_Z r) in
    match decide (n < nregs) with
    | left H => Some (@nat_to_fin n nregs H)
    | right _ => None
    end.

  (** Compare bitvector with constant *)
  Definition bv_eq_const {n} (v : bv n) (c : Z) : bool :=
    bv_equal v (Z_to_bv n c).

  (** * Format-Specific Decoders *)

  (** Decode R-type instruction (register-register operations)
      Format: funct7 | rs2 | rs1 | funct3 | rd | opcode

      Uses option monad to propagate register validation failures.
  *)
  Definition decode_rtype (n : nat) (inst : bv 32) : option (instr (reg_id n)) :=
      let funct3 := extract_funct3 inst in
      let funct7 := extract_funct7 inst in
      rs1 ← bv5_to_reg_id n (extract_rs1 inst);
      rs2 ← bv5_to_reg_id n (extract_rs2 inst);
      rd ← bv5_to_reg_id n (extract_rd inst);
      (* Decode operation based on funct3 and funct7 *)
      if bv_eq_const funct3 F3_ADD then
        if bv_eq_const funct7 F7_NORM then
          Some (RTYPE _ rs1 rs2 rd ADD)
        else if bv_eq_const funct7 F7_ALT then
          Some (RTYPE _ rs1 rs2 rd SUB)
        else None
      else if bv_eq_const funct3 F3_SLT then
        Some (RTYPE _ rs1 rs2 rd SLT)
      else if bv_eq_const funct3 F3_SLTU then
        Some (RTYPE _ rs1 rs2 rd SLTU)
      else if bv_eq_const funct3 F3_AND then
        Some (RTYPE _ rs1 rs2 rd AND)
      else if bv_eq_const funct3 F3_OR then
        Some (RTYPE _ rs1 rs2 rd OR)
      else if bv_eq_const funct3 F3_XOR then
        Some (RTYPE _ rs1 rs2 rd XOR)
      else if bv_eq_const funct3 F3_SLL then
        Some (RTYPE _ rs1 rs2 rd SLL)
      else if bv_eq_const funct3 F3_SR then
        if bv_eq_const funct7 F7_NORM then
          Some (RTYPE _ rs1 rs2 rd SRL)
        else if bv_eq_const funct7 F7_ALT then
          Some (RTYPE _ rs1 rs2 rd SRA)
        else None
      else None.
  (** Decode I-type ALU instruction (immediate operations)
      Format: imm[11:0] | rs1 | funct3 | rd | opcode

      Uses option monad to propagate register validation failures.
  *)
  Definition decode_itype (n : nat) (inst : bv 32) : option (instr (reg_id n)) :=
    let funct3 := extract_funct3 inst in
    let imm := reconstruct_imm_i inst in
    rs1 ← bv5_to_reg_id n (extract_rs1 inst);
    rd ← bv5_to_reg_id n (extract_rd inst);
    if bv_eq_const funct3 F3_ADD then
      Some (ITYPE _ imm rs1 rd ADDI)
    else if bv_eq_const funct3 F3_SLT then
      Some (ITYPE _ imm rs1 rd SLTI)
    else if bv_eq_const funct3 F3_SLTU then
      Some (ITYPE _ imm rs1 rd SLTIU)
    else if bv_eq_const funct3 F3_AND then
      Some (ITYPE _ imm rs1 rd ANDI)
    else if bv_eq_const funct3 F3_OR then
      Some (ITYPE _ imm rs1 rd ORI)
    else if bv_eq_const funct3 F3_XOR then
      Some (ITYPE _ imm rs1 rd XORI)
    else None.

  (** Decode shift immediate instruction
      Format: 0 | shamt[5:0] | rs1 | funct3 | rd | opcode
      Note: For RV32, bit 25 must be 0 (checked via funct7)

      Uses option monad to propagate register validation failures.
  *)
  Definition decode_shiftiop (is_rv64 : bool) (n : nat) (inst : bv 32) : option (instr (reg_id n)) :=
    let funct3 := extract_funct3 inst in
      let shamt := bv_extract 20 6 inst in
      let funct6 := bv_extract 26 6 inst in  (* Extract upper 6 bits *)
      let shamt_bit5 := bv_extract 25 1 inst in  (* Extract bit 25 (shamt[5]) *)
      rs1 ← bv5_to_reg_id n (extract_rs1 inst);
      rd ← bv5_to_reg_id n (extract_rd inst);
      (* For RV32I, check that shamt[5] is 0 *)
      if negb is_rv64 && negb (bv_eq_const shamt_bit5 0) then
        None
      else
        if bv_eq_const funct3 F3_SLL then
          if bv_eq_const funct6 F6_NORM then
            Some (SHIFTIOP _ shamt rs1 rd SLLI)
          else None
        else if bv_eq_const funct3 F3_SR then
          if bv_eq_const funct6 F6_NORM then
            Some (SHIFTIOP _ shamt rs1 rd SRLI)
          else if bv_eq_const funct6 F6_ALT then
            Some (SHIFTIOP _ shamt rs1 rd SRAI)
          else None
        else None.

  (** Decode B-type instruction (branch operations)
      Format: imm[12|10:5] | rs2 | rs1 | funct3 | imm[4:1|11] | opcode

      Uses option monad to propagate register validation failures.
  *)
  Definition decode_btype (n : nat) (inst : bv 32) : option (instr (reg_id n)) :=
    let funct3 := extract_funct3 inst in
    let imm := reconstruct_imm_b inst in
    rs1 ← bv5_to_reg_id n (extract_rs1 inst);
    rs2 ← bv5_to_reg_id n (extract_rs2 inst);
    if bv_eq_const funct3 F3_BEQ then
      Some (BTYPE _ imm rs1 rs2 BEQ)
    else if bv_eq_const funct3 F3_BNE then
      Some (BTYPE _ imm rs1 rs2 BNE)
    else if bv_eq_const funct3 F3_BLT then
      Some (BTYPE _ imm rs1 rs2 BLT)
    else if bv_eq_const funct3 F3_BGE then
      Some (BTYPE _ imm rs1 rs2 BGE)
    else if bv_eq_const funct3 F3_BLTU then
      Some (BTYPE _ imm rs1 rs2 BLTU)
    else if bv_eq_const funct3 F3_BGEU then
      Some (BTYPE _ imm rs1 rs2 BGEU)
    else None.

  (** Decode U-type instruction (upper immediate)
      Format: imm[31:12] | rd | opcode

      Uses option monad to propagate register validation failures.
  *)
  Definition decode_utype (n : nat) (inst : bv 32) (opcode_val : bv 7) : option (instr (reg_id n)) :=
    let imm := reconstruct_imm_u inst in
    rd ← bv5_to_reg_id n (extract_rd inst);
    if bv_eq_const opcode_val LUI_OP then
      Some (UTYPE _ imm rd LUI)
    else if bv_eq_const opcode_val AUIPC_OP then
      Some (UTYPE _ imm rd AUIPC)
    else None.

      (** Decode J-type instruction (JAL)
        Format: imm[20|10:1|11|19:12] | rd | opcode

        Uses option monad to propagate register validation failures.
    *)
    Definition decode_jtype (n: nat) (inst : bv 32) : option (instr (reg_id n))  :=
      let imm := reconstruct_imm_j inst in
      rd ← bv5_to_reg_id n (extract_rd inst);
      Some (JALTYPE _ imm rd).

    (** Decode ADDIW instruction (RV64I I-type 32-bit immediate)
        Format: imm[11:0] | rs1 | funct3 | rd | OP_IMM_32

        Uses option monad to propagate register validation failures.
    *)
    Definition decode_addiwop (n: nat) (inst : bv 32) : option (instr (reg_id n)) :=
      let funct3 := extract_funct3 inst in
      let imm := reconstruct_imm_i inst in
      rs1 ← bv5_to_reg_id n (extract_rs1 inst);
      rd ← bv5_to_reg_id n (extract_rd inst);
      if bv_eq_const funct3 F3_ADD then
        Some (ADDIWOP _ imm rs1 rd)
      else None.

    (** Decode RTYPEW instruction (RV64I R-type 32-bit operations)
        Format: funct7 | rs2 | rs1 | funct3 | rd | OP_32

        Uses option monad to propagate register validation failures.
    *)
    Definition decode_rtypew (n:nat) (inst : bv 32) : option (instr (reg_id n)) :=
      let funct3 := extract_funct3 inst in
      let funct7 := extract_funct7 inst in
      rs1 ← bv5_to_reg_id n (extract_rs1 inst);
      rs2 ← bv5_to_reg_id n (extract_rs2 inst);
      rd ← bv5_to_reg_id n (extract_rd inst);
      if bv_eq_const funct3 F3_ADD then
        if bv_eq_const funct7 F7_NORM then
          Some (RTYPEW _ rs1 rs2 rd ADDW)
        else if bv_eq_const funct7 F7_ALT then
          Some (RTYPEW _ rs1 rs2 rd SUBW)
        else None
      else if bv_eq_const funct3 F3_SLL then
        if bv_eq_const funct7 F7_NORM then
          Some (RTYPEW _ rs1 rs2 rd SLLW)
        else None
      else if bv_eq_const funct3 F3_SR then
        if bv_eq_const funct7 F7_NORM then
          Some (RTYPEW _ rs1 rs2 rd SRLW)
        else if bv_eq_const funct7 F7_ALT then
          Some (RTYPEW _ rs1 rs2 rd SRAW)
        else None
      else None.


    (** Decode LOAD instruction (I-type format)
        Format: imm[11:0] | rs1 | funct3 | rd | LOAD

        Sail encoding: funct3 = bool_bit(is_unsigned) @ width_enc(width)
        where width_enc: BYTE->0b00, HALF->0b01, WORD->0b10, DOUBLE->0b11

        funct3 values:
        - 0b000 (0): LB  (signed byte)
        - 0b001 (1): LH  (signed half)
        - 0b010 (2): LW  (signed word)
        - 0b011 (3): LD  (doubleword, RV64 only)
        - 0b100 (4): LBU (unsigned byte)
        - 0b101 (5): LHU (unsigned half)
        - 0b110 (6): LWU (unsigned word, RV64 only)
    *)
    Definition decode_load (is_rv64 : bool) (n : nat) (inst : bv 32) : option (instr (reg_id n)) :=
      let funct3 := extract_funct3 inst in
      let imm := reconstruct_imm_i inst in
      rs1 ← bv5_to_reg_id n (extract_rs1 inst);
      rd ← bv5_to_reg_id n (extract_rd inst);
      if bv_eq_const funct3 F3_LB then
        Some (LOAD _ imm rs1 rd false arch.Byte)
      else if bv_eq_const funct3 F3_LH then
        Some (LOAD _ imm rs1 rd false arch.Half)
      else if bv_eq_const funct3 F3_LW then
        Some (LOAD _ imm rs1 rd false arch.Word)
      else if bv_eq_const funct3 F3_LD then
        if is_rv64 then Some (LOAD _ imm rs1 rd false arch.Doubleword)
        else None
      else if bv_eq_const funct3 F3_LBU then
        Some (LOAD _ imm rs1 rd true arch.Byte)
      else if bv_eq_const funct3 F3_LHU then
        Some (LOAD _ imm rs1 rd true arch.Half)
      else if bv_eq_const funct3 F3_LWU then
        if is_rv64 then Some (LOAD _ imm rs1 rd true arch.Word)
        else None
      else None.

    (** Decode STORE instruction (S-type format)
        Format: imm[11:5] | rs2 | rs1 | funct3 | imm[4:0] | STORE

        Sail encoding: funct3 = 0b0 @ width_enc(width)

        funct3 values:
        - 0b000 (0): SB (store byte)
        - 0b001 (1): SH (store half)
        - 0b010 (2): SW (store word)
        - 0b011 (3): SD (store doubleword, RV64 only)
    *)
    Definition decode_store (is_rv64 : bool) (n : nat) (inst : bv 32) : option (instr (reg_id n)) :=
      let funct3 := extract_funct3 inst in
      let imm := reconstruct_imm_s inst in
      rs1 ← bv5_to_reg_id n (extract_rs1 inst);
      rs2 ← bv5_to_reg_id n (extract_rs2 inst);
      if bv_eq_const funct3 F3_SB then
        Some (STORE _ imm rs1 rs2 arch.Byte)
      else if bv_eq_const funct3 F3_SH then
        Some (STORE _ imm rs1 rs2 arch.Half)
      else if bv_eq_const funct3 F3_SW then
        Some (STORE _ imm rs1 rs2 arch.Word)
      else if bv_eq_const funct3 F3_SD then
        if is_rv64 then Some (STORE _ imm rs1 rs2 arch.Doubleword)
        else None
      else None.

    (** Decode JALR instruction (I-type format)
        Format: imm[11:0] | rs1 | funct3 | rd | JALR

        funct3 must be 0b000 (0)
    *)
    Definition decode_jalr (n : nat) (inst : bv 32) : option (instr (reg_id n)) :=
      let funct3 := extract_funct3 inst in
      let imm := reconstruct_imm_i inst in
      rs1 ← bv5_to_reg_id n (extract_rs1 inst);
      rd ← bv5_to_reg_id n (extract_rd inst);
      if bv_eq_const funct3 0 then
        Some (JALRTYPE _ imm rs1 rd)
      else None.

    (** Decode M-type instruction (M extension multiplication/division)
        Format: funct7=1 | rs2 | rs1 | funct3 | rd | OP (0x33)

        funct3 values:
        - 0: MUL
        - 1: MULH
        - 2: MULHSU
        - 3: MULHU
        - 4: DIV
        - 5: DIVU
        - 6: REM
        - 7: REMU
    *)
    Definition decode_mtype (n : nat) (inst : bv 32) : option (instr (reg_id n)) :=
      let funct3 := extract_funct3 inst in
      rs1 ← bv5_to_reg_id n (extract_rs1 inst);
      rs2 ← bv5_to_reg_id n (extract_rs2 inst);
      rd ← bv5_to_reg_id n (extract_rd inst);
      if bv_eq_const funct3 F3_MUL then
        Some (MTYPE _ rs1 rs2 rd MUL)
      else if bv_eq_const funct3 F3_MULH then
        Some (MTYPE _ rs1 rs2 rd MULH)
      else if bv_eq_const funct3 F3_MULHSU then
        Some (MTYPE _ rs1 rs2 rd MULHSU)
      else if bv_eq_const funct3 F3_MULHU then
        Some (MTYPE _ rs1 rs2 rd MULHU)
      else if bv_eq_const funct3 F3_DIV then
        Some (MTYPE _ rs1 rs2 rd DIV)
      else if bv_eq_const funct3 F3_DIVU then
        Some (MTYPE _ rs1 rs2 rd DIVU)
      else if bv_eq_const funct3 F3_REM then
        Some (MTYPE _ rs1 rs2 rd REM)
      else if bv_eq_const funct3 F3_REMU then
        Some (MTYPE _ rs1 rs2 rd REMU)
      else None.

    (** Decode M-type word instruction (RV64M only)
        Format: funct7=1 | rs2 | rs1 | funct3 | rd | OP_32 (0x3B)

        funct3 values:
        - 0: MULW
        - 4: DIVW
        - 5: DIVUW
        - 6: REMW
        - 7: REMUW
    *)
    Definition decode_mtypew (n : nat) (inst : bv 32) : option (instr (reg_id n)) :=
      let funct3 := extract_funct3 inst in
      rs1 ← bv5_to_reg_id n (extract_rs1 inst);
      rs2 ← bv5_to_reg_id n (extract_rs2 inst);
      rd ← bv5_to_reg_id n (extract_rd inst);
      if bv_eq_const funct3 F3_MUL then
        Some (MTYPEW _ rs1 rs2 rd MULW)
      else if bv_eq_const funct3 F3_DIV then
        Some (MTYPEW _ rs1 rs2 rd DIVW)
      else if bv_eq_const funct3 F3_DIVU then
        Some (MTYPEW _ rs1 rs2 rd DIVUW)
      else if bv_eq_const funct3 F3_REM then
        Some (MTYPEW _ rs1 rs2 rd REMW)
      else if bv_eq_const funct3 F3_REMU then
        Some (MTYPEW _ rs1 rs2 rd REMUW)
      else None.

    (** Decode A-type instruction (A extension atomic operations)
        Format: funct5 | aq | rl | rs2 | rs1 | funct3 | rd | AMO (0x2F)

        funct3 values:
        - 0b010 (2): .W (32-bit)
        - 0b011 (3): .D (64-bit, RV64 only)

        funct5 values:
        - 0b00010 (2):  LR
        - 0b00011 (3):  SC
        - 0b00001 (1):  AMOSWAP
        - 0b00000 (0):  AMOADD
        - 0b00100 (4):  AMOXOR
        - 0b01100 (12): AMOAND
        - 0b01000 (8):  AMOOR
        - 0b10000 (16): AMOMIN
        - 0b10100 (20): AMOMAX
        - 0b11000 (24): AMOMINU
        - 0b11100 (28): AMOMAXU
    *)
    Definition decode_atype (is_rv64 : bool) (n : nat) (inst : bv 32) : option (instr (reg_id n)) :=
      let funct3 := extract_funct3 inst in
      let funct5 := extract_funct5 inst in
      let aq := extract_aq inst in
      let rl := extract_rl inst in
      rs1 ← bv5_to_reg_id n (extract_rs1 inst);
      rs2 ← bv5_to_reg_id n (extract_rs2 inst);
      rd ← bv5_to_reg_id n (extract_rd inst);
      (* Determine width from funct3 *)
      let width_opt :=
        if bv_eq_const funct3 F3_AMO_W then Some arch.Word
        else if bv_eq_const funct3 F3_AMO_D then
          if is_rv64 then Some arch.Doubleword else None
        else None in
      width ← width_opt;
      (* Determine operation from funct5 *)
      if bv_eq_const funct5 F5_LR then
        Some (ATYPE _ rs1 rs2 rd width aq rl LR)
      else if bv_eq_const funct5 F5_SC then
        Some (ATYPE _ rs1 rs2 rd width aq rl SC)
      else if bv_eq_const funct5 F5_AMOSWAP then
        Some (ATYPE _ rs1 rs2 rd width aq rl AMOSWAP)
      else if bv_eq_const funct5 F5_AMOADD then
        Some (ATYPE _ rs1 rs2 rd width aq rl AMOADD)
      else if bv_eq_const funct5 F5_AMOXOR then
        Some (ATYPE _ rs1 rs2 rd width aq rl AMOXOR)
      else if bv_eq_const funct5 F5_AMOAND then
        Some (ATYPE _ rs1 rs2 rd width aq rl AMOAND)
      else if bv_eq_const funct5 F5_AMOOR then
        Some (ATYPE _ rs1 rs2 rd width aq rl AMOOR)
      else if bv_eq_const funct5 F5_AMOMIN then
        Some (ATYPE _ rs1 rs2 rd width aq rl AMOMIN)
      else if bv_eq_const funct5 F5_AMOMAX then
        Some (ATYPE _ rs1 rs2 rd width aq rl AMOMAX)
      else if bv_eq_const funct5 F5_AMOMINU then
        Some (ATYPE _ rs1 rs2 rd width aq rl AMOMINU)
      else if bv_eq_const funct5 F5_AMOMAXU then
        Some (ATYPE _ rs1 rs2 rd width aq rl AMOMAXU)
      else None.

    (** Decode SYSTEM instruction with funct3=0 (privileged instructions)
        Format: funct12[11:0] | rs1=0 | funct3=0 | rd=0 | SYSTEM

        funct12 values:
        - 0x302: MRET - Machine-mode return
    *)
    Definition decode_priv (n : nat) (inst : bv 32) : option (instr (reg_id n)) :=
      let funct12 := reconstruct_imm_i inst in
      let rs1 := extract_rs1 inst in
      let rd := extract_rd inst in
      (* MRET: funct12=0x302, rs1=0, rd=0 *)
      if bv_eq_const funct12 F12_MRET then
        if bv_eq_const rs1 0 then
          if bv_eq_const rd 0 then
            Some (MRET _)
          else None
        else None
      else None.

    (** Decode FENCE instruction (memory ordering)
        Format: fm[31:28] | pred[27:24] | succ[23:20] | rs1=0 | funct3=0 | rd=0 | MISC_MEM (0x0F)

        FENCE orders memory accesses. The pred and succ fields specify which
        types of accesses to order (IORW bits: I=input, O=output, R=read, W=write).
    *)
    Definition decode_fence (n : nat) (inst : bv 32) : option (instr (reg_id n)) :=
      let funct3 := extract_funct3 inst in
      let rs1 := extract_rs1 inst in
      let rd := extract_rd inst in
      (* FENCE: funct3=0, rs1=0, rd=0 (reserved fields) *)
      if bv_eq_const funct3 F3_FENCE then
        if bv_eq_const rs1 0 then
          if bv_eq_const rd 0 then
            let pred := bv_extract 24 4 inst in  (* bits 27:24 *)
            let succ := bv_extract 20 4 inst in  (* bits 23:20 *)
            Some (FENCE _ pred succ)
          else None
        else None
      else None.

    (** Decode CSR-type instruction (SYSTEM opcode with Zicsr funct3)
        Format: csr[11:0] | rs1/uimm | funct3 | rd | SYSTEM

        funct3 values:
        - 0b000 (0): PRIV   - Privileged instructions (MRET, SRET, etc.)
        - 0b001 (1): CSRRW  - CSR read/write with register source
        - 0b010 (2): CSRRS  - CSR read and set bits with register source
        - 0b011 (3): CSRRC  - CSR read and clear bits with register source
        - 0b101 (5): CSRRWI - CSR read/write with immediate
        - 0b110 (6): CSRRSI - CSR read and set bits with immediate
        - 0b111 (7): CSRRCI - CSR read and clear bits with immediate
    *)
    Definition decode_csrtype (n : nat) (inst : bv 32) : option (instr (reg_id n)) :=
      let funct3 := extract_funct3 inst in
      let csr := reconstruct_imm_i inst in  (* CSR address is in imm[11:0] field *)
      (* Handle privileged instructions (funct3=0) *)
      if bv_eq_const funct3 F3_PRIV then
        decode_priv n inst
      else
        rd ← bv5_to_reg_id n (extract_rd inst);
        if bv_eq_const funct3 F3_CSRRW then
          rs1 ← bv5_to_reg_id n (extract_rs1 inst);
          Some (CSRTYPE _ csr rs1 rd CSRRW)
        else if bv_eq_const funct3 F3_CSRRS then
          rs1 ← bv5_to_reg_id n (extract_rs1 inst);
          Some (CSRTYPE _ csr rs1 rd CSRRS)
        else if bv_eq_const funct3 F3_CSRRC then
          rs1 ← bv5_to_reg_id n (extract_rs1 inst);
          Some (CSRTYPE _ csr rs1 rd CSRRC)
        else if bv_eq_const funct3 F3_CSRRWI then
          let uimm := extract_rs1 inst in  (* 5-bit uimm is in rs1 field position *)
          Some (CSRITYPE _ csr uimm rd CSRRWI)
        else if bv_eq_const funct3 F3_CSRRSI then
          let uimm := extract_rs1 inst in
          Some (CSRITYPE _ csr uimm rd CSRRSI)
        else if bv_eq_const funct3 F3_CSRRCI then
          let uimm := extract_rs1 inst in
          Some (CSRITYPE _ csr uimm rd CSRRCI)
        else None.

    (** Decode FLW instruction (Load floating-point word)
        Format: imm[11:0] | rs1 | funct3=010 | fd | LOAD_FP (0x07)
    *)
    Definition decode_fload (n : nat) (inst : bv 32) : option (instr (reg_id n)) :=
      let funct3 := extract_funct3 inst in
      let imm := reconstruct_imm_i inst in
      rs1 ← bv5_to_reg_id n (extract_rs1 inst);
      fd ← bv5_to_reg_id n (extract_rd inst);
      if bv_eq_const funct3 F3_FLW then
        Some (FLOAD _ imm rs1 fd)
      else None.

    (** Decode FSW instruction (Store floating-point word)
        Format: imm[11:5] | fs2 | rs1 | funct3=010 | imm[4:0] | STORE_FP (0x27)
    *)
    Definition decode_fstore (n : nat) (inst : bv 32) : option (instr (reg_id n)) :=
      let funct3 := extract_funct3 inst in
      let imm := reconstruct_imm_s inst in
      rs1 ← bv5_to_reg_id n (extract_rs1 inst);
      fs2 ← bv5_to_reg_id n (extract_rs2 inst);
      if bv_eq_const funct3 F3_FSW then
        Some (FSTORE _ imm rs1 fs2)
      else None.

    (** Decode R4-type FMA instruction (Fused multiply-add)
        Format: rs3 | fmt | rs2 | rs1 | rm | rd | opcode
    *)
    Definition decode_ffma (n : nat) (inst : bv 32) (opcode : bv 7) : option (instr (reg_id n)) :=
      let fmt := extract_fmt inst in
      let rm := extract_rm inst in
      fs1 ← bv5_to_reg_id n (extract_rs1 inst);
      fs2 ← bv5_to_reg_id n (extract_rs2 inst);
      fs3 ← bv5_to_reg_id n (extract_rs3 inst);
      fd ← bv5_to_reg_id n (extract_rd inst);
      if bv_eq_const fmt FMT_S then
        if bv_eq_const opcode MADD then
          Some (FFMA _ fs1 fs2 fs3 fd rm FMADD_S)
        else if bv_eq_const opcode MSUB then
          Some (FFMA _ fs1 fs2 fs3 fd rm FMSUB_S)
        else if bv_eq_const opcode NMADD then
          Some (FFMA _ fs1 fs2 fs3 fd rm FNMADD_S)
        else if bv_eq_const opcode NMSUB then
          Some (FFMA _ fs1 fs2 fs3 fd rm FNMSUB_S)
        else None
      else None.

    (** Decode OP-FP instruction (Floating-point compute operations)
        Format: funct7 | rs2 | rs1 | rm | rd | OP_FP (0x53)
    *)
    Definition decode_op_fp (n : nat) (inst : bv 32) : option (instr (reg_id n)) :=
      let funct7 := extract_funct7 inst in
      let funct3 := extract_funct3 inst in
      let rm := extract_rm inst in
      let rs2_bv := extract_rs2 inst in
      fs1 ← bv5_to_reg_id n (extract_rs1 inst);
      fd ← bv5_to_reg_id n (extract_rd inst);

      (* Arithmetic operations: FADD.S, FSUB.S, FMUL.S, FDIV.S *)
      if bv_eq_const funct7 F7_FADD_S then
        fs2 ← bv5_to_reg_id n rs2_bv;
        Some (FARITH _ fs1 fs2 fd rm FADD_S)
      else if bv_eq_const funct7 F7_FSUB_S then
        fs2 ← bv5_to_reg_id n rs2_bv;
        Some (FARITH _ fs1 fs2 fd rm FSUB_S)
      else if bv_eq_const funct7 F7_FMUL_S then
        fs2 ← bv5_to_reg_id n rs2_bv;
        Some (FARITH _ fs1 fs2 fd rm FMUL_S)
      else if bv_eq_const funct7 F7_FDIV_S then
        fs2 ← bv5_to_reg_id n rs2_bv;
        Some (FARITH _ fs1 fs2 fd rm FDIV_S)

      (* FSQRT.S: rs2 must be 0 *)
      else if bv_eq_const funct7 F7_FSQRT_S then
        if bv_eq_const rs2_bv 0 then
          Some (FSQRT _ fs1 fd rm)
        else None

      (* Sign injection: FSGNJ.S, FSGNJN.S, FSGNJX.S *)
      else if bv_eq_const funct7 F7_FSGNJ_S then
        fs2 ← bv5_to_reg_id n rs2_bv;
        if bv_eq_const funct3 F3_FSGNJ_S then
          Some (FSGNJ _ fs1 fs2 fd FSGNJ_S)
        else if bv_eq_const funct3 F3_FSGNJN_S then
          Some (FSGNJ _ fs1 fs2 fd FSGNJN_S)
        else if bv_eq_const funct3 F3_FSGNJX_S then
          Some (FSGNJ _ fs1 fs2 fd FSGNJX_S)
        else None

      (* Min/Max: FMIN.S, FMAX.S *)
      else if bv_eq_const funct7 F7_FMINMAX_S then
        fs2 ← bv5_to_reg_id n rs2_bv;
        if bv_eq_const funct3 F3_FMIN_S then
          Some (FMINMAX _ fs1 fs2 fd FMIN_S)
        else if bv_eq_const funct3 F3_FMAX_S then
          Some (FMINMAX _ fs1 fs2 fd FMAX_S)
        else None

      (* Comparison: FEQ.S, FLT.S, FLE.S (result to integer register) *)
      else if bv_eq_const funct7 F7_FCMP_S then
        fs2 ← bv5_to_reg_id n rs2_bv;
        if bv_eq_const funct3 F3_FEQ_S then
          Some (FCMP _ fs1 fs2 fd FEQ_S)
        else if bv_eq_const funct3 F3_FLT_S then
          Some (FCMP _ fs1 fs2 fd FLT_S)
        else if bv_eq_const funct3 F3_FLE_S then
          Some (FCMP _ fs1 fs2 fd FLE_S)
        else None

      (* Float-to-int conversion: FCVT.W.S, FCVT.WU.S, FCVT.L.S, FCVT.LU.S *)
      else if bv_eq_const funct7 F7_FCVT_W_S then
        if bv_eq_const rs2_bv RS2_FCVT_W then
          Some (FCVT_F2I _ fs1 fd rm FCVT_W_S)
        else if bv_eq_const rs2_bv RS2_FCVT_WU then
          Some (FCVT_F2I _ fs1 fd rm FCVT_WU_S)
        (* RV64F: FCVT.L.S, FCVT.LU.S *)
        else if bv_eq_const rs2_bv RS2_FCVT_L then
          Some (FCVT_F2I64 _ fs1 fd rm FCVT_L_S)
        else if bv_eq_const rs2_bv RS2_FCVT_LU then
          Some (FCVT_F2I64 _ fs1 fd rm FCVT_LU_S)
        else None

      (* Int-to-float conversion: FCVT.S.W, FCVT.S.WU, FCVT.S.L, FCVT.S.LU
         Note: reuse fs1 which was already bound from extract_rs1 *)
      else if bv_eq_const funct7 F7_FCVT_S_W then
        if bv_eq_const rs2_bv RS2_FCVT_W then
          Some (FCVT_I2F _ fs1 fd rm FCVT_S_W)
        else if bv_eq_const rs2_bv RS2_FCVT_WU then
          Some (FCVT_I2F _ fs1 fd rm FCVT_S_WU)
        (* RV64F: FCVT.S.L, FCVT.S.LU *)
        else if bv_eq_const rs2_bv RS2_FCVT_L then
          Some (FCVT_I642F _ fs1 fd rm FCVT_S_L)
        else if bv_eq_const rs2_bv RS2_FCVT_LU then
          Some (FCVT_I642F _ fs1 fd rm FCVT_S_LU)
        else None

      (* FMV.X.W and FCLASS.S: both use funct7=112 *)
      else if bv_eq_const funct7 F7_FMV_X_W then
        if bv_eq_const rs2_bv 0 then
          if bv_eq_const funct3 F3_FMV_X_W then
            Some (FMV_X_W _ fs1 fd)
          else if bv_eq_const funct3 F3_FCLASS_S then
            Some (FCLASS _ fs1 fd)
          else None
        else None

      (* FMV.W.X: reuse fs1 which was already bound from extract_rs1 *)
      else if bv_eq_const funct7 F7_FMV_W_X then
        if bv_eq_const rs2_bv 0 then
          Some (FMV_W_X _ fs1 fd)
        else None

      else None.

  (** Helper to convert None to ILLEGAL *)
  Definition option_to_instr (n : nat) (o : option (instr (reg_id n))) : instr (reg_id n) :=
    match o with
    | Some i => i
    | None => ILLEGAL _
    end.

  (** * Main Decode Function

      Decode a 32-bit binary instruction word to the structured instr type.
      Returns ILLEGAL if the instruction is invalid, has illegal register fields,
      or is not implemented.
  *)
  (** * Main Decode Function

        Decode a 32-bit binary instruction word to the structured instr type.
        Returns ILLEGAL if the instruction is invalid, has illegal register fields,
        or is not implemented.
    *)
    Definition decode (is_rv64: bool) (n : nat) (inst : bv 32) : option (instr (reg_id n)) :=
      let opcode := extract_opcode inst in

      let result :=
        (* Dispatch based on opcode *)
        if bv_eq_const opcode OP then
          let funct7 := extract_funct7 inst in
          if bv_eq_const funct7 F7_MULDIV then
            decode_mtype n inst
          else
            decode_rtype n inst
        else if bv_eq_const opcode OP_IMM then
          let funct3 := extract_funct3 inst in
          (* Shift immediates use special encoding *)
          if bv_eq_const funct3 F3_SLL then
            decode_shiftiop is_rv64 n inst
          else if bv_eq_const funct3 F3_SR then
            decode_shiftiop is_rv64 n inst
          else
            decode_itype n inst
        else if bv_eq_const opcode BRANCH then
          decode_btype n inst
        else if bv_eq_const opcode LUI_OP then
          decode_utype n inst opcode
        else if bv_eq_const opcode AUIPC_OP then
          decode_utype n inst opcode
        else if bv_eq_const opcode JAL_OP then
          decode_jtype n inst
        else if bv_eq_const opcode OP_32 then
          let funct7 := extract_funct7 inst in
          if bv_eq_const funct7 F7_MULDIV then
            decode_mtypew n inst
          else
            decode_rtypew n inst
        else if bv_eq_const opcode OP_IMM_32 then
          decode_addiwop n inst
        else if bv_eq_const opcode LOAD_OP then
          decode_load is_rv64 n inst
        else if bv_eq_const opcode STORE_OP then
          decode_store is_rv64 n inst
        else if bv_eq_const opcode JALR_OP then
          decode_jalr n inst
        else if bv_eq_const opcode AMO_OP then
          decode_atype is_rv64 n inst
        else if bv_eq_const opcode SYSTEM_OP then
          decode_csrtype n inst
        else if bv_eq_const opcode MISC_MEM then
          decode_fence n inst
        (* F extension opcodes *)
        else if bv_eq_const opcode LOAD_FP then
          decode_fload n inst
        else if bv_eq_const opcode STORE_FP then
          decode_fstore n inst
        else if bv_eq_const opcode OP_FP then
          decode_op_fp n inst
        else if bv_eq_const opcode MADD then
          decode_ffma n inst opcode
        else if bv_eq_const opcode MSUB then
          decode_ffma n inst opcode
        else if bv_eq_const opcode NMADD then
          decode_ffma n inst opcode
        else if bv_eq_const opcode NMSUB then
          decode_ffma n inst opcode
        else
          (* Unsupported opcode *)
          None
      in
      Some (option_to_instr n result).

End Decoder.
