(** RISC-V Instruction Encoding Constants

    This file contains shared constants used for encoding and decoding
    RISC-V instructions, including opcodes, funct3, and funct7 values.

    These constants are defined at the top level so they can be used
    by both the decoder and encoder modules without requiring module
    instantiation.
*)

From Stdlib Require Import ZArith.

Local Open Scope Z_scope.

(** * Opcode Constants

    Primary opcode field (bits 6:0) values for RISC-V base instruction formats.
*)

Definition OP       : Z := 0x33.  (* R-type: ADD, SUB, AND, OR, etc. (0b0110011) *)
Definition OP_IMM   : Z := 0x13.  (* I-type: ADDI, SLTI, ANDI, etc. (0b0010011) *)
Definition LOAD     : Z := 0x03.  (* I-type: LB, LH, LW, LBU, LHU (0b0000011) *)
Definition STORE    : Z := 0x23.  (* S-type: SB, SH, SW (0b0100011) *)
Definition BRANCH   : Z := 0x63.  (* B-type: BEQ, BNE, BLT, etc. (0b1100011) *)
Definition LUI_OP   : Z := 0x37.  (* U-type: LUI (0b0110111) *)
Definition AUIPC_OP : Z := 0x17.  (* U-type: AUIPC (0b0010111) *)
Definition JAL_OP   : Z := 0x6F.  (* J-type: JAL (0b1101111) *)
Definition JALR_OP  : Z := 0x67.  (* I-type: JALR (0b1100111) *)

(** RV64I-specific opcodes *)
Definition OP_32    : Z := 0x3B.  (* R-type 32-bit: ADDW, SUBW, SLLW, etc. (0b0111011) *)
Definition OP_IMM_32 : Z := 0x1B.  (* I-type 32-bit: ADDIW, SLLIW, etc. (0b0011011) *)

(** * Funct3 Constants

    Function code field (bits 14:12) values that further specify operations
    within an opcode category.
*)

(** ALU and immediate operations *)
Definition F3_ADD   : Z := 0.  (* ADD/ADDI (0b000) *)
Definition F3_SLT   : Z := 2.  (* SLT/SLTI (0b010) *)
Definition F3_SLTU  : Z := 3.  (* SLTU/SLTIU (0b011) *)
Definition F3_AND   : Z := 7.  (* AND/ANDI (0b111) *)
Definition F3_OR    : Z := 6.  (* OR/ORI (0b110) *)
Definition F3_XOR   : Z := 4.  (* XOR/XORI (0b100) *)
Definition F3_SLL   : Z := 1.  (* SLL/SLLI (0b001) *)
Definition F3_SR    : Z := 5.  (* SRL/SRA/SRLI/SRAI (0b101) *)

(** Branch operations *)
Definition F3_BEQ   : Z := 0.  (* Branch if equal (0b000) *)
Definition F3_BNE   : Z := 1.  (* Branch if not equal (0b001) *)
Definition F3_BLT   : Z := 4.  (* Branch if less than (signed) (0b100) *)
Definition F3_BGE   : Z := 5.  (* Branch if greater or equal (signed) (0b101) *)
Definition F3_BLTU  : Z := 6.  (* Branch if less than (unsigned) (0b110) *)
Definition F3_BGEU  : Z := 7.  (* Branch if greater or equal (unsigned) (0b111) *)

(** * Funct7 Constants

    Function code field (bits 31:25) values used primarily in R-type instructions
    to distinguish between different variants of operations with the same funct3.
*)

Definition F7_NORM  : Z := 0.   (* Normal operation (e.g., ADD, SRL) *)
Definition F7_ALT   : Z := 32.  (* Alternate operation (e.g., SUB, SRA) *)

(* Upper 6 bits for shift immediate instructions *)
Definition F6_NORM  : Z := 0.   (* 0b000000 - Logical shift *)
Definition F6_ALT   : Z := 16.  (* 0b010000 - Arithmetic shift *)
