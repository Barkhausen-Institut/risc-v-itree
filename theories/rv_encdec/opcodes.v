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
Definition LOAD_OP  : Z := 0x03.  (* I-type: LB, LH, LW, LBU, LHU (0b0000011) *)
Definition STORE_OP : Z := 0x23.  (* S-type: SB, SH, SW (0b0100011) *)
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

(** Load operations funct3
    Encoding: funct3 = bool_bit(is_unsigned) @ width_enc(width)
    where width_enc: BYTE->0b00, HALF->0b01, WORD->0b10, DOUBLE->0b11 *)
Definition F3_LB    : Z := 0.  (* Load byte signed (0b000) *)
Definition F3_LH    : Z := 1.  (* Load halfword signed (0b001) *)
Definition F3_LW    : Z := 2.  (* Load word signed (0b010) *)
Definition F3_LD    : Z := 3.  (* Load doubleword (RV64 only) (0b011) *)
Definition F3_LBU   : Z := 4.  (* Load byte unsigned (0b100) *)
Definition F3_LHU   : Z := 5.  (* Load halfword unsigned (0b101) *)
Definition F3_LWU   : Z := 6.  (* Load word unsigned (RV64 only) (0b110) *)

(** Store operations funct3
    Encoding: funct3 = 0b0 @ width_enc(width) *)
Definition F3_SB    : Z := 0.  (* Store byte (0b000) *)
Definition F3_SH    : Z := 1.  (* Store halfword (0b001) *)
Definition F3_SW    : Z := 2.  (* Store word (0b010) *)
Definition F3_SD    : Z := 3.  (* Store doubleword (RV64 only) (0b011) *)

(** * Funct7 Constants

    Function code field (bits 31:25) values used primarily in R-type instructions
    to distinguish between different variants of operations with the same funct3.
*)

Definition F7_NORM  : Z := 0.   (* Normal operation (e.g., ADD, SRL) *)
Definition F7_ALT   : Z := 32.  (* Alternate operation (e.g., SUB, SRA) *)

(* Upper 6 bits for shift immediate instructions *)
Definition F6_NORM  : Z := 0.   (* 0b000000 - Logical shift *)
Definition F6_ALT   : Z := 16.  (* 0b010000 - Arithmetic shift *)

(** * M Extension Constants
    Funct7 and funct3 values for multiplication and division instructions.
*)

Definition F7_MULDIV : Z := 1.  (* 0b0000001 - M extension marker *)

(** M-extension funct3 values *)
Definition F3_MUL    : Z := 0.  (* MUL/MULW *)
Definition F3_MULH   : Z := 1.  (* MULH *)
Definition F3_MULHSU : Z := 2.  (* MULHSU *)
Definition F3_MULHU  : Z := 3.  (* MULHU *)
Definition F3_DIV    : Z := 4.  (* DIV/DIVW *)
Definition F3_DIVU   : Z := 5.  (* DIVU/DIVUW *)
Definition F3_REM    : Z := 6.  (* REM/REMW *)
Definition F3_REMU   : Z := 7.  (* REMU/REMUW *)

(** * A Extension Constants
    Opcode, funct3, and funct5 values for atomic memory operations.
*)

(** A-extension opcode *)
Definition AMO_OP    : Z := 0x2F.  (* 0b0101111 - Atomic Memory Operation *)

(** A-extension funct3 values (width) *)
Definition F3_AMO_W  : Z := 2.  (* 0b010 - 32-bit atomic operation *)
Definition F3_AMO_D  : Z := 3.  (* 0b011 - 64-bit atomic operation (RV64 only) *)

(** A-extension funct5 values (operation type) *)
Definition F5_LR      : Z := 2.   (* 0b00010 - Load-Reserved *)
Definition F5_SC      : Z := 3.   (* 0b00011 - Store-Conditional *)
Definition F5_AMOSWAP : Z := 1.   (* 0b00001 - Atomic swap *)
Definition F5_AMOADD  : Z := 0.   (* 0b00000 - Atomic add *)
Definition F5_AMOXOR  : Z := 4.   (* 0b00100 - Atomic XOR *)
Definition F5_AMOAND  : Z := 12.  (* 0b01100 - Atomic AND *)
Definition F5_AMOOR   : Z := 8.   (* 0b01000 - Atomic OR *)
Definition F5_AMOMIN  : Z := 16.  (* 0b10000 - Atomic signed min *)
Definition F5_AMOMAX  : Z := 20.  (* 0b10100 - Atomic signed max *)
Definition F5_AMOMINU : Z := 24.  (* 0b11000 - Atomic unsigned min *)
Definition F5_AMOMAXU : Z := 28.  (* 0b11100 - Atomic unsigned max *)

(** * Zicsr Extension Constants
    Opcode and funct3 values for CSR instructions.
*)

(** Zicsr opcode - SYSTEM opcode shared with other system instructions *)
Definition SYSTEM_OP : Z := 0x73.  (* 0b1110011 *)

(** Zicsr funct3 values *)
Definition F3_CSRRW  : Z := 1.  (* 0b001 - Atomic Read/Write CSR *)
Definition F3_CSRRS  : Z := 2.  (* 0b010 - Atomic Read and Set Bits in CSR *)
Definition F3_CSRRC  : Z := 3.  (* 0b011 - Atomic Read and Clear Bits in CSR *)
Definition F3_CSRRWI : Z := 5.  (* 0b101 - Atomic Read/Write CSR Immediate *)
Definition F3_CSRRSI : Z := 6.  (* 0b110 - Atomic Read and Set Bits Immediate *)
Definition F3_CSRRCI : Z := 7.  (* 0b111 - Atomic Read and Clear Bits Immediate *)

(** SYSTEM instruction funct3=0 (PRIV) funct12 values *)
Definition F3_PRIV   : Z := 0.    (* 0b000 - Privileged instructions *)
Definition F12_MRET  : Z := 770.  (* 0x302 - Machine-mode return *)

(** * MISC-MEM Opcode (FENCE instructions)
    Memory ordering instructions from base I extension.
*)

Definition MISC_MEM  : Z := 0x0F. (* 0b0001111 - FENCE *)

(** FENCE funct3 value *)
Definition F3_FENCE  : Z := 0.    (* 0b000 - FENCE *)

(** * F Extension Constants
    Opcodes and funct values for single-precision floating-point instructions.
*)

(** F-extension opcodes *)
Definition LOAD_FP   : Z := 0x07.  (* 0b0000111 - FLW: Load floating-point word *)
Definition STORE_FP  : Z := 0x27.  (* 0b0100111 - FSW: Store floating-point word *)
Definition MADD      : Z := 0x43.  (* 0b1000011 - FMADD.S: Fused multiply-add *)
Definition MSUB      : Z := 0x47.  (* 0b1000111 - FMSUB.S: Fused multiply-subtract *)
Definition NMSUB     : Z := 0x4B.  (* 0b1001011 - FNMSUB.S: Negated fused multiply-subtract *)
Definition NMADD     : Z := 0x4F.  (* 0b1001111 - FNMADD.S: Negated fused multiply-add *)
Definition OP_FP     : Z := 0x53.  (* 0b1010011 - Floating-point compute operations *)

(** F-extension funct3 for load/store (width) - same as integer load/store *)
Definition F3_FLW    : Z := 2.  (* 0b010 - Word width for FLW *)
Definition F3_FSW    : Z := 2.  (* 0b010 - Word width for FSW *)

(** F-extension funct7 values for OP-FP *)
Definition F7_FADD_S     : Z := 0.    (* 0b0000000 - FADD.S *)
Definition F7_FSUB_S     : Z := 4.    (* 0b0000100 - FSUB.S *)
Definition F7_FMUL_S     : Z := 8.    (* 0b0001000 - FMUL.S *)
Definition F7_FDIV_S     : Z := 12.   (* 0b0001100 - FDIV.S *)
Definition F7_FSQRT_S    : Z := 44.   (* 0b0101100 - FSQRT.S (rs2=0) *)
Definition F7_FSGNJ_S    : Z := 16.   (* 0b0010000 - FSGNJ[N/X].S *)
Definition F7_FMINMAX_S  : Z := 20.   (* 0b0010100 - FMIN.S/FMAX.S *)
Definition F7_FCVT_W_S   : Z := 96.   (* 0b1100000 - FCVT.W[U].S *)
Definition F7_FMV_X_W    : Z := 112.  (* 0b1110000 - FMV.X.W/FCLASS.S *)
Definition F7_FCMP_S     : Z := 80.   (* 0b1010000 - FEQ.S/FLT.S/FLE.S *)
Definition F7_FCVT_S_W   : Z := 104.  (* 0b1101000 - FCVT.S.W[U] *)
Definition F7_FMV_W_X    : Z := 120.  (* 0b1111000 - FMV.W.X *)

(** F-extension funct3 for sign injection *)
Definition F3_FSGNJ_S  : Z := 0.  (* 0b000 - FSGNJ.S *)
Definition F3_FSGNJN_S : Z := 1.  (* 0b001 - FSGNJN.S *)
Definition F3_FSGNJX_S : Z := 2.  (* 0b010 - FSGNJX.S *)

(** F-extension funct3 for min/max *)
Definition F3_FMIN_S : Z := 0.  (* 0b000 - FMIN.S *)
Definition F3_FMAX_S : Z := 1.  (* 0b001 - FMAX.S *)

(** F-extension funct3 for comparison *)
Definition F3_FLE_S : Z := 0.  (* 0b000 - FLE.S *)
Definition F3_FLT_S : Z := 1.  (* 0b001 - FLT.S *)
Definition F3_FEQ_S : Z := 2.  (* 0b010 - FEQ.S *)

(** F-extension funct3 for FMV.X.W and FCLASS.S *)
Definition F3_FMV_X_W  : Z := 0.  (* 0b000 - FMV.X.W *)
Definition F3_FCLASS_S : Z := 1.  (* 0b001 - FCLASS.S *)

(** F-extension rs2 values for conversions *)
Definition RS2_FCVT_W  : Z := 0.  (* signed 32-bit int *)
Definition RS2_FCVT_WU : Z := 1.  (* unsigned 32-bit int *)
Definition RS2_FCVT_L  : Z := 2.  (* signed 64-bit int (RV64F only) *)
Definition RS2_FCVT_LU : Z := 3.  (* unsigned 64-bit int (RV64F only) *)

(** F-extension format field for R4-type (bits 26:25) *)
Definition FMT_S : Z := 0.  (* 0b00 - Single precision *)
