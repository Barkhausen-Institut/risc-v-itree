Require Import RiscVITree.arch.RV32I.
Require Import RiscVITree.arch.RV64I.
Require Import RiscVITree.instruction.
Require Import RiscVITree.data.
Require Import RiscVITree.rv_encdec.decoder.
Require Import RiscVITree.rv_encdec.encoder.
Require Import RiscVITree.extensions.Zicsr.base_insts.
From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.NArith.
From stdpp Require Import definitions.

(** * Encoder-Decoder Correctness

    This section proves that the encoder and decoder are inverses of each other.
    For any valid instruction x, decoding its encoding should yield the original instruction.
*)

Section ValidInstr.
  Context `{BitVec}.

  Local Open Scope Z_scope.
  Local Open Scope nat_scope.

  (** Valid instruction predicate.
      Based on the assumptions used in decode_encode lemmas in stdpp_facts.v:
      - Register IDs must be within bounds (0 ≤ reg_id_to_Z r < num_regs)
      - num_regs must fit in 5 bits (num_regs ≤ bv_modulus 5)
      - For BTYPE: immediate must have LSB = 0 (bit 0 cleared)
      - For SHIFTIOP: shift amount must have bit 5 = 0 (for RV32)
  *)
  Definition valid_instr (i : instr RV32I_reg) : Prop :=
    (Z.of_nat RISCV32.num_regs <= bv_modulus 5)%Z /\
    match i with
    | ITYPE _ imm rs1 rd op =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z
    | RTYPE _ rs1 rs2 rd op =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rs2 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z
    | BTYPE _ imm rs1 rs2 op =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rs2 < Z.of_nat RISCV32.num_regs)%Z /\
        (* Immediate must have LSB = 0 (branches are 2-byte aligned) *)
        (data.bv_concat 13 (data.bv_extract 1 12 imm) (data.Z_to_bv 1 0)) = imm
    | UTYPE _ imm rd op =>
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z
    | SHIFTIOP _ shamt rs1 rd op =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z /\
        (* For RV32, shift amount must have bit 5 = 0 *)
        shamt = data.bv_concat 6 (data.Z_to_bv 1 0) (data.Z_to_bv 5 (bv_to_Z shamt))
    | JALTYPE _ imm rd =>
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z /\
        (* Immediate must have LSB = 0 (jumps are 2-byte aligned) *)
        (data.bv_concat 21 (data.bv_extract 1 20 imm) (data.Z_to_bv 1 0)) = imm
    | JALRTYPE _ imm rs1 rd =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z
    | LOAD _ imm rs1 rd is_unsigned width =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z /\
        (* RV32 supports: LB, LH, LW, LBU, LHU (not LD, LWU) *)
        match width, is_unsigned with
        | arch.Byte, _ => True
        | arch.Half, _ => True
        | arch.Word, false => True  (* LW is valid *)
        | arch.Word, true => False  (* LWU is RV64-only *)
        | arch.Doubleword, _ => False  (* LD is RV64-only *)
        end
    | STORE _ imm rs1 rs2 width =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rs2 < Z.of_nat RISCV32.num_regs)%Z /\
        (data.bv_concat 12 (data.bv_extract 5 7 imm)
        (data.bv_extract 0 5 imm)) = imm /\
        (* RV32 supports: SB, SH, SW (not SD) *)
        match width with
        | arch.Byte => True
        | arch.Half => True
        | arch.Word => True
        | arch.Doubleword => False  (* SD is RV64-only *)
        end
    | MTYPE _ rs1 rs2 rd op =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rs2 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z
    | ATYPE _ rs1 rs2 rd width aq rl op =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rs2 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z /\
        (* RV32A only supports .W (Word) variants *)
        match width with
        | arch.Word => True
        | _ => False
        end
    | CSRTYPE _ csr rs1 rd op =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z
    | CSRITYPE _ csr uimm rd op =>
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z
    | MRET _ => True  (* MRET has no operands, always valid *)
    | FENCE _ pred succ => True  (* FENCE has no register operands, always valid *)
    (* F extension instructions - all use registers and optional rounding mode *)
    | FLOAD _ imm rs1 fd =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV32.num_regs)%Z
    | FSTORE _ imm rs1 fs2 =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fs2 < Z.of_nat RISCV32.num_regs)%Z /\
        (data.bv_concat 12 (data.bv_extract 5 7 imm)
        (data.bv_extract 0 5 imm)) = imm
    | FARITH _ fs1 fs2 fd rm op =>
        (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fs2 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV32.num_regs)%Z
    | FSQRT _ fs1 fd rm =>
        (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV32.num_regs)%Z
    | FFMA _ fs1 fs2 fs3 fd rm op =>
        (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fs2 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fs3 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV32.num_regs)%Z
    | FSGNJ _ fs1 fs2 fd op =>
        (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fs2 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV32.num_regs)%Z
    | FMINMAX _ fs1 fs2 fd op =>
        (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fs2 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV32.num_regs)%Z
    | FCMP _ fs1 fs2 rd op =>
        (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fs2 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z
    | FCVT_F2I _ fs1 rd rm op =>
        (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z
    | FCVT_I2F _ rs1 fd rm op =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV32.num_regs)%Z
    | FMV_X_W _ fs1 rd =>
        (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z
    | FMV_W_X _ rs1 fd =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV32.num_regs)%Z
    | FCLASS _ fs1 rd =>
        (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV32.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z
    | _ => False
    end.

  (** Valid instruction predicate for RV64I-specific instructions.
      ADDIWOP, RTYPEW, LOAD, and STORE are supported on 64-bit.
  *)
  Definition valid_instr64 (i : instr RV64I_reg) : Prop :=
    (Z.of_nat RISCV64.num_regs <= bv_modulus 5)%Z /\
    match i with
    | ADDIWOP _ imm rs1 rd =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z
    | RTYPEW _ rs1 rs2 rd op =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rs2 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z
    | JALRTYPE _ imm rs1 rd =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z
    | LOAD _ imm rs1 rd is_unsigned width =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z /\
        (* RV64 supports all widths: LB, LH, LW, LD, LBU, LHU, LWU *)
        match width, is_unsigned with
        | arch.Byte, _ => True
        | arch.Half, _ => True
        | arch.Word, _ => True
        | arch.Doubleword, false => True  (* LD is valid, no LDU *)
        | arch.Doubleword, true => False  (* No unsigned doubleword load *)
        end
    | STORE _ imm rs1 rs2 width =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rs2 < Z.of_nat RISCV64.num_regs)%Z /\
        (data.bv_concat 12 (data.bv_extract 5 7 imm)
        (data.bv_extract 0 5 imm)) = imm /\
        (* RV64 supports all widths: SB, SH, SW, SD *)
        match width with
        | arch.Byte => True
        | arch.Half => True
        | arch.Word => True
        | arch.Doubleword => True
        end
    | MTYPE _ rs1 rs2 rd op =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rs2 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z
    | MTYPEW _ rs1 rs2 rd op =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rs2 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z
    | ATYPE _ rs1 rs2 rd width aq rl op =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rs2 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z /\
        (* RV64A supports .W (Word) and .D (Doubleword) variants *)
        match width with
        | arch.Word => True
        | arch.Doubleword => True
        | _ => False
        end
    | CSRTYPE _ csr rs1 rd op =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z
    | CSRITYPE _ csr uimm rd op =>
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z
    (* F extension instructions - all use registers and optional rounding mode *)
    | FLOAD _ imm rs1 fd =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV64.num_regs)%Z
    | FSTORE _ imm rs1 fs2 =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fs2 < Z.of_nat RISCV64.num_regs)%Z /\
        (data.bv_concat 12 (data.bv_extract 5 7 imm)
        (data.bv_extract 0 5 imm)) = imm
    | FARITH _ fs1 fs2 fd rm op =>
        (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fs2 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV64.num_regs)%Z
    | FSQRT _ fs1 fd rm =>
        (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV64.num_regs)%Z
    | FFMA _ fs1 fs2 fs3 fd rm op =>
        (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fs2 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fs3 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV64.num_regs)%Z
    | FSGNJ _ fs1 fs2 fd op =>
        (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fs2 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV64.num_regs)%Z
    | FMINMAX _ fs1 fs2 fd op =>
        (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fs2 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV64.num_regs)%Z
    | FCMP _ fs1 fs2 rd op =>
        (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fs2 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z
    | FCVT_F2I _ fs1 rd rm op =>
        (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z
    | FCVT_I2F _ rs1 fd rm op =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV64.num_regs)%Z
    | FMV_X_W _ fs1 rd =>
        (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z
    | FMV_W_X _ rs1 fd =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV64.num_regs)%Z
    | FCLASS _ fs1 rd =>
        (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z
    (* RV64F: 64-bit integer conversions *)
    | FCVT_F2I64 _ fs1 rd rm op =>
        (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z
    | FCVT_I642F _ rs1 fd rm op =>
        (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z /\
        (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV64.num_regs)%Z
    | MRET _ => True  (* MRET has no operands, always valid *)
    | FENCE _ pred succ => True  (* FENCE has no register operands, always valid *)
    | _ => False
    end.

End ValidInstr.

Class rv_encdec_correct `(E: data.BitVec) := {
    correct32 : forall (i : instr RV32I_reg),
        @valid_instr E i ->
        @decode_rv32I E (@encode_rv32I E i) = Some i;
    correct64 : forall (i : instr RV64I_reg),
        @valid_instr64 E i ->
        @decode_rv64I E (@encode_rv64I E i) = Some i;
}.
