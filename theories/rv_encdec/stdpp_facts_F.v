(** * F Extension Encode/Decode Correctness Proofs

    This file contains encode/decode correctness lemmas for the
    RISC-V F extension (single-precision floating-point) instructions.
*)

Require Import RiscVITree.arch.RV32I.
Require Import RiscVITree.arch.RV64I.
Require Import RiscVITree.instruction.
Require Import RiscVITree.rv_encdec.decoder.
Require Import RiscVITree.rv_encdec.encoder.
Require Import RiscVITree.rv_encdec.facts.
Require Import RiscVITree.data.stdpp_impl.
Require Import RiscVITree.data.bitvector_tactics.
Require Import RiscVITree.extensions.F.base_insts.
Require Import RiscVITree.rv_encdec.opcodes.
Require Import RiscVITree.rv_encdec.stdpp_facts_common.
From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.NArith.
Require stdpp.bitvector.definitions.
From stdpp Require Import definitions.
Require Import stdpp.fin.

Local Open Scope Z_scope.
Local Open Scope nat_scope.

(** F Extension: Prove that decode is the left inverse of encode for FLOAD instructions (RV32) *)
Lemma decode_encode_fload_correct:
  forall imm (rs1 fd : RV32I_reg),
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV32.num_regs)%Z ->
    (Z.of_nat RISCV32.num_regs <= bv_modulus 5)%Z ->
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (FLOAD _ imm rs1 fd)) =
      Some (FLOAD _ imm rs1 fd).
Proof.
  intros.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_itype, option_to_instr, extract_opcode, extract_funct3,
    decode_fload, option_bind, extract_rs1, extract_rd, reconstruct_imm_i.
  simpl.
  simplify_bv_extract.
  rewrite !Z_to_bv_signed; simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 H)); simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fd H0)); simpl.
  rewrite Z_to_bv_bv_unsigned.
  rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 H)).
  rewrite (nat_to_fin_eq fd (reg_id_in_bounds fd H0)).
  reflexivity.
Qed.

(** F Extension: Prove that decode is the left inverse of encode for FLOAD instructions (RV64) *)
Lemma decode_encode_fload64_correct:
  forall imm (rs1 fd : RV64I_reg),
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV64.num_regs)%Z ->
    (Z.of_nat RISCV64.num_regs <= bv_modulus 5)%Z ->
    @decode_rv64I StdppBV (@encode_rv64I StdppBV (FLOAD _ imm rs1 fd)) =
      Some (FLOAD _ imm rs1 fd).
Proof.
  intros.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_itype, option_to_instr, extract_opcode, extract_funct3,
    decode_fload, option_bind, extract_rs1, extract_rd, reconstruct_imm_i.
  simpl.
  simplify_bv_extract.
  rewrite !Z_to_bv_signed; simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 H)); simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fd H0)); simpl.
  rewrite Z_to_bv_bv_unsigned.
  rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 H)).
  rewrite (nat_to_fin_eq fd (reg_id_in_bounds fd H0)).
  reflexivity.
Qed.

(** F Extension: Prove that decode is the left inverse of encode for FSTORE instructions (RV32) *)
Lemma decode_encode_fstore_correct:
  forall imm (rs1 fs2 : RV32I_reg),
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fs2 < Z.of_nat RISCV32.num_regs)%Z ->
    (Z.of_nat RISCV32.num_regs <= bv_modulus 5)%Z ->
    (bv_concat 12 (bv_extract 5 7 imm) (bv_extract 0 5 imm)) = imm ->
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (FSTORE _ imm rs1 fs2)) =
      Some (FSTORE _ imm rs1 fs2).
Proof.
  intros.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_stype, option_to_instr, extract_opcode, extract_funct3,
    decode_fstore, option_bind, extract_rs1, extract_rs2, reconstruct_imm_s.
  simpl.
  simplify_bv_extract.
  rewrite !Z_to_bv_signed; simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 H)); simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs2 H0)); simpl.
  rewrite Z_bv_roundtrip.
  rewrite H2.
  rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 H)).
  rewrite (nat_to_fin_eq fs2 (reg_id_in_bounds fs2 H0)).
  reflexivity.
Qed.

(** F Extension: Prove that decode is the left inverse of encode for FSTORE instructions (RV64) *)
Lemma decode_encode_fstore64_correct:
  forall imm (rs1 fs2 : RV64I_reg),
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fs2 < Z.of_nat RISCV64.num_regs)%Z ->
    (Z.of_nat RISCV64.num_regs <= bv_modulus 5)%Z ->
    (bv_concat 12 (bv_extract 5 7 imm) (bv_extract 0 5 imm)) = imm ->
    @decode_rv64I StdppBV (@encode_rv64I StdppBV (FSTORE _ imm rs1 fs2)) =
      Some (FSTORE _ imm rs1 fs2).
Proof.
  intros.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_stype, option_to_instr, extract_opcode, extract_funct3,
    decode_fstore, option_bind, extract_rs1, extract_rs2, reconstruct_imm_s.
  simpl.
  simplify_bv_extract.
  rewrite !Z_to_bv_signed; simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 H)); simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs2 H0)); simpl.
  rewrite Z_bv_roundtrip.
  rewrite H2.
  rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 H)).
  rewrite (nat_to_fin_eq fs2 (reg_id_in_bounds fs2 H0)).
  reflexivity.
Qed.

(** F Extension: Prove that decode is the left inverse of encode for FARITH instructions (RV32) *)
Lemma decode_encode_farith_correct:
  forall (fs1 fs2 fd : RV32I_reg) rm op,
    (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fs2 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV32.num_regs)%Z ->
    (Z.of_nat RISCV32.num_regs <= bv_modulus 5)%Z ->
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (FARITH _ fs1 fs2 fd rm op)) =
      Some (FARITH _ fs1 fs2 fd rm op).
Proof.
  intros.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_op_fp, option_bind, extract_rs1, extract_rs2, extract_rd, extract_rm.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs1 H)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fd H1)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs2 H0)); simpl;
    rewrite (nat_to_fin_eq fs1 (reg_id_in_bounds fs1 H));
    rewrite (nat_to_fin_eq fs2 (reg_id_in_bounds fs2 H0));
    rewrite (nat_to_fin_eq fd (reg_id_in_bounds fd H1));
    rewrite Z_bv_roundtrip;
    reflexivity.
Qed.

(** F Extension: Prove that decode is the left inverse of encode for FARITH instructions (RV64) *)
Lemma decode_encode_farith64_correct:
  forall (fs1 fs2 fd : RV64I_reg) rm op,
    (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fs2 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV64.num_regs)%Z ->
    (Z.of_nat RISCV64.num_regs <= bv_modulus 5)%Z ->
    @decode_rv64I StdppBV (@encode_rv64I StdppBV (FARITH _ fs1 fs2 fd rm op)) =
      Some (FARITH _ fs1 fs2 fd rm op).
Proof.
  intros.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_op_fp, option_bind, extract_rs1, extract_rs2, extract_rd, extract_rm.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs1 H)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fd H1)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs2 H0)); simpl;
    rewrite (nat_to_fin_eq fs1 (reg_id_in_bounds fs1 H));
    rewrite (nat_to_fin_eq fs2 (reg_id_in_bounds fs2 H0));
    rewrite (nat_to_fin_eq fd (reg_id_in_bounds fd H1));
    rewrite Z_bv_roundtrip;
    reflexivity.
Qed.

(** F Extension: Prove that decode is the left inverse of encode for FSQRT instructions (RV32) *)
Lemma decode_encode_fsqrt_correct:
  forall (fs1 fd : RV32I_reg) rm,
    (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV32.num_regs)%Z ->
    (Z.of_nat RISCV32.num_regs <= bv_modulus 5)%Z ->
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (FSQRT _ fs1 fd rm)) =
      Some (FSQRT _ fs1 fd rm).
Proof.
  intros.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_op_fp, option_bind, extract_rs1, extract_rs2, extract_rd, extract_rm.
  simpl.
  simplify_bv_extract.
  rewrite !Z_to_bv_signed; simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs1 H)); simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fd H0)); simpl.
  rewrite (nat_to_fin_eq fs1 (reg_id_in_bounds fs1 H)).
  rewrite (nat_to_fin_eq fd (reg_id_in_bounds fd H0)).
  rewrite Z_bv_roundtrip.
  reflexivity.
Qed.

(** F Extension: Prove that decode is the left inverse of encode for FSQRT instructions (RV64) *)
Lemma decode_encode_fsqrt64_correct:
  forall (fs1 fd : RV64I_reg) rm,
    (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV64.num_regs)%Z ->
    (Z.of_nat RISCV64.num_regs <= bv_modulus 5)%Z ->
    @decode_rv64I StdppBV (@encode_rv64I StdppBV (FSQRT _ fs1 fd rm)) =
      Some (FSQRT _ fs1 fd rm).
Proof.
  intros.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_op_fp, option_bind, extract_rs1, extract_rs2, extract_rd, extract_rm.
  simpl.
  simplify_bv_extract.
  rewrite !Z_to_bv_signed; simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs1 H)); simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fd H0)); simpl.
  rewrite (nat_to_fin_eq fs1 (reg_id_in_bounds fs1 H)).
  rewrite (nat_to_fin_eq fd (reg_id_in_bounds fd H0)).
  rewrite Z_bv_roundtrip.
  reflexivity.
Qed.

(** F Extension: Prove that decode is the left inverse of encode for FFMA instructions (RV32) *)
Lemma decode_encode_ffma_correct:
  forall (fs1 fs2 fs3 fd : RV32I_reg) rm op,
    (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fs2 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fs3 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV32.num_regs)%Z ->
    (Z.of_nat RISCV32.num_regs <= bv_modulus 5)%Z ->
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (FFMA _ fs1 fs2 fs3 fd rm op)) =
      Some (FFMA _ fs1 fs2 fs3 fd rm op).
Proof.
  intros.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_r4type, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_ffma, option_bind, extract_rs1, extract_rs2, extract_rs3, extract_rd,
    extract_rm, extract_fmt.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    simplify_bv_extract;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs1 H)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs2 H0)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs3 H1)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fd H2)); simpl;
    rewrite (nat_to_fin_eq fs1 (reg_id_in_bounds fs1 H));
    rewrite (nat_to_fin_eq fs2 (reg_id_in_bounds fs2 H0));
    rewrite (nat_to_fin_eq fs3 (reg_id_in_bounds fs3 H1));
    rewrite (nat_to_fin_eq fd (reg_id_in_bounds fd H2));
    rewrite Z_bv_roundtrip;
    reflexivity.
Qed.

(** F Extension: Prove that decode is the left inverse of encode for FFMA instructions (RV64) *)
Lemma decode_encode_ffma64_correct:
  forall (fs1 fs2 fs3 fd : RV64I_reg) rm op,
    (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fs2 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fs3 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV64.num_regs)%Z ->
    (Z.of_nat RISCV64.num_regs <= bv_modulus 5)%Z ->
    @decode_rv64I StdppBV (@encode_rv64I StdppBV (FFMA _ fs1 fs2 fs3 fd rm op)) =
      Some (FFMA _ fs1 fs2 fs3 fd rm op).
Proof.
  intros.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_r4type, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_ffma, option_bind, extract_rs1, extract_rs2, extract_rs3, extract_rd,
    extract_rm, extract_fmt.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    simplify_bv_extract;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs1 H)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs2 H0)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs3 H1)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fd H2)); simpl;
    rewrite (nat_to_fin_eq fs1 (reg_id_in_bounds fs1 H));
    rewrite (nat_to_fin_eq fs2 (reg_id_in_bounds fs2 H0));
    rewrite (nat_to_fin_eq fs3 (reg_id_in_bounds fs3 H1));
    rewrite (nat_to_fin_eq fd (reg_id_in_bounds fd H2));
    rewrite Z_bv_roundtrip;
    reflexivity.
Qed.

(** F Extension: Prove that decode is the left inverse of encode for FSGNJ instructions (RV32) *)
Lemma decode_encode_fsgnj_correct:
  forall (fs1 fs2 fd : RV32I_reg) op,
    (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fs2 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV32.num_regs)%Z ->
    (Z.of_nat RISCV32.num_regs <= bv_modulus 5)%Z ->
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (FSGNJ _ fs1 fs2 fd op)) =
      Some (FSGNJ _ fs1 fs2 fd op).
Proof.
  intros.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_op_fp, option_bind, extract_rs1, extract_rs2, extract_rd, extract_rm.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    simplify_bv_extract;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs1 H)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fd H1)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs2 H0)); simpl;
    rewrite (nat_to_fin_eq fs1 (reg_id_in_bounds fs1 H));
    rewrite (nat_to_fin_eq fs2 (reg_id_in_bounds fs2 H0));
    rewrite (nat_to_fin_eq fd (reg_id_in_bounds fd H1));
    reflexivity.
Qed.

(** F Extension: Prove that decode is the left inverse of encode for FSGNJ instructions (RV64) *)
Lemma decode_encode_fsgnj64_correct:
  forall (fs1 fs2 fd : RV64I_reg) op,
    (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fs2 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV64.num_regs)%Z ->
    (Z.of_nat RISCV64.num_regs <= bv_modulus 5)%Z ->
    @decode_rv64I StdppBV (@encode_rv64I StdppBV (FSGNJ _ fs1 fs2 fd op)) =
      Some (FSGNJ _ fs1 fs2 fd op).
Proof.
  intros.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_op_fp, option_bind, extract_rs1, extract_rs2, extract_rd, extract_rm.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    simplify_bv_extract;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs1 H)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fd H1)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs2 H0)); simpl;
    rewrite (nat_to_fin_eq fs1 (reg_id_in_bounds fs1 H));
    rewrite (nat_to_fin_eq fs2 (reg_id_in_bounds fs2 H0));
    rewrite (nat_to_fin_eq fd (reg_id_in_bounds fd H1));
    reflexivity.
Qed.

(** F Extension: Prove that decode is the left inverse of encode for FMINMAX instructions (RV32) *)
Lemma decode_encode_fminmax_correct:
  forall (fs1 fs2 fd : RV32I_reg) op,
    (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fs2 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV32.num_regs)%Z ->
    (Z.of_nat RISCV32.num_regs <= bv_modulus 5)%Z ->
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (FMINMAX _ fs1 fs2 fd op)) =
      Some (FMINMAX _ fs1 fs2 fd op).
Proof.
  intros.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_op_fp, option_bind, extract_rs1, extract_rs2, extract_rd, extract_rm.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    simplify_bv_extract;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs1 H)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fd H1)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs2 H0)); simpl;
    rewrite (nat_to_fin_eq fs1 (reg_id_in_bounds fs1 H));
    rewrite (nat_to_fin_eq fs2 (reg_id_in_bounds fs2 H0));
    rewrite (nat_to_fin_eq fd (reg_id_in_bounds fd H1));
    reflexivity.
Qed.

(** F Extension: Prove that decode is the left inverse of encode for FMINMAX instructions (RV64) *)
Lemma decode_encode_fminmax64_correct:
  forall (fs1 fs2 fd : RV64I_reg) op,
    (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fs2 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV64.num_regs)%Z ->
    (Z.of_nat RISCV64.num_regs <= bv_modulus 5)%Z ->
    @decode_rv64I StdppBV (@encode_rv64I StdppBV (FMINMAX _ fs1 fs2 fd op)) =
      Some (FMINMAX _ fs1 fs2 fd op).
Proof.
  intros.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_op_fp, option_bind, extract_rs1, extract_rs2, extract_rd, extract_rm.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    simplify_bv_extract;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs1 H)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fd H1)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs2 H0)); simpl;
    rewrite (nat_to_fin_eq fs1 (reg_id_in_bounds fs1 H));
    rewrite (nat_to_fin_eq fs2 (reg_id_in_bounds fs2 H0));
    rewrite (nat_to_fin_eq fd (reg_id_in_bounds fd H1));
    reflexivity.
Qed.

(** F Extension: Prove that decode is the left inverse of encode for FCMP instructions (RV32) *)
Lemma decode_encode_fcmp_correct:
  forall (fs1 fs2 : RV32I_reg) (rd : RV32I_reg) op,
    (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fs2 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z ->
    (Z.of_nat RISCV32.num_regs <= bv_modulus 5)%Z ->
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (FCMP _ fs1 fs2 rd op)) =
      Some (FCMP _ fs1 fs2 rd op).
Proof.
  intros.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_op_fp, option_bind, extract_rs1, extract_rs2, extract_rd, extract_rm.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    simplify_bv_extract;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs1 H)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd H1)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs2 H0)); simpl;
    rewrite (nat_to_fin_eq fs1 (reg_id_in_bounds fs1 H));
    rewrite (nat_to_fin_eq fs2 (reg_id_in_bounds fs2 H0));
    rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd H1));
    reflexivity.
Qed.

(** F Extension: Prove that decode is the left inverse of encode for FCMP instructions (RV64) *)
Lemma decode_encode_fcmp64_correct:
  forall (fs1 fs2 : RV64I_reg) (rd : RV64I_reg) op,
    (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fs2 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z ->
    (Z.of_nat RISCV64.num_regs <= bv_modulus 5)%Z ->
    @decode_rv64I StdppBV (@encode_rv64I StdppBV (FCMP _ fs1 fs2 rd op)) =
      Some (FCMP _ fs1 fs2 rd op).
Proof.
  intros.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_op_fp, option_bind, extract_rs1, extract_rs2, extract_rd, extract_rm.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    simplify_bv_extract;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs1 H)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd H1)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs2 H0)); simpl;
    rewrite (nat_to_fin_eq fs1 (reg_id_in_bounds fs1 H));
    rewrite (nat_to_fin_eq fs2 (reg_id_in_bounds fs2 H0));
    rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd H1));
    reflexivity.
Qed.

(** F Extension: Prove that decode is the left inverse of encode for FCVT_F2I instructions (RV32) *)
Lemma decode_encode_fcvt_f2i_correct:
  forall (fs1 : RV32I_reg) (rd : RV32I_reg) rm op,
    (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z ->
    (Z.of_nat RISCV32.num_regs <= bv_modulus 5)%Z ->
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (FCVT_F2I _ fs1 rd rm op)) =
      Some (FCVT_F2I _ fs1 rd rm op).
Proof.
  intros.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_op_fp, option_bind, extract_rs1, extract_rs2, extract_rd, extract_rm.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    simplify_bv_extract;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs1 H)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd H0)); simpl;
    rewrite (nat_to_fin_eq fs1 (reg_id_in_bounds fs1 H));
    rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd H0));
    rewrite Z_bv_roundtrip;
    reflexivity.
Qed.

(** F Extension: Prove that decode is the left inverse of encode for FCVT_F2I instructions (RV64) *)
Lemma decode_encode_fcvt_f2i64_correct:
  forall (fs1 : RV64I_reg) (rd : RV64I_reg) rm op,
    (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z ->
    (Z.of_nat RISCV64.num_regs <= bv_modulus 5)%Z ->
    @decode_rv64I StdppBV (@encode_rv64I StdppBV (FCVT_F2I _ fs1 rd rm op)) =
      Some (FCVT_F2I _ fs1 rd rm op).
Proof.
  intros.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_op_fp, option_bind, extract_rs1, extract_rs2, extract_rd, extract_rm.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    simplify_bv_extract;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs1 H)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd H0)); simpl;
    rewrite (nat_to_fin_eq fs1 (reg_id_in_bounds fs1 H));
    rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd H0));
    rewrite Z_bv_roundtrip;
    reflexivity.
Qed.

(** F Extension: Prove that decode is the left inverse of encode for FCVT_I2F instructions (RV32) *)
Lemma decode_encode_fcvt_i2f_correct:
  forall (rs1 : RV32I_reg) (fd : RV32I_reg) rm op,
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV32.num_regs)%Z ->
    (Z.of_nat RISCV32.num_regs <= bv_modulus 5)%Z ->
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (FCVT_I2F _ rs1 fd rm op)) =
      Some (FCVT_I2F _ rs1 fd rm op).
Proof.
  intros.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_op_fp, option_bind, extract_rs1, extract_rs2, extract_rd, extract_rm.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    unfold reg_id_to_Z;
    simplify_bv_extract;
    setoid_rewrite (bv5_to_reg_id_Some rs1 (reg_id_in_bounds rs1 H)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fd H0)); simpl;
    rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 H));
    rewrite (nat_to_fin_eq fd (reg_id_in_bounds fd H0));
    rewrite Z_bv_roundtrip;
    reflexivity.
Qed.

(** F Extension: Prove that decode is the left inverse of encode for FCVT_I2F instructions (RV64) *)
Lemma decode_encode_fcvt_i2f64_correct:
  forall (rs1 : RV64I_reg) (fd : RV64I_reg) rm op,
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV64.num_regs)%Z ->
    (Z.of_nat RISCV64.num_regs <= bv_modulus 5)%Z ->
    @decode_rv64I StdppBV (@encode_rv64I StdppBV (FCVT_I2F _ rs1 fd rm op)) =
      Some (FCVT_I2F _ rs1 fd rm op).
Proof.
  intros.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_op_fp, option_bind, extract_rs1, extract_rs2, extract_rd, extract_rm.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 H)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fd H0)); simpl;
    rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 H));
    rewrite (nat_to_fin_eq fd (reg_id_in_bounds fd H0));
    rewrite Z_bv_roundtrip;
    reflexivity.
Qed.

(** F Extension: Prove that decode is the left inverse of encode for FMV_X_W instructions (RV32) *)
Lemma decode_encode_fmv_x_w_correct:
  forall (fs1 : RV32I_reg) (rd : RV32I_reg),
    (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z ->
    (Z.of_nat RISCV32.num_regs <= bv_modulus 5)%Z ->
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (FMV_X_W _ fs1 rd)) =
      Some (FMV_X_W _ fs1 rd).
Proof.
  intros.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_op_fp, option_bind, extract_rs1, extract_rs2, extract_rd, extract_rm.
  simpl.
  simplify_bv_extract.
  rewrite !Z_to_bv_signed; simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs1 H)); simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd H0)); simpl.
  rewrite (nat_to_fin_eq fs1 (reg_id_in_bounds fs1 H)).
  rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd H0)).
  reflexivity.
Qed.

(** F Extension: Prove that decode is the left inverse of encode for FMV_X_W instructions (RV64) *)
Lemma decode_encode_fmv_x_w64_correct:
  forall (fs1 : RV64I_reg) (rd : RV64I_reg),
    (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z ->
    (Z.of_nat RISCV64.num_regs <= bv_modulus 5)%Z ->
    @decode_rv64I StdppBV (@encode_rv64I StdppBV (FMV_X_W _ fs1 rd)) =
      Some (FMV_X_W _ fs1 rd).
Proof.
  intros.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_op_fp, option_bind, extract_rs1, extract_rs2, extract_rd, extract_rm.
  simpl.
  simplify_bv_extract.
  rewrite !Z_to_bv_signed; simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs1 H)); simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd H0)); simpl.
  rewrite (nat_to_fin_eq fs1 (reg_id_in_bounds fs1 H)).
  rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd H0)).
  reflexivity.
Qed.

(** F Extension: Prove that decode is the left inverse of encode for FMV_W_X instructions (RV32) *)
Lemma decode_encode_fmv_w_x_correct:
  forall (rs1 : RV32I_reg) (fd : RV32I_reg),
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV32.num_regs)%Z ->
    (Z.of_nat RISCV32.num_regs <= bv_modulus 5)%Z ->
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (FMV_W_X _ rs1 fd)) =
      Some (FMV_W_X _ rs1 fd).
Proof.
  intros.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_op_fp, option_bind, extract_rs1, extract_rs2, extract_rd, extract_rm.
  simpl.
  simplify_bv_extract.
  rewrite !Z_to_bv_signed; simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 H)); simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fd H0)); simpl.
  rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 H)).
  rewrite (nat_to_fin_eq fd (reg_id_in_bounds fd H0)).
  reflexivity.
Qed.

(** F Extension: Prove that decode is the left inverse of encode for FMV_W_X instructions (RV64) *)
Lemma decode_encode_fmv_w_x64_correct:
  forall (rs1 : RV64I_reg) (fd : RV64I_reg),
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV64.num_regs)%Z ->
    (Z.of_nat RISCV64.num_regs <= bv_modulus 5)%Z ->
    @decode_rv64I StdppBV (@encode_rv64I StdppBV (FMV_W_X _ rs1 fd)) =
      Some (FMV_W_X _ rs1 fd).
Proof.
  intros.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_op_fp, option_bind, extract_rs1, extract_rs2, extract_rd, extract_rm.
  simpl.
  simplify_bv_extract.
  rewrite !Z_to_bv_signed; simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 H)); simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fd H0)); simpl.
  rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 H)).
  rewrite (nat_to_fin_eq fd (reg_id_in_bounds fd H0)).
  reflexivity.
Qed.

(** F Extension: Prove that decode is the left inverse of encode for FCLASS instructions (RV32) *)
Lemma decode_encode_fclass_correct:
  forall (fs1 : RV32I_reg) (rd : RV32I_reg),
    (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z ->
    (Z.of_nat RISCV32.num_regs <= bv_modulus 5)%Z ->
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (FCLASS _ fs1 rd)) =
      Some (FCLASS _ fs1 rd).
Proof.
  intros.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_op_fp, option_bind, extract_rs1, extract_rs2, extract_rd, extract_rm.
  simpl.
  simplify_bv_extract.
  rewrite !Z_to_bv_signed; simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs1 H)); simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd H0)); simpl.
  rewrite (nat_to_fin_eq fs1 (reg_id_in_bounds fs1 H)).
  rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd H0)).
  reflexivity.
Qed.

(** F Extension: Prove that decode is the left inverse of encode for FCLASS instructions (RV64) *)
Lemma decode_encode_fclass64_correct:
  forall (fs1 : RV64I_reg) (rd : RV64I_reg),
    (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z ->
    (Z.of_nat RISCV64.num_regs <= bv_modulus 5)%Z ->
    @decode_rv64I StdppBV (@encode_rv64I StdppBV (FCLASS _ fs1 rd)) =
      Some (FCLASS _ fs1 rd).
Proof.
  intros.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_op_fp, option_bind, extract_rs1, extract_rs2, extract_rd, extract_rm.
  simpl.
  simplify_bv_extract.
  rewrite !Z_to_bv_signed; simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs1 H)); simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd H0)); simpl.
  rewrite (nat_to_fin_eq fs1 (reg_id_in_bounds fs1 H)).
  rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd H0)).
  reflexivity.
Qed.

(** RV64F Extension: Prove that decode is the left inverse of encode for FCVT_F2I64 instructions (RV64 only) *)
Lemma decode_encode_fcvt_f2i64_instr_correct:
  forall (fs1 : RV64I_reg) (rd : RV64I_reg) rm op,
    (0 ≤ reg_id_to_Z fs1 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z ->
    (Z.of_nat RISCV64.num_regs <= bv_modulus 5)%Z ->
    @decode_rv64I StdppBV (@encode_rv64I StdppBV (FCVT_F2I64 _ fs1 rd rm op)) =
      Some (FCVT_F2I64 _ fs1 rd rm op).
Proof.
  intros.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_op_fp, option_bind, extract_rs1, extract_rs2, extract_rd, extract_rm.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    simplify_bv_extract;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fs1 H)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd H0)); simpl;
    rewrite (nat_to_fin_eq fs1 (reg_id_in_bounds fs1 H));
    rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd H0));
    rewrite Z_bv_roundtrip;
    reflexivity.
Qed.

(** RV64F Extension: Prove that decode is the left inverse of encode for FCVT_I642F instructions (RV64 only) *)
Lemma decode_encode_fcvt_i642f_correct:
  forall (rs1 : RV64I_reg) (fd : RV64I_reg) rm op,
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z fd < Z.of_nat RISCV64.num_regs)%Z ->
    (Z.of_nat RISCV64.num_regs <= bv_modulus 5)%Z ->
    @decode_rv64I StdppBV (@encode_rv64I StdppBV (FCVT_I642F _ rs1 fd rm op)) =
      Some (FCVT_I642F _ rs1 fd rm op).
Proof.
  intros.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_op_fp, option_bind, extract_rs1, extract_rs2, extract_rd, extract_rm.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 H)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds fd H0)); simpl;
    rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 H));
    rewrite (nat_to_fin_eq fd (reg_id_in_bounds fd H0));
    rewrite Z_bv_roundtrip;
    reflexivity.
Qed.
