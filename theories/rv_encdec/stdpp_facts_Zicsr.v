(** * Zicsr Extension Encode/Decode Correctness Proofs

    This file contains encode/decode correctness lemmas for the
    RISC-V Zicsr extension (control and status register) instructions.
*)

Require Import RiscVITree.arch.RV32I.
Require Import RiscVITree.arch.RV64I.
Require Import RiscVITree.instruction.
Require Import RiscVITree.rv_encdec.decoder.
Require Import RiscVITree.rv_encdec.encoder.
Require Import RiscVITree.rv_encdec.facts.
Require Import RiscVITree.data.stdpp_impl.
Require Import RiscVITree.data.bitvector_tactics.
Require Import RiscVITree.extensions.Zicsr.base_insts.
Require Import RiscVITree.rv_encdec.opcodes.
Require Import RiscVITree.rv_encdec.stdpp_facts_common.
From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.NArith.
Require stdpp.bitvector.definitions.
From stdpp Require Import definitions.
Require Import stdpp.fin.

Local Open Scope Z_scope.
Local Open Scope nat_scope.

(** Prove that decode is the left inverse of encode for CSRTYPE instructions (RV32) *)
Lemma decode_encode_csrtype_correct:
  forall csr (rs1 rd : RV32I_reg) op,
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z ->
    (Z.of_nat RISCV32.num_regs <= bv_modulus 5)%Z ->
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (CSRTYPE _ csr rs1 rd op)) =
      Some (CSRTYPE _ csr rs1 rd op).
Proof.
  intros.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_itype, option_to_instr, extract_opcode, extract_funct3,
    decode_csrtype, option_bind, extract_rs1, extract_rd, reconstruct_imm_i.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd H0)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 H)); simpl;
    rewrite Z_to_bv_bv_unsigned;
    rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 H));
    rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd H0));
    reflexivity.
Qed.

(** Prove that decode is the left inverse of encode for CSRITYPE instructions (RV32) *)
Lemma decode_encode_csritype_correct:
  forall csr uimm (rd : RV32I_reg) op,
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z ->
    (Z.of_nat RISCV32.num_regs <= bv_modulus 5)%Z ->
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (CSRITYPE _ csr uimm rd op)) =
      Some (CSRITYPE _ csr uimm rd op).
Proof.
  intros.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_itype, option_to_instr, extract_opcode, extract_funct3,
    decode_csrtype, option_bind, extract_rs1, extract_rd, reconstruct_imm_i.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd H)); simpl;
    rewrite Z_to_bv_bv_unsigned;
    rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd H));
    rewrite Z_bv_roundtrip;
    reflexivity.
Qed.

(** Prove that decode is the left inverse of encode for CSRTYPE instructions (RV64) *)
Lemma decode_encode_csrtype64_correct:
  forall csr (rs1 rd : RV64I_reg) op,
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z ->
    (Z.of_nat RISCV64.num_regs <= bv_modulus 5)%Z ->
    @decode_rv64I StdppBV (@encode_rv64I StdppBV (CSRTYPE _ csr rs1 rd op)) =
      Some (CSRTYPE _ csr rs1 rd op).
Proof.
  intros.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_itype, option_to_instr, extract_opcode, extract_funct3,
    decode_csrtype, option_bind, extract_rs1, extract_rd, reconstruct_imm_i.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd H0)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 H)); simpl;
    rewrite Z_to_bv_bv_unsigned;
    rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 H));
    rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd H0));
    reflexivity.
Qed.

(** Prove that decode is the left inverse of encode for CSRITYPE instructions (RV64) *)
Lemma decode_encode_csritype64_correct:
  forall csr uimm (rd : RV64I_reg) op,
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z ->
    (Z.of_nat RISCV64.num_regs <= bv_modulus 5)%Z ->
    @decode_rv64I StdppBV (@encode_rv64I StdppBV (CSRITYPE _ csr uimm rd op)) =
      Some (CSRITYPE _ csr uimm rd op).
Proof.
  intros.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_itype, option_to_instr, extract_opcode, extract_funct3,
    decode_csrtype, option_bind, extract_rs1, extract_rd, reconstruct_imm_i.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd H)); simpl;
    rewrite Z_to_bv_bv_unsigned;
    rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd H));
    rewrite Z_bv_roundtrip;
    reflexivity.
Qed.
