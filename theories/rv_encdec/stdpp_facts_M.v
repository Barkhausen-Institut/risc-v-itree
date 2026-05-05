(** * M Extension Encode/Decode Correctness Proofs

    This file contains encode/decode correctness lemmas for the
    RISC-V M extension (multiplication and division) instructions.
*)

Require Import RiscVITree.arch.RV32I.
Require Import RiscVITree.arch.RV64I.
Require Import RiscVITree.instruction.
Require Import RiscVITree.rv_encdec.decoder.
Require Import RiscVITree.rv_encdec.encoder.
Require Import RiscVITree.rv_encdec.facts.
Require Import RiscVITree.data.stdpp_impl.
Require Import RiscVITree.data.bitvector_tactics.
Require Import RiscVITree.extensions.M.base_insts.
Require Import RiscVITree.rv_encdec.opcodes.
Require Import RiscVITree.rv_encdec.stdpp_facts_common.
From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.NArith.
Require stdpp.bitvector.definitions.
From stdpp Require Import definitions.
Require Import stdpp.fin.

Local Open Scope Z_scope.
Local Open Scope nat_scope.

(** Prove that decode is the left inverse of encode for MTYPE instructions (RV32M) *)
Lemma decode_encode_mtype_correct:
  forall (rs1 rs2 rd : RV32I_reg) op,
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rs2 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z ->
    (Z.of_nat RISCV32.num_regs <= bv_modulus 5)%Z ->
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (MTYPE _ rs1 rs2 rd op)) =
      Some (MTYPE _ rs1 rs2 rd op).
Proof.
  intros.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_mtype, option_bind, extract_rs1, extract_rs2, extract_rd.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    destruct (Z.to_nat (reg_id_to_Z rs1) <? RISCV32.num_regs) eqn: Hnum;
    [| rewrite Nat.ltb_ge in Hnum ; lia ];
    unfold reg_id_to_Z, RV32I_reg, arch.reg_id;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 H)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs2 H0)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd H1)); simpl;
    rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 H));
    rewrite (nat_to_fin_eq rs2 (reg_id_in_bounds rs2 H0));
    rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd H1));
    reflexivity.
Qed.

(** Prove that decode is the left inverse of encode for MTYPE instructions (RV64M) *)
Lemma decode_encode_mtype64_correct:
  forall (rs1 rs2 rd : RV64I_reg) op,
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rs2 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z ->
    (Z.of_nat RISCV64.num_regs <= bv_modulus 5)%Z ->
    @decode_rv64I StdppBV (@encode_rv64I StdppBV (MTYPE _ rs1 rs2 rd op)) =
      Some (MTYPE _ rs1 rs2 rd op).
Proof.
  intros.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_mtype, option_bind, extract_rs1, extract_rs2, extract_rd.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    destruct (Z.to_nat (reg_id_to_Z rs1) <? RISCV64.num_regs) eqn: Hnum;
    [| rewrite Nat.ltb_ge in Hnum ; lia ];
    unfold reg_id_to_Z, RV64I_reg, arch.reg_id;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 H)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs2 H0)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd H1)); simpl;
    rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 H));
    rewrite (nat_to_fin_eq rs2 (reg_id_in_bounds rs2 H0));
    rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd H1));
    reflexivity.
Qed.

(** Prove that decode is the left inverse of encode for MTYPEW instructions (RV64M) *)
Lemma decode_encode_mtypew_correct:
  forall (rs1 rs2 rd : RV64I_reg) op,
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rs2 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z ->
    (Z.of_nat RISCV64.num_regs <= bv_modulus 5)%Z ->
    @decode_rv64I StdppBV (@encode_rv64I StdppBV (MTYPEW _ rs1 rs2 rd op)) =
      Some (MTYPEW _ rs1 rs2 rd op).
Proof.
  intros.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3, extract_funct7,
    decode_mtypew, option_bind, extract_rs1, extract_rs2, extract_rd.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    destruct (Z.to_nat (reg_id_to_Z rs1) <? RISCV64.num_regs) eqn: Hnum;
    [| rewrite Nat.ltb_ge in Hnum ; lia ];
    unfold reg_id_to_Z, RV64I_reg, arch.reg_id;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 H)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs2 H0)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd H1)); simpl;
    rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 H));
    rewrite (nat_to_fin_eq rs2 (reg_id_in_bounds rs2 H0));
    rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd H1));
    reflexivity.
Qed.
