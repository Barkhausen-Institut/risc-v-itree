(** * A Extension Encode/Decode Correctness Proofs

    This file contains encode/decode correctness lemmas for the
    RISC-V A extension (atomic memory operations) instructions.
*)

Require Import RiscVITree.arch.RV32I.
Require Import RiscVITree.arch.RV64I.
Require Import RiscVITree.instruction.
Require Import RiscVITree.rv_encdec.decoder.
Require Import RiscVITree.rv_encdec.encoder.
Require Import RiscVITree.rv_encdec.facts.
Require Import RiscVITree.data.stdpp_impl.
Require Import RiscVITree.data.bitvector_tactics.
Require Import RiscVITree.extensions.A.base_insts.
Require Import RiscVITree.rv_encdec.opcodes.
Require Import RiscVITree.rv_encdec.stdpp_facts_common.
From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.NArith.
Require stdpp.bitvector.definitions.
From stdpp Require Import definitions.
Require Import stdpp.fin.

Local Open Scope Z_scope.
Local Open Scope nat_scope.

(** Prove that decode is the left inverse of encode for ATYPE instructions (RV32A) *)
Lemma decode_encode_atype_correct:
  forall (rs1 rs2 rd : RV32I_reg) (width : arch.WIDTH) (aq rl : bool) op,
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rs2 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z ->
    (Z.of_nat RISCV32.num_regs <= bv_modulus 5)%Z ->
    (* RV32A only supports Word width *)
    width = arch.Word ->
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (ATYPE _ rs1 rs2 rd width aq rl op)) =
      Some (ATYPE _ rs1 rs2 rd width aq rl op).
Proof.
  intros.
  subst width.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_atype, option_to_instr, extract_opcode, extract_funct3,
    extract_funct5, extract_aq, extract_rl, decode_atype, option_bind,
    extract_rs1, extract_rs2, extract_rd.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    destruct (Z.to_nat (reg_id_to_Z rs1) <? RISCV32.num_regs) eqn: Hnum;
    [| rewrite Nat.ltb_ge in Hnum ; lia ];
    unfold reg_id_to_Z, RV32I_reg, arch.reg_id;
    simplify_bv_extract;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 H)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs2 H0)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd H1)); simpl;
    rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 H));
    rewrite (nat_to_fin_eq rs2 (reg_id_in_bounds rs2 H0));
    rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd H1));
    destruct aq, rl; reflexivity.
Qed.

(** Prove that decode is the left inverse of encode for ATYPE instructions (RV64A) *)
Lemma decode_encode_atype64_correct:
  forall (rs1 rs2 rd : RV64I_reg) (width : arch.WIDTH) (aq rl : bool) op,
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rs2 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z ->
    (Z.of_nat RISCV64.num_regs <= bv_modulus 5)%Z ->
    (* RV64A supports Word and Doubleword widths *)
    match width with
    | arch.Word => True
    | arch.Doubleword => True
    | _ => False
    end ->
    @decode_rv64I StdppBV (@encode_rv64I StdppBV (ATYPE _ rs1 rs2 rd width aq rl op)) =
      Some (ATYPE _ rs1 rs2 rd width aq rl op).
Proof.
  intros rs1 rs2 rd width aq rl op Hrs1 Hrs2 Hrd Hmod Hwidth.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_atype, option_to_instr, extract_opcode, extract_funct3,
    extract_funct5, extract_aq, extract_rl, decode_atype, option_bind,
    extract_rs1, extract_rs2, extract_rd.
  simpl.
  destruct width; try done.
  (* Word case *)
  - destruct op.
    all: simplify_bv_extract;
      rewrite !Z_to_bv_signed; simpl;
      destruct (Z.to_nat (reg_id_to_Z rs1) <? RISCV64.num_regs) eqn: Hnum;
      [| rewrite Nat.ltb_ge in Hnum ; lia ];
      unfold reg_id_to_Z, RV64I_reg, arch.reg_id;
      simplify_bv_extract;
      setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 Hrs1)); simpl;
      setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs2 Hrs2)); simpl;
      setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd Hrd)); simpl;
      rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 Hrs1));
      rewrite (nat_to_fin_eq rs2 (reg_id_in_bounds rs2 Hrs2));
      rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd Hrd));
      destruct aq, rl; reflexivity.
  (* Doubleword case *)
  - destruct op.
    all: simplify_bv_extract;
      rewrite !Z_to_bv_signed; simpl;
      destruct (Z.to_nat (reg_id_to_Z rs1) <? RISCV64.num_regs) eqn: Hnum;
      [| rewrite Nat.ltb_ge in Hnum ; lia ];
      unfold reg_id_to_Z, RV64I_reg, arch.reg_id;
      simplify_bv_extract;
      setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 Hrs1)); simpl;
      setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs2 Hrs2)); simpl;
      setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd Hrd)); simpl;
      rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 Hrs1));
      rewrite (nat_to_fin_eq rs2 (reg_id_in_bounds rs2 Hrs2));
      rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd Hrd));
      destruct aq, rl; reflexivity.
Qed.
