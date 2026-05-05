(** * I Extension Encode/Decode Correctness Proofs

    This file contains encode/decode correctness lemmas for the base
    RISC-V I extension instructions.
*)

Require Import RiscVITree.arch.RV32I.
Require Import RiscVITree.arch.RV64I.
Require Import RiscVITree.instruction.
Require Import RiscVITree.rv_encdec.decoder.
Require Import RiscVITree.rv_encdec.encoder.
Require Import RiscVITree.rv_encdec.facts.
Require Import RiscVITree.data.stdpp_impl.
Require Import RiscVITree.data.bitvector_tactics.
Require Import RiscVITree.extensions.I.base_insts.
Require Import RiscVITree.rv_encdec.opcodes.
Require Import RiscVITree.rv_encdec.stdpp_facts_common.
From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.NArith.
Require stdpp.bitvector.definitions.
From stdpp Require Import definitions.
Require Import stdpp.fin.

Local Open Scope Z_scope.
Local Open Scope nat_scope.

Lemma decode_encode_itype_correct:
  forall imm (rs1 rd : RV32I_reg) op,
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z ->
    (Z.of_nat RISCV32.num_regs <= definitions.bv_modulus 5)%Z ->
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (ITYPE _ imm rs1 rd op)) =
      Some (ITYPE _ imm rs1 rd op).
Proof.
  intros.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_itype, option_to_instr, extract_opcode, extract_funct3,
    decode_itype, option_bind, extract_rs1, extract_rd.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    destruct (Z.to_nat (reg_id_to_Z rs1) <? RISCV32.num_regs) eqn: Hnum;
    [| rewrite Nat.ltb_ge in Hnum ; lia ];
    unfold reg_id_to_Z, RV32I_reg, arch.reg_id;
    setoid_rewrite(bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 H)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd H0)); simpl;
    rewrite Z_to_bv_bv_unsigned;
    rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 H));
    rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd H0));
    reflexivity.
Qed.

Lemma decode_encode_load_correct:
  forall imm (rs1 rd : RV32I_reg) (width : arch.WIDTH) (is_unsigned : bool),
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z ->
    (Z.of_nat RISCV32.num_regs <= definitions.bv_modulus 5)%Z ->
    match width, is_unsigned with
    | arch.Byte, _ => True
    | arch.Half, _ => True
    | arch.Word, false => True
    | arch.Word, true => False
    | arch.Doubleword, _ => False
    end ->
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (LOAD _ imm rs1 rd is_unsigned width)) =
      Some (LOAD _ imm rs1 rd is_unsigned width).
Proof.
  intros imm rs1 rd width is_unsigned Hrs1 Hrd Hmod Hwidth.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_itype, option_to_instr, extract_opcode, extract_funct3,
    decode_load, option_bind, extract_rs1, extract_rd.
  simpl.
  destruct width, is_unsigned; try done.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    destruct (Z.to_nat (reg_id_to_Z rs1) <? RISCV32.num_regs) eqn: Hnum;
    [| rewrite Nat.ltb_ge in Hnum ; lia ];
    unfold reg_id_to_Z, RV32I_reg, arch.reg_id;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 Hrs1)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd Hrd)); simpl;
    rewrite Z_to_bv_bv_unsigned;
    rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 Hrs1));
    rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd Hrd));
    reflexivity.
Qed.

Lemma decode_encode_store_correct:
  forall imm (rs1 rs2 : RV32I_reg) (width : arch.WIDTH),
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rs2 < Z.of_nat RISCV32.num_regs)%Z ->
    (Z.of_nat RISCV32.num_regs <= definitions.bv_modulus 5)%Z ->
    (bv_concat 12 (bv_extract 5 7 imm) (bv_extract 0 5 imm)) = imm ->
    match width with
    | arch.Byte => True
    | arch.Half => True
    | arch.Word => True
    | arch.Doubleword => False
    end ->
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (STORE _ imm rs1 rs2 width)) =
      Some (STORE _ imm rs1 rs2 width).
Proof.
  intros imm rs1 rs2 width Hrs1 Hrs2 Hmod Himm Hwidth.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_stype, option_to_instr, extract_opcode, extract_funct3,
    decode_store, option_bind, extract_rs1, extract_rs2, reconstruct_imm_s.
  simpl.
  destruct width; try done.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    destruct (Z.to_nat (reg_id_to_Z rs1) <? RISCV32.num_regs) eqn: Hnum;
    [| rewrite Nat.ltb_ge in Hnum ; lia ];
    unfold reg_id_to_Z, RV32I_reg, arch.reg_id;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 Hrs1)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs2 Hrs2)); simpl;
    rewrite Z_bv_roundtrip;
    rewrite Himm;
    rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 Hrs1));
    rewrite (nat_to_fin_eq rs2 (reg_id_in_bounds rs2 Hrs2));
    reflexivity.
Qed.

Lemma decode_encode_rtype_correct:
  forall (rs1 rs2 rd : RV32I_reg) op,
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rs2 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z ->
    (Z.of_nat RISCV32.num_regs <= bv_modulus 5)%Z ->
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (RTYPE _ rs1 rs2 rd op)) =
      Some (RTYPE _ rs1 rs2 rd op).
Proof.
  intros.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3,
    decode_rtype, option_bind, extract_rs1, extract_rs2, extract_rd.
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

Lemma decode_encode_btype_correct:
  forall imm (rs1 rs2 : RV32I_reg) op,
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rs2 < Z.of_nat RISCV32.num_regs)%Z ->
    (Z.of_nat RISCV32.num_regs <= bv_modulus 5)%Z ->
    (bv_concat 13 (bv_extract 1 12 imm) (Z_to_bv 1 0)) = imm ->
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (BTYPE _ imm rs1 rs2 op)) =
      Some (BTYPE _ imm rs1 rs2 op).
Proof.
  intros.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_btype, option_to_instr, extract_opcode, extract_funct3,
    decode_btype, option_bind, extract_rs1, extract_rs2.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    simplify_bv_extract;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 H)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs2 H0)); simpl;
    unfold extract_funct3, reconstruct_imm_b;
    simplify_bv_extract;
    unfold bv_to_imm_Z;
    rewrite Z_bv_roundtrip;
    rewrite bv_concat_extract; [simpl | lia..];
    rewrite bv_concat_extract; [simpl | lia..];
    rewrite bv_concat_extract; [simpl | lia..];
    rewrite H2;
    rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 H));
    rewrite (nat_to_fin_eq rs2 (reg_id_in_bounds rs2 H0));
    done.
Qed.

Lemma decode_encode_utype_correct:
  forall imm (rd : RV32I_reg) op,
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z ->
    (Z.of_nat RISCV32.num_regs <= bv_modulus 5)%Z ->
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (UTYPE _ imm rd op)) =
      Some (UTYPE _ imm rd op).
Proof.
  intros.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_utype, option_to_instr, extract_opcode,
    decode_utype, option_bind, extract_rd, reconstruct_imm_u.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd H)); simpl;
    rewrite Z_bv_roundtrip;
    rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd H));
    done.
Qed.

Lemma decode_encode_shiftiop_correct:
  forall shamt (rs1 rd : RV32I_reg) op,
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z ->
    (Z.of_nat RISCV32.num_regs <= bv_modulus 5)%Z ->
    shamt = bv_concat 6 (Z_to_bv 1 0) (Z_to_bv 5 (data.bv_to_Z shamt))->
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (SHIFTIOP _ shamt rs1 rd op)) =
      Some (SHIFTIOP _ shamt rs1 rd op).
Proof.
  intros.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_shiftiop, option_to_instr, extract_opcode, extract_funct3,
    decode_shiftiop, option_bind, extract_rs1, extract_rd, extract_funct7.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    destruct (Z.to_nat (reg_id_to_Z rs1) <? RISCV32.num_regs) eqn: Hnum;
    [| rewrite Nat.ltb_ge in Hnum ; lia ];
    simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 H)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd H0)); simpl;
    simplify_bv_extract;
    rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 H));
    rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd H0));
    simpl in H2;
    rewrite <- H2;
    reflexivity.
Qed.

Lemma decode_encode_jtype_correct:
  forall imm (rd : RV32I_reg),
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z ->
    (Z.of_nat RISCV32.num_regs <= bv_modulus 5)%Z ->
    (bv_concat 21 (bv_extract 1 20 imm) (Z_to_bv 1 0)) = imm ->
    @decode_rv32I StdppBV (@encode_rv32I StdppBV(JALTYPE _ imm rd)) =
      Some (JALTYPE _ imm rd).
Proof.
  intros.
  unfold encode_rv32I, decode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_jtype, option_to_instr, extract_opcode,
    decode_jtype, option_bind, extract_rd, reconstruct_imm_j.
  simpl.
  simplify_bv_extract.
  rewrite !Z_to_bv_signed; simpl.
  simplify_bv_extract.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd H)).
  unfold bv_to_imm_Z, RV32I_reg.
  rewrite Z_bv_roundtrip;
    rewrite bv_concat_extract; [| lia..];
    rewrite bv_concat_extract; [| lia..];
    rewrite bv_concat_extract; [| lia..].
  rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd H)).
  simpl.
  rewrite H1.
  done.
Qed.

Lemma decode_encode_jalr_correct:
  forall imm (rs1 rd : RV32I_reg),
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV32.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV32.num_regs)%Z ->
    (Z.of_nat RISCV32.num_regs <= bv_modulus 5)%Z ->
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (JALRTYPE _ imm rs1 rd)) =
      Some (JALRTYPE _ imm rs1 rd).
Proof.
  intros.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_itype, option_to_instr, extract_opcode, extract_funct3,
    decode_jalr, option_bind, extract_rs1, extract_rd, reconstruct_imm_i.
  simpl.
  simplify_bv_extract.
  rewrite !Z_to_bv_signed; simpl.
  simplify_bv_extract.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 H)); simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd H0)); simpl.
  rewrite Z_to_bv_bv_unsigned.
  rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 H)).
  rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd H0)).
  reflexivity.
Qed.

Lemma decode_encode_jalr64_correct:
  forall imm (rs1 rd : RV64I_reg),
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z ->
    (Z.of_nat RISCV64.num_regs <= bv_modulus 5)%Z ->
    @decode_rv64I StdppBV (@encode_rv64I StdppBV (JALRTYPE _ imm rs1 rd)) =
      Some (JALRTYPE _ imm rs1 rd).
Proof.
  intros.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_itype, option_to_instr, extract_opcode, extract_funct3,
    decode_jalr, option_bind, extract_rs1, extract_rd, reconstruct_imm_i.
  simpl.
  simplify_bv_extract.
  rewrite !Z_to_bv_signed; simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 H)); simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd H0)); simpl.
  rewrite Z_to_bv_bv_unsigned.
  rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 H)).
  rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd H0)).
  reflexivity.
Qed.

Lemma decode_encode_addiwop_correct:
  forall imm (rs1 rd : RV64I_reg),
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z ->
    (Z.of_nat RISCV64.num_regs <= bv_modulus 5)%Z ->
    @decode_rv64I StdppBV (@encode_rv64I StdppBV (ADDIWOP _ imm rs1 rd)) =
      Some (ADDIWOP _ imm rs1 rd).
Proof.
  intros.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_itype, option_to_instr, extract_opcode, extract_funct3,
    decode_addiwop, option_bind, extract_rs1, extract_rd, reconstruct_imm_i.
  simpl.
  simplify_bv_extract.
  rewrite !Z_to_bv_signed; simpl.
  unfold reg_id_to_Z.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 H)); simpl.
  setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd H0)); simpl.
  rewrite Z_bv_roundtrip.
  rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 H)).
  rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd H0)).
  unfold RV64I_reg.
  done.
Qed.

Lemma decode_encode_rtypew_correct:
  forall (rs1 rs2 rd : RV64I_reg) op,
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rs2 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z ->
    (Z.of_nat RISCV64.num_regs <= bv_modulus 5)%Z ->
    @decode_rv64I StdppBV (@encode_rv64I StdppBV(RTYPEW _ rs1 rs2 rd op)) =
      Some (RTYPEW _ rs1 rs2 rd op).
Proof.
  intros.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_rtype, option_to_instr, extract_opcode, extract_funct3,
    decode_rtypew, option_bind, extract_rs1, extract_rs2, extract_rd.
  simpl.
  destruct op.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    destruct (Z.to_nat (reg_id_to_Z rs1) <? RISCV64.num_regs) eqn: Hnum;
    [| rewrite Nat.ltb_ge in Hnum ; lia ];
    unfold reg_id_to_Z;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 H)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs2 H0)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd H1)); simpl;
    unfold RV64I_reg;
    rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 H));
    rewrite (nat_to_fin_eq rs2 (reg_id_in_bounds rs2 H0));
    rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd H1));
    done.
Qed.

Lemma decode_encode_load64_correct:
  forall imm (rs1 rd : RV64I_reg) (width : arch.WIDTH) (is_unsigned : bool),
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rd < Z.of_nat RISCV64.num_regs)%Z ->
    (Z.of_nat RISCV64.num_regs <= definitions.bv_modulus 5)%Z ->
    match width, is_unsigned with
    | arch.Byte, _ => True
    | arch.Half, _ => True
    | arch.Word, _ => True
    | arch.Doubleword, false => True
    | arch.Doubleword, true => False
    end ->
    @decode_rv64I StdppBV (@encode_rv64I StdppBV (LOAD _ imm rs1 rd is_unsigned width)) =
      Some (LOAD _ imm rs1 rd is_unsigned width).
Proof.
  intros imm rs1 rd width is_unsigned Hrs1 Hrd Hmod Hwidth.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_itype, option_to_instr, extract_opcode, extract_funct3,
    decode_load, option_bind, extract_rs1, extract_rd.
  simpl.
  destruct width, is_unsigned; try done.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    destruct (Z.to_nat (reg_id_to_Z rs1) <? RISCV64.num_regs) eqn: Hnum;
    [| rewrite Nat.ltb_ge in Hnum ; lia ];
    unfold reg_id_to_Z, RV64I_reg, arch.reg_id;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 Hrs1)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rd Hrd)); simpl;
    rewrite Z_to_bv_bv_unsigned;
    rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 Hrs1));
    rewrite (nat_to_fin_eq rd (reg_id_in_bounds rd Hrd));
    reflexivity.
Qed.

Lemma decode_encode_store64_correct:
  forall imm (rs1 rs2 : RV64I_reg) (width : arch.WIDTH),
    (0 ≤ reg_id_to_Z rs1 < Z.of_nat RISCV64.num_regs)%Z ->
    (0 ≤ reg_id_to_Z rs2 < Z.of_nat RISCV64.num_regs)%Z ->
    (Z.of_nat RISCV64.num_regs <= definitions.bv_modulus 5)%Z ->
    (bv_concat 12 (bv_extract 5 7 imm) (bv_extract 0 5 imm)) = imm ->
    match width with
    | arch.Byte => True
    | arch.Half => True
    | arch.Word => True
    | arch.Doubleword => True
    end ->
    @decode_rv64I StdppBV (@encode_rv64I StdppBV (STORE _ imm rs1 rs2 width)) =
      Some (STORE _ imm rs1 rs2 width).
Proof.
  intros imm rs1 rs2 width Hrs1 Hrs2 Hmod Himm Hwidth.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_stype, option_to_instr, extract_opcode, extract_funct3,
    decode_store, option_bind, extract_rs1, extract_rs2, reconstruct_imm_s.
  simpl.
  destruct width.
  all: simplify_bv_extract;
    rewrite !Z_to_bv_signed; simpl;
    destruct (Z.to_nat (reg_id_to_Z rs1) <? RISCV64.num_regs) eqn: Hnum;
    [| rewrite Nat.ltb_ge in Hnum ; lia ];
    unfold reg_id_to_Z, RV64I_reg, arch.reg_id;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs1 Hrs1)); simpl;
    setoid_rewrite (bv5_to_reg_id_Some _ (reg_id_in_bounds rs2 Hrs2)); simpl;
    rewrite Z_bv_roundtrip;
    rewrite Himm;
    rewrite (nat_to_fin_eq rs1 (reg_id_in_bounds rs1 Hrs1));
    rewrite (nat_to_fin_eq rs2 (reg_id_in_bounds rs2 Hrs2));
    reflexivity.
Qed.

(** Prove that decode is the left inverse of encode for MRET instruction (RV32) *)
Lemma decode_encode_mret_correct:
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (MRET _)) = Some (MRET _).
Proof.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_itype, option_to_instr, extract_opcode, extract_funct3,
    decode_csrtype, decode_priv, option_bind, extract_rs1, extract_rd, reconstruct_imm_i.
  simpl.
  simplify_bv_extract.
  reflexivity.
Qed.

(** Prove that decode is the left inverse of encode for MRET instruction (RV64) *)
Lemma decode_encode_mret64_correct:
    @decode_rv64I StdppBV (@encode_rv64I StdppBV (MRET _)) = Some (MRET _).
Proof.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_itype, option_to_instr, extract_opcode, extract_funct3,
    decode_csrtype, decode_priv, option_bind, extract_rs1, extract_rd, reconstruct_imm_i.
  simpl.
  simplify_bv_extract.
  reflexivity.
Qed.

(** Helper lemma: extracting high 4 bits from shift+add pattern for FENCE encoding *)
Lemma extract_high_4_from_shift_add (pred succ : definitions.bv 4) :
  definitions.bv_extract 4 4 (definitions.Z_to_bv 12
    (Z.shiftl (bv_unsigned pred) 4 + bv_unsigned succ)) = pred.
Proof.
  apply bv_eq.
  rewrite bv_extract_unsigned.
  rewrite Z_to_bv_unsigned.
  (* Get bounds: bv_unsigned pred, succ are in [0, 16) *)
  pose proof (bv_unsigned_in_range 4 pred) as Hpred.
  pose proof (bv_unsigned_in_range 4 succ) as Hsucc.
  change (bv_modulus 4) with 16%Z in Hpred, Hsucc.
  (* pred << 4 + succ < 16*16 + 16 = 272 < 4096 = 2^12, so bv_wrap 12 is identity *)
  (* Establish bound using multiplication form *)
  assert (Hbound: (0 <= Z.shiftl (bv_unsigned pred) 4 + bv_unsigned succ < 4096)%Z).
  { rewrite Z.shiftl_mul_pow2 by lia. lia. } 
  (* First eliminate inner bv_wrap 12, then outer bv_wrap 4 *)
  (* Use setoid_rewrite to target the inner bv_wrap 12 *)
  setoid_rewrite (bv_wrap_small 12); [| change (bv_modulus 12) with 4096%Z; assumption].
  (* Now prove the outer bv_wrap 4 side condition *)
  rewrite bv_wrap_small; [| change (bv_modulus 4) with 16%Z].
  2: {
    (* Need to show: 0 <= (pred << 4 + succ) >> 4 < 16 *)
    rewrite Z.shiftl_mul_pow2 by lia.
    rewrite Z.shiftr_div_pow2 by lia.
    rewrite Z.div_add_l by lia.
    rewrite Z.div_small by lia.
    lia.
  }
  (* (pred << 4 + succ) >> 4 = pred since succ < 16 *)
  rewrite Z.shiftl_mul_pow2 by lia.
  rewrite Z.shiftr_div_pow2 by lia.
  rewrite Z.div_add_l by lia.
  rewrite Z.div_small by lia.
  rewrite Z.add_0_r.
  reflexivity.
Qed.

(** Helper lemma: extracting low 4 bits from shift+add pattern for FENCE encoding *)
Lemma extract_low_4_from_shift_add (pred succ : definitions.bv 4) :
  definitions.bv_extract 0 4 (definitions.Z_to_bv 12
    (Z.shiftl (bv_unsigned pred) 4 + bv_unsigned succ)) = succ.
Proof.
  apply bv_eq.
  rewrite bv_extract_unsigned.
  rewrite Z_to_bv_unsigned.
  pose proof (bv_unsigned_in_range 4 pred) as Hpred.
  pose proof (bv_unsigned_in_range 4 succ) as Hsucc.
  change (bv_modulus 4) with 16%Z in Hpred, Hsucc.
  (* Establish bound for inner bv_wrap 12 *)
  assert (Hbound: (0 <= Z.shiftl (bv_unsigned pred) 4 + bv_unsigned succ < 4096)%Z).
  { rewrite Z.shiftl_mul_pow2 by lia. lia. }
  (* Eliminate inner bv_wrap 12 *)
  setoid_rewrite (bv_wrap_small 12); [| change (bv_modulus 12) with 4096%Z; assumption].
  (* bv_wrap 4 x = x mod 16, so unfold to expose modulo *)
  unfold bv_wrap; change (bv_modulus 4) with 16%Z.
  (* (pred << 4 + succ) mod 16 = succ since pred << 4 is divisible by 16 *)
  rewrite Z.shiftl_mul_pow2 by lia.
  rewrite Z.add_comm.
  rewrite Z.mod_add by lia.
  rewrite Z.mod_small by lia.
  reflexivity.
Qed.

(** Prove that decode is the left inverse of encode for FENCE instruction (RV32) *)
Lemma decode_encode_fence_correct:
  forall (pred succ : definitions.bv 4),
    @decode_rv32I StdppBV (@encode_rv32I StdppBV (FENCE _ pred succ)) =
      Some (FENCE _ pred succ).
Proof.
  intros.
  unfold decode_rv32I, encode_rv32I.
  unfold decoder.decode, encode.
  unfold encode_itype, option_to_instr, extract_opcode, extract_funct3,
    decode_fence, option_bind, extract_rs1, extract_rd.
  simpl.
  simplify_bv_extract.
  rewrite !Z_to_bv_signed; simpl.
  simplify_bv_extract.
  unfold bv_to_imm_Z.
  rewrite extract_high_4_from_shift_add.
  rewrite extract_low_4_from_shift_add.
  reflexivity.
Qed.

(** Prove that decode is the left inverse of encode for FENCE instruction (RV64) *)
Lemma decode_encode_fence64_correct:
  forall (pred succ : definitions.bv 4),
    @decode_rv64I StdppBV (@encode_rv64I StdppBV (FENCE _ pred succ)) =
      Some (FENCE _ pred succ).
Proof.
  intros.
  unfold decode_rv64I, encode_rv64I.
  unfold decoder.decode, encode.
  unfold encode_itype, option_to_instr, extract_opcode, extract_funct3,
    decode_fence, option_bind, extract_rs1, extract_rd.
  simpl.
  simplify_bv_extract.
  rewrite !Z_to_bv_signed; simpl.
  simplify_bv_extract.
  unfold bv_to_imm_Z.
  rewrite extract_high_4_from_shift_add.
  rewrite extract_low_4_from_shift_add.
  reflexivity.
Qed.
