(** * Common Lemmas for Encode/Decode Correctness Proofs

    This file contains helper lemmas used across all extension-specific
    encode/decode correctness proofs.
*)

Require Import RiscVITree.arch.RV32I.
Require Import RiscVITree.arch.RV64I.
Require Import RiscVITree.instruction.
Require Import RiscVITree.rv_encdec.decoder.
Require Import RiscVITree.rv_encdec.encoder.
Require Import RiscVITree.rv_encdec.facts.
Require Import RiscVITree.data.stdpp_impl.
Require Import RiscVITree.data.bitvector_tactics.
Require Import RiscVITree.rv_encdec.opcodes.
From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.NArith.
Require stdpp.bitvector.definitions.
From stdpp Require Import definitions.
Require Import stdpp.fin.

Local Open Scope Z_scope.
Local Open Scope nat_scope.

(** Lemma: nat_to_fin with a proof equals the original fin if they represent the same number *)
Lemma nat_to_fin_eq (regidx : RV32I_reg) (H : regidx < RISCV32.num_regs) :
  nat_to_fin H = regidx.
Proof.
  f_equal.
  apply (inj fin_to_nat).
  rewrite (fin_to_nat_to_fin regidx RISCV32.num_regs H).
  reflexivity.
Qed.

(** Local lemma: Convert reg_id_to_Z bounds to fin bounds *)
Lemma reg_id_in_bounds (regidx : RV32I_reg) :
  (0 ≤ reg_id_to_Z regidx < Z.of_nat RISCV32.num_regs)%Z ->
  regidx < RISCV32.num_regs.
Proof.
  intros H.
  unfold reg_id_to_Z in H.
  lia.
Qed.

Lemma bv5_to_reg_id_Some:
  forall n (H: n < RISCV32.num_regs),
    bv5_to_reg_id RISCV32.num_regs (Z_to_bv 5 (Z.of_nat n)) = Some (nat_to_fin H).
Proof.
  intros n H.
  unfold RISCV32.num_regs.
  unfold RISCV32.num_regs in H.
  simpl.
  unfold bv5_to_reg_id.
  assert (Z.to_nat (data.bv_to_Z (Z_to_bv 5 (Z.of_nat n))) = n).
  {
    rewrite bv_Z_roundtrip.
    lia.
    lia.
    unfold bv_modulus.
    lia.
  }
  rewrite bv_Z_roundtrip; [| lia | unfold RISCV32.num_regs in H; unfold bv_modulus; lia].
  rewrite Nat2Z.id.
  destruct (decide _).
  - apply f_equal.
    apply (inj fin_to_nat).
    rewrite (fin_to_nat_to_fin n 32 l).
    rewrite (fin_to_nat_to_fin n 32 H) at 1.
    done.
  - done.
Qed.
