(** * Macro-Operation Fusion Equivalence Proof

    This module proves that the original and reordered instruction
    sequences are semantically equivalent using ITree's eutt relation.

    Key theorem: fusion_reorder_equiv
    - Both sequences produce the same final state
    - Uses eutt (equivalence up to taus) since no visible events remain
      after interpreting ProcessorE
*)

From Paco Require Import paco.

From ITree Require Import
  ITree
  Basics.Monad
  Core.ITreeDefinition
  Eq.Eqit
  Interp.InterpFacts
  Events.State
  Events.StateFacts.

From RiscVITree Require Import arch.
From RiscVITree Require Import data.
From RiscVITree Require Import data.stdpp_impl.
From RiscVITree Require Import events.
From RiscVITree Require Import instruction.
From RiscVITree Require Import extensions.I.base_insts.
From RiscVITree Require Import arch.RV32I.
From RiscVITree Require Import register.base.
From RiscVITree Require Import rv_encdec.encoder.
From RiscVITree Require Import application.macro_fusion.macro_fusion_prelude.
From RiscVITree Require Import application.app_tactics.
From RiscVITree Require Import application.riscv_facts.
Import RiscVFacts.

Require stdpp.bitvector.definitions.

From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

Import ITreeNotations.
Local Open Scope Z_scope.
Local Open Scope itree_scope.

Module MacroFusionProof.

Import RV32I_interp.state_mod.
Import RV32I_interp.events.
Import MacroFusion.

Section Equivalence.
  #[local] Existing Instance StdppBV.
  #[local] Existing Instance RiscVBaseRegs.

  (** Symbolic parameters - must match macro_fusion_prelude.v *)
  Variable lui_imm : definitions.bv 20.
  Variable addi_imm : definitions.bv 12.
  Variable auipc_imm : definitions.bv 20.
  Variable jalr_offset : definitions.bv 12.

  (** ** Dependency Analysis

      The reordering is valid because:
      1. lui a0 and addi a0 have RAW dependency (must stay ordered)
      2. auipc ra and jalr ra have RAW dependency (must stay ordered)
      3. sub t0, t1, t2 has no dependency with the other instructions

      Register sets are disjoint: {a0} ∩ {ra} ∩ {t0,t1,t2} = ∅ *)

  (** Registers are distinct *)
  Lemma a0_neq_ra : a0 <> ra.
  Proof. unfold a0, ra. intro H. inversion H. Qed.

  Lemma a0_neq_t0 : a0 <> t0.
  Proof. unfold a0, t0. intro H. inversion H. Qed.

  Lemma a0_neq_t1 : a0 <> t1.
  Proof. unfold a0, t1. intro H. inversion H. Qed.

  Lemma a0_neq_t2 : a0 <> t2.
  Proof. unfold a0, t2. intro H. inversion H. Qed.

  Lemma ra_neq_t0 : ra <> t0.
  Proof. unfold ra, t0. intro H. inversion H. Qed.

  Lemma ra_neq_t1 : ra <> t1.
  Proof. unfold ra, t1. intro H. inversion H. Qed.

  Lemma ra_neq_t2 : ra <> t2.
  Proof. unfold ra, t2. intro H. inversion H. Qed.

  (** ** State Relation for Final States

      Two states are related if they have equal values for
      all general-purpose registers and the program counter. *)
  Definition state_equiv (s1 s2 : state) : Prop :=
    (forall r, register.get_gp r s1 = register.get_gp r s2) /\
    register.get_pc s1 = register.get_pc s2.

  (** Lift state_equiv to exec results (state * unit) *)
  Definition result_equiv (r1 r2 : state * unit) : Prop :=
    state_equiv (fst r1) (fst r2).

  (** ** Main Equivalence Theorem

      Both instruction sequences produce equivalent final states.
      Given two initial states that:
      - Have the same register values
      - Have the same PC value
      - Differ only in memory: one contains original_instrs, the other reordered_instrs

      After executing 5 instructions via RV32I_step.loop:
      - Both reach final states with identical register values for a0, ra, t0
      - Both reach final states with identical PC values
        (enabled by keeping auipc at the same offset in both sequences)

      The proof shows that despite different execution orders,
      the final register and PC values are identical because:
      - Independent operations on disjoint register sets commute
      - Dependent operations within each pair maintain their relative order
   *)

  Theorem fusion_reorder_equiv : forall (st_orig st_reord : state),
    state_rel_original lui_imm addi_imm auipc_imm jalr_offset st_orig ->
    state_rel_reordered lui_imm addi_imm auipc_imm jalr_offset st_reord ->
    (* All initial register values match *)
    (forall r, register.get_gp r st_orig = register.get_gp r st_reord) ->
    register.get_pc st_orig = register.get_pc st_reord ->
    (* PC arithmetic does not overflow (5 instructions * 4 bytes = 20) *)
    (bv_to_Z (register.get_pc st_orig) + 20 < definitions.bv_modulus RISCV32.XLEN)%Z ->
    (bv_to_Z (register.get_pc st_reord) + 20 < definitions.bv_modulus RISCV32.XLEN)%Z ->
    (* Both executions produce equivalent final states *)
    eutt result_equiv (exec st_orig) (exec st_reord).
  Proof.
    intros st_orig st_reord Horig Hreord Hreg Hpc Hpc_bound Hpc_bound'.
    unfold exec, state_equiv.

    (* Extract instruction memory hypotheses *)
    unfold state_rel_original in Horig.
    unfold state_rel_reordered in Hreord.
    destruct Horig as (Ho0 & Ho1 & Ho2 & Ho3 & Ho4).
    destruct Hreord as (Hr0 & Hr1 & Hr2 & Hr3 & Hr4).

    (* Unfold loop to 5 iterations *)
    unfold RV32I_step.loop. simpl.

    rewrite interp_state_bind.
    rewrite interp_state_bind.
    
    destruct (exec_lui_step st_orig lui_imm a0 Ho0) as
      [st_orig1 [Hexec1 [Hgp1 [Hpc1 [Hmem1 Hpres1]]]]].
    rewrite Hexec1.
    destruct (exec_lui_step st_reord lui_imm a0 Hr0) as
      [st_reord1 [Hexec2 [Hgp2 [Hpc2 [Hmem2 Hpres2]]]]].
    rewrite Hexec2.
    
    repeat interp_state_step.

    clear Ho0.
    assert (Hpc_eq1' : bv_to_Z (register.get_pc st_orig1) = bv_to_Z (register.get_pc st_orig) + 4).
    {
      rewrite Hpc1.
      apply pc_add_4_unsigned.
      lia.
    }
    rewrite <- Hpc_eq1' in Ho1.
    rewrite <- (read_word_memory_eq _ _ _ Hmem1) in Ho1.
    (* Second instruction - Original: sub t0, t1, t2 *)
    destruct (exec_sub_step st_orig1 t1 t2 t0 Ho1) as
      [st_orig2 [Hexec3 [Hgp3 [Hpc3 [Hmem3 Hpres3]]]]].
    rewrite Hexec3.
    clear Ho1.
    assert (Hpc_eq1'' : bv_to_Z (register.get_pc st_reord1) = bv_to_Z (register.get_pc st_reord) + 4).
    {
      rewrite Hpc2.
      apply pc_add_4_unsigned.
      lia.
    }
    rewrite <- Hpc_eq1'' in Hr1.
    rewrite <- (read_word_memory_eq _ _ _ Hmem2) in Hr1.
    (* Second instruction - Reordered: addi a0, a0, addi_imm *)
    destruct (exec_addi_step st_reord1 addi_imm a0 a0 Hr1) as
      [st_reord2 [Hexec3' [Hgp3' [Hpc3' [Hmem3' Hpres3']]]]].
    rewrite Hexec3'.
    clear Hr1.
    repeat interp_state_step.

    (* === Third instruction === *)
    (* Original: auipc ra, auipc_imm (Ho2) *)
    assert (Hpc_eq2 : bv_to_Z (register.get_pc st_orig2) = bv_to_Z (register.get_pc st_orig) + 8).
    {
      rewrite Hpc3.
      setoid_rewrite Hpc1.
      apply pc_add_8_unsigned. lia.
    }
    rewrite <- Hpc_eq2 in Ho2.
    rewrite <- (read_word_memory_eq _ _ _ (eq_trans Hmem3 Hmem1)) in Ho2.
    destruct (exec_auipc_step st_orig2 auipc_imm ra Ho2) as
      [st_orig3 [Hexec4 [Hgp4 [Hpc4 [Hmem4 Hpres4]]]]].
    rewrite Hexec4.
    clear Ho2.
    (* Reordered: auipc ra, auipc_imm (Hr2) *)
    assert (Hpc_eq2' : bv_to_Z (register.get_pc st_reord2) = bv_to_Z (register.get_pc st_reord) + 8).
    {
      rewrite Hpc3'.
      setoid_rewrite Hpc2.
      apply pc_add_8_unsigned. lia.
    }
    rewrite <- Hpc_eq2' in Hr2.
    rewrite <- (read_word_memory_eq _ _ _ (eq_trans Hmem3' Hmem2)) in Hr2.
    destruct (exec_auipc_step st_reord2 auipc_imm ra Hr2) as
      [st_reord3 [Hexec4' [Hgp4' [Hpc4' [Hmem4' Hpres4']]]]].
    rewrite Hexec4'.
    clear Hr2.
    repeat interp_state_step.

    (* === Fourth instruction === *)
    (* Original: addi a0, a0, addi_imm (Ho3) *)
    assert (Hpc_eq3 : bv_to_Z (register.get_pc st_orig3) = bv_to_Z (register.get_pc st_orig) + 12).
    {
      rewrite Hpc4.
      setoid_rewrite Hpc3.
      setoid_rewrite Hpc1.
      apply pc_add_12_unsigned. lia.
    }
    rewrite <- Hpc_eq3 in Ho3.
    rewrite <- (read_word_memory_eq _ _ _ (eq_trans Hmem4 (eq_trans Hmem3 Hmem1))) in Ho3.
    destruct (exec_addi_step st_orig3 addi_imm a0 a0 Ho3) as
      [st_orig4 [Hexec5 [Hgp5 [Hpc5 [Hmem5 Hpres5]]]]].
    rewrite Hexec5.
    clear Ho3.
    (* Reordered: sub t0, t1, t2 (Hr3) *)
    assert (Hpc_eq3' : bv_to_Z (register.get_pc st_reord3) = bv_to_Z (register.get_pc st_reord) + 12).
    {
      rewrite Hpc4'.
      setoid_rewrite Hpc3'. setoid_rewrite Hpc2.
      apply pc_add_12_unsigned. lia.
    }
    rewrite <- Hpc_eq3' in Hr3.
    rewrite <- (read_word_memory_eq _ _ _ (eq_trans Hmem4' (eq_trans Hmem3' Hmem2))) in Hr3.
    destruct (exec_sub_step st_reord3 t1 t2 t0 Hr3) as
      [st_reord4 [Hexec5' [Hgp5' [Hpc5' [Hmem5' Hpres5']]]]].
    rewrite Hexec5'.
    clear Hr3.
    repeat interp_state_step.

    (* === Fifth instruction === *)
    (* Original: jalr ra, jalr_offset(ra) (Ho4) *)
    assert (Hpc_eq4 : bv_to_Z (register.get_pc st_orig4) = bv_to_Z (register.get_pc st_orig) + 16).
    {
      rewrite Hpc5. setoid_rewrite Hpc4.
      setoid_rewrite Hpc3. setoid_rewrite Hpc1.
      apply pc_add_16_unsigned. lia.
    }
    rewrite <- Hpc_eq4 in Ho4.
    rewrite <- (read_word_memory_eq _ _ _ (eq_trans Hmem5 (eq_trans Hmem4 (eq_trans Hmem3 Hmem1)))) in Ho4.
    destruct (exec_jalr_step st_orig4 jalr_offset ra ra Ho4) as
      [st_orig5 [Hexec6 [Hgp6 [Hpc6 [Hmem6 Hpres6]]]]].
    rewrite Hexec6.
    clear Ho4.
    (* Reordered: jalr ra, jalr_offset(ra) (Hr4) *)
    assert (Hpc_eq4' : bv_to_Z (register.get_pc st_reord4) = bv_to_Z (register.get_pc st_reord) + 16).
    {
      rewrite Hpc5'.
      setoid_rewrite Hpc4'. setoid_rewrite Hpc3'. setoid_rewrite Hpc2.
      apply pc_add_16_unsigned. lia.
    }
    rewrite <- Hpc_eq4' in Hr4.
    rewrite <- (read_word_memory_eq _ _ _ (eq_trans Hmem5' (eq_trans Hmem4' (eq_trans Hmem3' Hmem2)))) in Hr4.
    destruct (exec_jalr_step st_reord4 jalr_offset ra ra Hr4) as
      [st_reord5 [Hexec6' [Hgp6' [Hpc6' [Hmem6' Hpres6']]]]].
    rewrite Hexec6'.
    clear Hr4.
    repeat interp_state_step.
    apply eqit_Ret.
    unfold result_equiv, state_equiv.
    cbn [fst].

    split.
    { (* Prove register equality for all r *)
    intros r.
    (* Case analysis on whether r is one of the modified registers *)
    destruct (Fin.eq_dec r a0) as [Ha0_eq | Ha0_neq].
    - (* r = a0 *)
      subst r.
      (* Original: jalr(ra) -> addi(a0) -> auipc(ra) -> sub(t0) -> lui(a0) *)
      setoid_rewrite (Hpres6 a0 a0_neq_ra).
      setoid_rewrite Hgp5.
      setoid_rewrite (Hpres4 a0 a0_neq_ra).
      setoid_rewrite (Hpres3 a0 a0_neq_t0).
      setoid_rewrite Hgp1.
      (* Reordered: jalr(ra) -> sub(t0) -> auipc(ra) -> addi(a0) -> lui(a0) *)
      setoid_rewrite (Hpres6' a0 a0_neq_ra).
      rewrite (Hpres5' a0 a0_neq_t0).
      rewrite (Hpres4' a0 a0_neq_ra).
      setoid_rewrite Hgp3'.
      setoid_rewrite Hgp2.
      reflexivity.
    - destruct (Fin.eq_dec r ra) as [Hra_eq | Hra_neq].
      + (* r = ra: jalr sets ra := PC + 4 in both paths *)
        subst r.
        setoid_rewrite Hgp6. setoid_rewrite Hgp6'.
        setoid_rewrite Hpc5. setoid_rewrite Hpc5'.
        setoid_rewrite Hpc4. setoid_rewrite Hpc4'.
        setoid_rewrite Hpc3. setoid_rewrite Hpc3'.
        setoid_rewrite Hpc1. setoid_rewrite Hpc2.
        setoid_rewrite Hpc.
        reflexivity.
      + destruct (Fin.eq_dec r t0) as [Ht0_eq | Ht0_neq].
        * (* r = t0 *)
          subst r.
          (* Original: jalr(ra) -> addi(a0) -> auipc(ra) -> sub sets t0 *)
          setoid_rewrite (Hpres6 t0 (ltac:(exact (not_eq_sym ra_neq_t0)))).
          setoid_rewrite (Hpres5 t0 (ltac:(exact (not_eq_sym a0_neq_t0)))).
          setoid_rewrite (Hpres4 t0 (ltac:(exact (not_eq_sym ra_neq_t0)))).
          setoid_rewrite Hgp3.
          (* Reordered: jalr(ra) -> sub sets t0 *)
          setoid_rewrite (Hpres6' t0 (ltac:(exact (not_eq_sym ra_neq_t0)))).
          setoid_rewrite Hgp5'.
          (* t1, t2 through original path (lui preserves) *)
          setoid_rewrite (Hpres1 t1 (ltac:(exact (not_eq_sym a0_neq_t1)))).
          setoid_rewrite (Hpres1 t2 (ltac:(exact (not_eq_sym a0_neq_t2)))).
          (* t1, t2 through reordered path: auipc(ra) -> addi(a0) -> lui(a0) *)
          setoid_rewrite (Hpres4' t1 (ltac:(exact (not_eq_sym ra_neq_t1)))).
          setoid_rewrite (Hpres4' t2 (ltac:(exact (not_eq_sym ra_neq_t2)))).
          setoid_rewrite (Hpres3' t1 (ltac:(exact (not_eq_sym a0_neq_t1)))).
          setoid_rewrite (Hpres3' t2 (ltac:(exact (not_eq_sym a0_neq_t2)))).
          setoid_rewrite (Hpres2 t1 (ltac:(exact (not_eq_sym a0_neq_t1)))).
          setoid_rewrite (Hpres2 t2 (ltac:(exact (not_eq_sym a0_neq_t2)))).
          setoid_rewrite (Hreg t1). setoid_rewrite (Hreg t2).
          reflexivity.
        * (* r ≠ a0, ra, t0: preserved through all instructions *)
          (* Original path: lui -> sub -> auipc -> addi -> jalr *)
          setoid_rewrite (Hpres6 r Hra_neq).
          setoid_rewrite (Hpres5 r Ha0_neq).
          setoid_rewrite (Hpres4 r Hra_neq).
          setoid_rewrite (Hpres3 r Ht0_neq).
          setoid_rewrite (Hpres1 r Ha0_neq).
          (* Reordered path: lui -> addi -> auipc -> sub -> jalr *)
          setoid_rewrite (Hpres6' r Hra_neq).
          setoid_rewrite (Hpres5' r Ht0_neq).
          setoid_rewrite (Hpres4' r Hra_neq).
          setoid_rewrite (Hpres3' r Ha0_neq).
          setoid_rewrite (Hpres2 r Ha0_neq).
          (* Now both sides equal initial register value *)
          apply Hreg.
    }
    { (* PC equivalence *)
      (* Both JALR compute: PC := (ra + jalr_offset) & ~1 *)
      setoid_rewrite Hpc6. setoid_rewrite Hpc6'.
      (* Show pre-JALR ra values are equal *)
      (* Original: addi preserves ra -> auipc sets ra from PC at offset 8 *)
      setoid_rewrite (Hpres5 ra (ltac:(exact (not_eq_sym a0_neq_ra)))).
      setoid_rewrite Hgp4.
      (* Reordered: sub preserves ra -> auipc sets ra from PC at offset 8 *)
      setoid_rewrite (Hpres5' ra ra_neq_t0).
      setoid_rewrite Hgp4'.
      (* Both PCs at offset 8 are equal given initial PCs match *)
      setoid_rewrite Hpc3. setoid_rewrite Hpc1.
      setoid_rewrite Hpc3'. setoid_rewrite Hpc2.
      setoid_rewrite Hpc.
      reflexivity.
    }
  Qed.

End Equivalence.

End MacroFusionProof.
