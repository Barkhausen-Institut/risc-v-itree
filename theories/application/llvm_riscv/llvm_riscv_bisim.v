(** * LLVM IR to RISC-V Weak Bisimulation Proof

    This module contains the main weak bisimulation theorem proving
    semantic equivalence between LLVM IR and compiled RISC-V code.
*)

From Paco Require Import paco.

From ITree Require Import
  ITree
  Basics.Monad
  Core.ITreeDefinition
  Eq.Eqit
  Interp.InterpFacts
  Events.State
  Events.StateFacts
  Eq.Rutt
  Eq.RuttFacts
  Interp.TranslateFacts.

From RiscVITree Require Import arch.
From RiscVITree Require Import data.
From RiscVITree Require Import events.
From RiscVITree Require Import instruction.
From RiscVITree Require Import extensions.I.base_insts.
From RiscVITree Require Import data.stdpp_impl.
From RiscVITree Require Import arch.RV32I.
From RiscVITree Require Import rv_encdec.encoder.
From RiscVITree Require Import register.base.
From RiscVITree Require Import data.bitvector_tactics.
From RiscVITree Require Import vmem.VMConfig.
From RiscVITree Require Import rv_encdec.stdpp_facts.
From RiscVITree Require Import application.llvm_riscv.llvm_riscv_prelude.
From RiscVITree Require Import application.app_tactics.
From RiscVITree Require Import application.riscv_facts.
Import RiscVFacts.
Require stdpp.bitvector.definitions.
Require stdpp.bitvector.bitvector.

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import String.
From Stdlib Require Import Lia.
Import ListNotations.

From Vellvm Require Import Syntax.LLVMAst Syntax.DynamicTypes.
From Vellvm Require Import Semantics.LLVMEvents.
From Vellvm Require Import Semantics.Denotation.
From Vellvm Require Import Semantics.InterpretationStack.
From Vellvm Require Import Semantics.TopLevel.
From Vellvm Require Import Theory.InterpreterCFG.
From Vellvm Require Import Handlers.Local.
From Vellvm Require Import Handlers.Global.

Import ITreeNotations.
Import InterpreterStack64BitIntptr.
Import LLVM.
Import D.

Module CFGT := CFGTheory InterpreterStack64BitIntptr TopLevel64BitIntptr.
Import CFGT.
Import CFGTactics.
Import SemNotations.

Import RV32I_interp.state_mod.
Import RV32I_interp.events.
Import LLVM_Semantics.
Import RISCV_Semantics.
Import BisimulationProof.

Local Open Scope Z_scope.
Local Open Scope itree_scope.

Section BisimProof.
  #[local] Existing Instance StdppBV.
  #[local] Existing Instance RiscVBaseRegs.

  (** Lemma: Z_mod_modulus is identity for values in range [0, modulus) *)
  Lemma Z_mod_modulus_small : forall (n : positive) (z : Z),
    0 <= z < @Integers.modulus n ->
    @Integers.Z_mod_modulus n z = z.
  Proof.
    intros n z Hrange.
    rewrite Integers.Z_mod_modulus_eq.
    rewrite Z.mod_small; [reflexivity | assumption].
  Qed.

  (** If a + b < M and 0 <= a, then b < M *)
  Lemma Z_bound_from_sum (a b M : Z) :
    (0 <= a)%Z -> (a + b < M)%Z -> (b < M)%Z.
  Proof. lia. Qed.

  (** Final state relation: relates LLVM local env with RISC-V state after computation.
      - LLVM stores the loaded value in local variable "v1"
      - RISC-V stores the loaded value in register a0 (lw a0, 0(t0)) *)
  Definition result_rel (llvm_result : llvm_local_env * (global_env * unit))
                        (riscv_result : state * unit) : Prop :=
    let (l', _) := llvm_result in
    let (st', _) := riscv_result in
    exists v1_uv,
      FMapAList.alist_find (Name "v1"%string) l' = Some v1_uv /\
      v1_uv = z_to_uvalue_i32 (bv_to_z (register.get_gp a0 st')).

  (** Main weak bisimulation theorem using rutt (after interpretation) *)
  Theorem llvm_riscv_weak_bisim_interp :
    forall (g : global_env) (l : llvm_local_env) (st : state),
    state_rel l st ->
    (bv_to_Z (register.get_pc st) + 4 < definitions.bv_modulus RISCV32.XLEN)%Z ->
    (bv_to_Z (register.get_pc st) + 8 < definitions.bv_modulus RISCV32.XLEN)%Z ->
    (bv_to_Z (register.get_gp a0 st) + 4 * bv_to_Z (register.get_gp a1 st) < definitions.bv_modulus RISCV32.XLEN)%Z ->
    rutt obs_REv obs_RAns result_rel
         (llvm_array_load_interp g l)
         (riscv_array_load_interp st).
  Proof.
    intros g l st Hstate_rel Hpc_bound4 Hpc_bound8 Haddr_no_overflow.
    unfold llvm_array_load_interp.
    rewrite llvm_array_load_unfold'_eq.
    unfold llvm_array_load_unfolded'.
    unfold riscv_array_load_interp.

    (* The proof strategy:
       1. Both sides will step through their respective computations
       2. LLVM side: interp_cfg2 handles LocalRead/LocalWrite, leaving MemoryE
       3. RISC-V side: interp_state handles ProcessorE and InstrFetch, leaving VMemE
       4. When LLVM does Load and RISC-V does VMemRead, we use rutt_Vis

       Key lemmas:
       - rutt_Ret: prove rutt when both sides return
       - rutt_Vis: prove rutt when both sides emit related visible events
       - rutt_add_Tau_l/r: add tau on either side
       - rutt_inv_Tau_l/r: remove tau from either side

       The coinductive proof with pcofix works as follows:
       - pcofix CIH gives us coinductive hypothesis r
       - pfold wraps goal to use ruttF constructors
       - When proving continuations, use "right; apply CIH" or "left; pfold"
    *)

    (* Step 1: Rewrite LLVM side using interp_cfg2_bind *)
    (* interp_cfg2 (x <- t;; k) ≈ x <- interp_cfg2 t;; interp_cfg2 (k ...) *)
    (* rewrite interp_cfg2_bind. *)

    (* Step 2: Rewrite RISC-V side *)
    unfold RV32I_step.loop.
    rewrite interp_state_bind.
    destruct Hstate_rel as [ [base_uv [Hbase_lookup Hbase_eq]]
                             [[idx_uv [Hidx_lookup Hidx_eq]]
                             [Hinstr0 [Hinstr1 Hinstr2]]] ].
    (* rewrite interp_cfg2_LR with (v := base_uv); [| assumption]. 
       rewrite bind_ret_l. *)
    destruct (exec_slli_step st Hinstr0) as [st1 [Hstep1 [Ht0_eq1 [Hpc_eq1 [Ha0_eq1 [Ha1_eq1 Hmem_eq1]]]]]].
    rewrite Hstep1; clear Hstep1.
    interp_state_step.
    clear Hinstr0.
    rewrite interp_state_bind.
    assert (Hpc_eq1' : bv_to_Z (register.get_pc st1) = bv_to_Z (register.get_pc st) + 4).
    {
      rewrite Hpc_eq1.
      apply pc_add_4_unsigned.
      assumption.
    }
    rewrite <- Hpc_eq1' in Hinstr1.
    rewrite <- (read_word_memory_eq _ _ _ Hmem_eq1) in Hinstr1.
    destruct (exec_add_step st1 Hinstr1) as [st2 [Hstep2 [Ht0_eq2 [Hpc_eq2 [Ha0_eq2 [Ha1_eq2 Hmem_eq2]]]]]].
    rewrite Hstep2; clear Hstep2.
    interp_state_step.
    unfold riscv_handler. 
    unfold case_, Case_sum1, case_sum1.
    unfold processor_handler_VMemE.
    repeat interp_state_step.
    unfold RV32I_step.try_step.
    unfold RV32I_step.run_hart_active.
    repeat interp_state_step.
    unfold processor_handler_gen.
    repeat interp_state_step.
    unfold RV32I_step.fetch.
    repeat interp_state_step.
    assert (Hpc_eq2' : bv_to_Z (register.get_pc st2) = bv_to_Z (register.get_pc st) + 8).
    {
      rewrite Hpc_eq2.
      setoid_rewrite Hpc_eq1.
      apply pc_add_8_unsigned.
      assumption.
    }
    rewrite <- Hpc_eq2' in Hinstr2.
    rewrite <- (read_word_memory_eq _ _ _ (eq_trans Hmem_eq2 Hmem_eq1)) in Hinstr2.
    simpl in Hinstr2.
    rewrite Hinstr2.
    repeat interp_state_step.
    unfold RV32I_step.instr_mod.execute.
    unfold decoder.option_to_instr.
    simplify_bv_extract.
    simpl.
    rewrite !definitions.Z_to_bv_signed; simpl.
    unfold decoder.decode_load.
    unfold decoder.extract_funct3.
    unfold decoder.bv_eq_const.
    simplify_bv_extract.
    simpl.
    rewrite !definitions.Z_to_bv_signed; simpl.
    cbn -[vector.vinsert t0 a1 a0].
    simplify_bv_extract.
    unfold reg_id_to_Z.
    setoid_rewrite (bv5_to_reg_id_Some _ t0_in_bounds).
    rewrite (nat_to_fin_eq t0 t0_in_bounds).
    simpl.
    setoid_rewrite (bv5_to_reg_id_Some _ a0_in_bounds).
    rewrite (nat_to_fin_eq a0 a0_in_bounds).
    cbn -[vector.vinsert t0 a1 a0].
    unfold RV32I_step.instr_mod.base_inst.exec_LOAD.
    repeat interp_state_step.
    change (base.lookup_total t0 (gp_regs st2)) with (register.get_gp t0 st2).
    
    (* symbolic execute LLVMIR *)
    rewrite interp_cfg2_bind.
    rewrite interp_cfg2_LR with (v := base_uv); [| assumption].
    rewrite bind_ret_l.
    rewrite interp_cfg2_bind.
    rewrite interp_cfg2_LR with (v := idx_uv); [| assumption].
    rewrite bind_ret_l.
    rewrite interp_cfg2_bind.
    rewrite interp_cfg2_gep_i32.
    rewrite bind_ret_l.
    rewrite interp_cfg2_bind.
    rewrite interp_cfg2_LW.
    simpl.
    rewrite bind_ret_l.
    rewrite interp_cfg2_bind.
    rewrite interp_cfg2_LR with (v := gep_i32_result base_uv idx_uv).
    rewrite bind_ret_l.
    rewrite interp_cfg2_bind.
    rewrite interp_cfg2_concretize_id.
    rewrite bind_ret_l.
    rewrite interp_cfg2_bind.
    
    destruct (interp_cfg2_pick_unique_id
    g (FMapAList.alist_add (Name "p1") (gep_i32_result base_uv idx_uv) l)
        (gep_i32_result base_uv idx_uv)) as [p1_dv [Hp1_pick Hp1_conv]].
    rewrite Hp1_pick.
    rewrite bind_ret_l.
    rewrite interp_cfg2_bind.
    rewrite interp_cfg2_Load.
    2: {
      simpl.
      reflexivity.
    }
    rewrite bind_bind.
    eapply rutt_bind with (RR := load_val_rel).
    - apply rutt_trigger.
      + unfold obs_REv, get_MemoryE. simpl.
        split; [| reflexivity].
        unfold addr_eq.
        simpl.
        change (base.lookup_total t0 (gp_regs st2)) with (register.get_gp t0 st2).
        setoid_rewrite Ht0_eq2.
        unfold gep_i32_result in Hp1_conv.
        simpl in Hp1_conv.
        
        injection Hp1_conv as Hp1_dv_eq.
        rewrite <- Hp1_dv_eq.
        rewrite Hbase_eq.
        rewrite Hidx_eq.
        simpl.
        change (base.lookup_total a0 (gp_regs st1)) with (register.get_gp a0 st1).
        rewrite Ha0_eq1.
        change (base.lookup_total t0 (gp_regs st1)) with (register.get_gp t0 st1).
        rewrite Ht0_eq1.
        unfold bv32_to_dvalue.
        f_equal.
        f_equal.
        unfold imm12.
        rewrite definitions.Z_to_bv_small; [|unfold definitions.bv_modulus; lia].
        rewrite Z_mod_modulus_small.
        2: {
          pose proof (definitions.bv_unsigned_in_range 32 (base.lookup_total a0 (gp_regs st))).
          unfold Integers.modulus.
          unfold definitions.bv_modulus in H.
          rewrite two_power_pos_equiv.
          unfold bv_to_z.
          unfold bv_to_Z.
          simpl.
          exact H.
        }
        unfold bv_to_z.
        rewrite Z_mod_modulus_small.
        2: {
          pose proof (definitions.bv_unsigned_in_range 32 (base.lookup_total a1 (gp_regs st))).
          unfold Integers.modulus.
          unfold definitions.bv_modulus in H.
          rewrite two_power_pos_equiv.
          unfold bv_to_z.
          unfold bv_to_Z.
          simpl.
          exact H.
        }
        rewrite bv_sign_extend_zero.
        rewrite bv_add_zero_r.
        change (base.lookup_total a1 (gp_regs st)) with (register.get_gp a1 st).
        unfold bv_to_Z.
        simpl.
        rewrite <- bv_shiftl_2_unsigned; [| lia |].
        rewrite bv_add_unsigned_no_overflow.
        unfold RISCV32.XLEN.
        reflexivity.
        rewrite bv_shiftl_2_unsigned.
        unfold bv_to_Z in Haddr_no_overflow.
        simpl in Haddr_no_overflow.
        assumption.
        unfold RISCV32.XLEN.
        lia.
        unfold bv_to_Z in Haddr_no_overflow.
        simpl in Haddr_no_overflow.
        pose proof (definitions.bv_unsigned_in_range RISCV32.XLEN (base.lookup_total a0 (gp_regs st))) as Ha0_range.
        destruct Ha0_range as [Ha0_range _].
        apply (Z_bound_from_sum _ _ _ Ha0_range Haddr_no_overflow).
        unfold bv_to_Z in Haddr_no_overflow.
        simpl in Haddr_no_overflow.
        pose proof (definitions.bv_unsigned_in_range RISCV32.XLEN (base.lookup_total a0 (gp_regs st))) as Ha0_range.
        destruct Ha0_range as [Ha0_range _].
        apply (Z_bound_from_sum _ _ _ Ha0_range Haddr_no_overflow).
        + intros t1 t2.
          unfold obs_RAns.
          simpl.
          intros; assumption.
    - intros r1 r2 H.
      repeat interp_state_step.
      destruct r2 as [rv | err] eqn:Hr2.
      {
        repeat interp_state_step_nosimpl.
        rewrite interp_cfg2_bind.
        rewrite interp_cfg2_LW.
        rewrite bind_ret_l.
        rewrite interp_cfg2_ret.
        cbn -[vector.vinsert t0 a1 a0].
        repeat interp_state_step_nosimpl.
        cbn -[vector.vinsert t0 a1 a0].
        repeat interp_state_step_nosimpl.
        unfold RV32I_step.tick_pc.
        cbn -[vector.vinsert t0 a1 a0].
        repeat interp_state_step_nosimpl.
        cbn -[vector.vinsert t0 a1 a0].
        repeat interp_state_step_nosimpl.
        cbn -[vector.vinsert t0 a1 a0].
        repeat interp_state_step_nosimpl.
        cbn -[vector.vinsert t0 a1 a0].
        repeat interp_state_step_nosimpl.
        cbn -[vector.vinsert t0 a1 a0].
        apply rutt_Ret.
        unfold result_rel.
        cbn -[vector.vinsert t0 a1 a0].
        exists r1.
        split; [reflexivity | ].
        setoid_rewrite vector.vlookup_insert.
        unfold load_val_rel in H.
        unfold RISCV32.XLEN, width_to_bits, width_to_bytes.
        assert (H84: (8 * 4)%N = 32%N). { lia. }
        rewrite H84.
        rewrite extract_exact.
        unfold bv_to_z in H.
        unfold bv_to_Z in H.
        simpl in H.
        rewrite definitions.bv_sign_extend_idemp.
        assumption.
      }
      {
        repeat interp_state_step_nosimpl.
        rewrite interp_cfg2_bind.
        rewrite interp_cfg2_LW.
        repeat interp_state_step_nosimpl.
        rewrite interp_cfg2_ret.
        cbn -[vector.vinsert t0 a1 a0].
        repeat interp_state_step_nosimpl.
        cbn -[vector.vinsert t0 a1 a0].
        repeat interp_state_step_nosimpl.
        destruct err.
        + unfold RV32I_step.tick_pc.
          cbn -[vector.vinsert t0 a1 a0].
          repeat interp_state_step_nosimpl.
          cbn -[vector.vinsert t0 a1 a0].
          repeat interp_state_step_nosimpl.
          cbn -[vector.vinsert t0 a1 a0].
          repeat interp_state_step_nosimpl.
          cbn -[vector.vinsert t0 a1 a0].
          repeat interp_state_step_nosimpl.
          apply rutt_Ret.
          unfold result_rel.
          cbn -[vector.vinsert t0 a1 a0].
          destruct H.
        + unfold RV32I_step.tick_pc.
          cbn -[vector.vinsert t0 a1 a0].
          repeat interp_state_step_nosimpl.
          cbn -[vector.vinsert t0 a1 a0].
          repeat interp_state_step_nosimpl.
          apply rutt_Ret.
          destruct H.
      }
Qed.

End BisimProof.
