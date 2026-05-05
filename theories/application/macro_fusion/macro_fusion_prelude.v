(** * Macro-Operation Fusion Case Study - Prelude

    This module defines the instruction sequences for verifying
    macro-operation fusion correctness using ITree weak bisimulation.

    The case study demonstrates that reordering instructions to enable
    hardware fusion preserves program semantics.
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
From RiscVITree Require Import data.bitvector_tactics.
From RiscVITree Require Import rv_encdec.stdpp_facts.
From RiscVITree Require Import application.app_tactics.
From RiscVITree Require Import application.riscv_facts.
Import RiscVFacts.

Require stdpp.bitvector.definitions.
Require stdpp.fin.

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import NArith.
Import ListNotations.

Import ITreeNotations.
Local Open Scope Z_scope.
Local Open Scope itree_scope.

Module MacroFusion.

Import RV32I_interp.state_mod.
Import RV32I_interp.events.

Section Definitions.
  #[local] Existing Instance StdppBV.
  #[local] Existing Instance RiscVBaseRegs.

  (** ** Symbolic Parameters
      For generality in proofs, we use symbolic values instead of concrete constants. *)

  (* Immediate values for LUI/ADDI pair (argument construction) *)
  Variable lui_imm : definitions.bv 20.    (* e.g., 0x80000 *)
  Variable addi_imm : definitions.bv 12.   (* e.g., 0x456 *)

  (* Immediate values for AUIPC/JALR pair (call construction) *)
  Variable auipc_imm : definitions.bv 20.  (* e.g., 0x0 *)
  Variable jalr_offset : definitions.bv 12. (* e.g., 100 *)

  (** ** Register Definitions
      RISC-V ABI register names *)

  (* Argument registers *)
  Definition a0 : RV32I_reg := ltac:(reg 10%nat).

  (* Return address register *)
  Definition ra : RV32I_reg := ltac:(reg 1%nat).

  (* Temporary registers *)
  Definition t0 : RV32I_reg := ltac:(reg 5%nat).
  Definition t1 : RV32I_reg := ltac:(reg 6%nat).
  Definition t2 : RV32I_reg := ltac:(reg 7%nat).

  (** ** Original Instruction Sequence (Fusion Inhibited)

      The baseline sequence where independent instructions are
      interleaved, breaking fusion opportunities:

      lui   a0, lui_imm       # Arg High
      sub   t0, t1, t2        # Independent (breaks fusion)
      auipc ra, auipc_imm     # Call High
      addi  a0, a0, addi_imm  # Arg Low (separated from lui)
      jalr  ra, jalr_offset(ra) # Call Low (separated from auipc)
  *)
  Definition original_instrs : list (definitions.bv 32) := [
    encode_rv32I (UTYPE _ lui_imm a0 LUI);           (* lui   a0, lui_imm *)
    encode_rv32I (RTYPE _ t1 t2 t0 SUB);             (* sub   t0, t1, t2  *)
    encode_rv32I (UTYPE _ auipc_imm ra AUIPC);       (* auipc ra, auipc_imm *)
    encode_rv32I (ITYPE _ addi_imm a0 a0 ADDI);      (* addi  a0, a0, addi_imm *)
    encode_rv32I (JALRTYPE _ jalr_offset ra ra)      (* jalr  ra, jalr_offset(ra) *)
  ].

  (** ** Reordered Instruction Sequence (Fusion Enabled)

      The optimized sequence where the lui/addi pair is adjacent:

      lui   a0, lui_imm       # Arg High  \
      addi  a0, a0, addi_imm  # Arg Low   / Fused to LoadImm32
      auipc ra, auipc_imm     # Call High (same offset as original)
      sub   t0, t1, t2        # Independent (moved after auipc)
      jalr  ra, jalr_offset(ra) # Call Low
  *)
  Definition reordered_instrs : list (definitions.bv 32) := [
    encode_rv32I (UTYPE _ lui_imm a0 LUI);           (* lui   a0, lui_imm *)
    encode_rv32I (ITYPE _ addi_imm a0 a0 ADDI);      (* addi  a0, a0, addi_imm *)
    encode_rv32I (UTYPE _ auipc_imm ra AUIPC);       (* auipc ra, auipc_imm *)
    encode_rv32I (RTYPE _ t1 t2 t0 SUB);             (* sub   t0, t1, t2  *)
    encode_rv32I (JALRTYPE _ jalr_offset ra ra)      (* jalr  ra, jalr_offset(ra) *)
  ].

  (** Number of instructions in each sequence *)
  Definition num_instrs : nat := 5.


  (** ** Interpreted Execution using RV32I_step.loop

      After interpreting ProcessorE events with the state handler,
      we get ITrees over VMemE only. For pure register instructions
      (no memory access), this results in Ret with final state.

      Note: The same exec function is used for both original and reordered
      sequences. The difference is in the initial state - which instructions
      are loaded in memory (state_rel_original vs state_rel_reordered). *)

  Definition exec (st : state) : itree VMemE (state * unit) :=
    interp_state riscv_handler (RV32I_step.loop num_instrs) st.

  (** ** State Relation

      The state_rel predicate ensures instructions are loaded in memory at PC.
      Note: exec_original and exec_reordered use the same loop, but with
      different initial states that have different instructions loaded. *)

  Definition state_rel_original (st : state) : Prop :=
    let instrs := original_instrs in
    let pc_z := bv_to_Z (register.get_pc st) in
    RV32I_interp.vec_interp.read_word pc_z st = Some (nth 0 instrs (Z_to_bv 32 0)) /\
    RV32I_interp.vec_interp.read_word (pc_z + 4) st = Some (nth 1 instrs (Z_to_bv 32 0)) /\
    RV32I_interp.vec_interp.read_word (pc_z + 8) st = Some (nth 2 instrs (Z_to_bv 32 0)) /\
    RV32I_interp.vec_interp.read_word (pc_z + 12) st = Some (nth 3 instrs (Z_to_bv 32 0)) /\
    RV32I_interp.vec_interp.read_word (pc_z + 16) st = Some (nth 4 instrs (Z_to_bv 32 0)).

  Definition state_rel_reordered (st : state) : Prop :=
    let instrs := reordered_instrs in
    let pc_z := bv_to_Z (register.get_pc st) in
    RV32I_interp.vec_interp.read_word pc_z st = Some (nth 0 instrs (Z_to_bv 32 0)) /\
    RV32I_interp.vec_interp.read_word (pc_z + 4) st = Some (nth 1 instrs (Z_to_bv 32 0)) /\
    RV32I_interp.vec_interp.read_word (pc_z + 8) st = Some (nth 2 instrs (Z_to_bv 32 0)) /\
    RV32I_interp.vec_interp.read_word (pc_z + 12) st = Some (nth 3 instrs (Z_to_bv 32 0)) /\
    RV32I_interp.vec_interp.read_word (pc_z + 16) st = Some (nth 4 instrs (Z_to_bv 32 0)).

  (** ** Register Sets for Dependency Analysis

      SetA = {a0}       - Argument construction registers
      SetC = {ra}       - Call construction registers
      SetI = {t0,t1,t2} - Independent computation registers

      Key property: SetA ∩ SetC ∩ SetI = ∅
      This ensures no data hazards when reordering. *)

  Definition set_A : list RV32I_reg := [a0].
  Definition set_C : list RV32I_reg := [ra].
  Definition set_I : list RV32I_reg := [t0; t1; t2].

  (** ** Per-instruction Symbolic Execution Lemmas

      These lemmas establish the effect of each instruction on the state.
      Similar to exec_slli_step and exec_add_step in llvm_riscv_prelude.v *)

  (** LUI instruction: rd := imm << 12 *)
  Lemma exec_lui_step : forall (st : state) imm rd,
    RV32I_interp.vec_interp.read_word (bv_to_Z (register.get_pc st)) st =
      Some (encode_rv32I (UTYPE _ imm rd LUI)) ->
    exists st',
      interp_state riscv_handler RV32I_step.try_step st ≈ Ret (st', false) /\
      register.get_gp rd st' = definitions.bv_shiftl (definitions.bv_zero_extend 32 imm) (Z_to_bv 32 12) /\
      register.get_pc st' = definitions.bv_add (register.get_pc st) (Z_to_bv 32 4) /\
      memory st' = memory st /\
      (forall r, r <> rd -> register.get_gp r st' = register.get_gp r st).
  Proof.
    intros st imm rd Hinstr.
    eexists.
    (* Step 1: Unfold try_step and run_hart_active *)
    unfold RV32I_step.try_step, RV32I_step.run_hart_active.
    split.
    repeat interp_state_step.
    (* Step 2: Unfold handler case analysis *)
    unfold processor_handler_VMemE, processor_handler_gen.
    unfold riscv_handler, case_, Case_sum1, case_sum1.
    simpl.
    repeat interp_state_step.
    (* Step 3: Unfold fetch *)
    unfold RV32I_step.fetch.
    repeat interp_state_step.
    unfold instr_fetch_handler.
    (* Step 4: Apply instruction hypothesis *)
    simpl in Hinstr.
    rewrite Hinstr.
    clear Hinstr.
    repeat interp_state_step.
    unfold processor_handler_VMemE, processor_handler_gen.
    simpl.
    repeat interp_state_step.
    (* Step 5: Decode the instruction *)
    unfold decoder.option_to_instr.
    simpl.
    simplify_bv_extract.
    simpl.
    rewrite !definitions.Z_to_bv_signed; simpl.
    (* Step 6: Decode UTYPE (LUI) *)
    unfold decoder.decode_utype.
    simpl.
    simplify_bv_extract.
    simpl.
    rewrite !definitions.Z_to_bv_signed; simpl.

    (* Step 7: Handle register ID conversion *)
    (* rd is a parameter, so we use bv5_to_reg_id_Some with fin_to_nat_lt *)
    setoid_rewrite (bv5_to_reg_id_Some _ (fin.fin_to_nat_lt rd)).
    setoid_rewrite (nat_to_fin_eq rd (fin.fin_to_nat_lt rd)).
    simpl.
    repeat interp_state_step.
    (* Step 8: Execute LUI 
    unfold RV32I_step.instr_mod.execute.
    simpl.
    unfold RV32I_step.instr_mod.base_inst.exec_LUI.
    repeat interp_state_step_nosimpl. *)
    (* Step 9: Tick PC *)
    unfold RV32I_step.tick_pc.
    simpl.
    repeat interp_state_step.
    (* Step 10: Prove the final goals *)
    - (* ITree equivalence *)
      (* Symbolic execution through the remaining binds *)
      reflexivity.
    - split.
      + (* rd gets imm << 12 *)
        unfold gp_regs.
        setoid_rewrite vector.vlookup_insert.
        pose proof bv_concat_zero_eq_shiftl 20 12 imm.
        compute in H.
        setoid_rewrite H.
        unfold RISCV32.XLEN.
        rewrite definitions.bv_sign_extend_idemp.
        reflexivity.
      + split.
        * (* PC advances by 4 *)
          simpl.
          reflexivity.
        * split.
          -- (* Memory unchanged *)
             simpl.
             reflexivity.
          -- (* Other registers unchanged *)
             intros r Hneq.
             unfold gp_regs.
             setoid_rewrite vector.vlookup_insert_ne; [reflexivity | ].
             intro H.
             apply Hneq.
             exact (eq_sym H).
  Qed.


  (** ADDI instruction: rd := rs1 + sign_extend(imm) *)
  Lemma exec_addi_step : forall (st : state) imm rs rd,
    RV32I_interp.vec_interp.read_word (bv_to_Z (register.get_pc st)) st =
      Some (encode_rv32I (ITYPE _ imm rs rd ADDI)) ->
    exists st',
      interp_state riscv_handler RV32I_step.try_step st ≈ Ret (st', false) /\
      register.get_gp rd st' = definitions.bv_add (register.get_gp rs st) (definitions.bv_sign_extend 32 imm) /\
      register.get_pc st' = definitions.bv_add (register.get_pc st) (Z_to_bv 32 4) /\
      memory st' = memory st /\
      (forall r, r <> rd -> register.get_gp r st' = register.get_gp r st).
  Proof.
    intros st imm rs rd Hinstr.
    eexists.
    (* Step 1: Unfold try_step and run_hart_active *)
    unfold RV32I_step.try_step, RV32I_step.run_hart_active.
    split.
    repeat interp_state_step.
    (* Step 2: Unfold handler case analysis *)
    unfold processor_handler_VMemE, processor_handler_gen.
    unfold riscv_handler, case_, Case_sum1, case_sum1.
    simpl.
    repeat interp_state_step.
    (* Step 3: Unfold fetch *)
    unfold RV32I_step.fetch.
    repeat interp_state_step.
    unfold instr_fetch_handler.
    (* Step 4: Apply instruction hypothesis *)
    simpl in Hinstr.
    rewrite Hinstr.
    clear Hinstr.
    repeat interp_state_step.
    unfold processor_handler_VMemE, processor_handler_gen.
    simpl.
    repeat interp_state_step.
    (* Step 5: Decode the instruction *)
    unfold decoder.option_to_instr.
    simpl.
    simplify_bv_extract.
    simpl.
    rewrite !definitions.Z_to_bv_signed; simpl.
    (* Step 6: Decode ITYPE (ADDI) *)
    unfold decoder.decode_itype.
    simpl.
    simplify_bv_extract.
    simpl.
    rewrite !definitions.Z_to_bv_signed; simpl.
    (* Step 7: Handle register ID conversion *)
    setoid_rewrite (bv5_to_reg_id_Some _ (fin.fin_to_nat_lt rs)).
    setoid_rewrite (nat_to_fin_eq rs (fin.fin_to_nat_lt rs)).
    simpl.
    setoid_rewrite (bv5_to_reg_id_Some _ (fin.fin_to_nat_lt rd)).
    setoid_rewrite (nat_to_fin_eq rd (fin.fin_to_nat_lt rd)).
    simpl.
    unfold RV32I_step.instr_mod.base_inst.ITYPE_aux.
    repeat interp_state_step.
    (* Step 8: Execute ADDI - computes rs + sign_extend(imm) *)
    unfold RV32I_step.tick_pc.
    simpl.
    repeat interp_state_step.
    (* Step 9: Prove the final goals *)
    - (* ITree equivalence *)
      reflexivity.
    - split.
      + (* rd gets rs + sign_extend(imm) *)
        unfold gp_regs.
        setoid_rewrite vector.vlookup_insert.
        (* The result should match after simplification *)
        rewrite definitions.Z_to_bv_bv_unsigned.
        reflexivity.
      + split.
        * (* PC advances by 4 *)
          simpl.
          reflexivity.
        * split.
          -- (* Memory unchanged *)
             simpl.
             reflexivity.
          -- (* Other registers unchanged *)
             intros r Hneq.
             unfold gp_regs.
             setoid_rewrite vector.vlookup_insert_ne; [reflexivity | ].
             intros H.
             apply Hneq.
             exact (eq_sym H).
  Qed.


  (** SUB instruction: rd := rs1 - rs2 *)
  Lemma exec_sub_step : forall (st : state) rs1 rs2 rd,
    RV32I_interp.vec_interp.read_word (bv_to_Z (register.get_pc st)) st =
      Some (encode_rv32I (RTYPE _ rs1 rs2 rd SUB)) ->
    exists st',
      interp_state riscv_handler RV32I_step.try_step st ≈ Ret (st', false) /\
      register.get_gp rd st' = definitions.bv_sub (register.get_gp rs1 st) (register.get_gp rs2 st) /\
      register.get_pc st' = definitions.bv_add (register.get_pc st) (Z_to_bv 32 4) /\
      memory st' = memory st /\
      (forall r, r <> rd -> register.get_gp r st' = register.get_gp r st).
  Proof.
    intros st rs1 rs2 rd Hinstr.
    eexists.
    (* Step 1: Unfold try_step and run_hart_active *)
    unfold RV32I_step.try_step, RV32I_step.run_hart_active.
    split.
    repeat interp_state_step.
    (* Step 2: Unfold handler case analysis *)
    unfold processor_handler_VMemE, processor_handler_gen.
    unfold riscv_handler, case_, Case_sum1, case_sum1.
    simpl.
    repeat interp_state_step.
    (* Step 3: Unfold fetch *)
    unfold RV32I_step.fetch.
    repeat interp_state_step.
    unfold instr_fetch_handler.
    (* Step 4: Apply instruction hypothesis *)
    simpl in Hinstr.
    rewrite Hinstr.
    clear Hinstr.
    repeat interp_state_step.
    unfold processor_handler_VMemE, processor_handler_gen.
    simpl.
    repeat interp_state_step.
    (* Step 5: Decode the instruction *)
    unfold decoder.option_to_instr.
    simpl.
    simplify_bv_extract.
    simpl.
    rewrite !definitions.Z_to_bv_signed; simpl.
    (* Step 6: Decode RTYPE (SUB) *)
    unfold decoder.decode_rtype.
    simpl.
    simplify_bv_extract.
    simpl.
    rewrite !definitions.Z_to_bv_signed; simpl.
    (* Step 7: Handle register ID conversion *)
    setoid_rewrite (bv5_to_reg_id_Some _ (fin.fin_to_nat_lt rs1)).
    setoid_rewrite (nat_to_fin_eq rs1 (fin.fin_to_nat_lt rs1)).
    simpl.
    setoid_rewrite (bv5_to_reg_id_Some _ (fin.fin_to_nat_lt rs2)).
    setoid_rewrite (nat_to_fin_eq rs2 (fin.fin_to_nat_lt rs2)).
    simpl.
    setoid_rewrite (bv5_to_reg_id_Some _ (fin.fin_to_nat_lt rd)).
    setoid_rewrite (nat_to_fin_eq rd (fin.fin_to_nat_lt rd)).
    simpl.
    unfold RV32I_step.instr_mod.base_inst.RTYPE_aux.
    repeat interp_state_step.
    unfold RV32I_step.tick_pc.
    repeat interp_state_step.
    (* Step 9: Prove the final goals *)
    reflexivity.
    - (* ITree equivalence *)
      simpl.
      setoid_rewrite vector.vlookup_insert.
      split; [reflexivity|].
      split; [reflexivity|].
      split.
      + (* Memory unchanged *)
        reflexivity.
      + (* Other registers unchanged *)
        intros r Hneq.
        unfold gp_regs.
        setoid_rewrite vector.vlookup_insert_ne; [reflexivity | ].
        intro H.
        apply Hneq.
        exact (eq_sym H).
  Qed.

  (** AUIPC instruction: rd := PC + (imm << 12) *)
  Lemma exec_auipc_step : forall (st : state) imm rd,
    RV32I_interp.vec_interp.read_word (bv_to_Z (register.get_pc st)) st =
      Some (encode_rv32I (UTYPE _ imm rd AUIPC)) ->
    exists st',
      interp_state riscv_handler RV32I_step.try_step st ≈ Ret (st', false) /\
      register.get_gp rd st' = definitions.bv_add (register.get_pc st)
                                (definitions.bv_shiftl (definitions.bv_zero_extend 32 imm) (Z_to_bv 32 12)) /\
      register.get_pc st' = definitions.bv_add (register.get_pc st) (Z_to_bv 32 4) /\
      memory st' = memory st /\
      (forall r, r <> rd -> register.get_gp r st' = register.get_gp r st).
  Proof.
    intros st imm rd Hinstr.
    eexists.
    (* Step 1: Unfold try_step and run_hart_active *)
    unfold RV32I_step.try_step, RV32I_step.run_hart_active.
    split.
    repeat interp_state_step.
    (* Step 2: Unfold handler case analysis *)
    unfold processor_handler_VMemE, processor_handler_gen.
    unfold riscv_handler, case_, Case_sum1, case_sum1.
    simpl.
    repeat interp_state_step.
    (* Step 3: Unfold fetch *)
    unfold RV32I_step.fetch.
    repeat interp_state_step.
    unfold instr_fetch_handler.
    (* Step 4: Apply instruction hypothesis *)
    simpl in Hinstr.
    rewrite Hinstr.
    clear Hinstr.
    repeat interp_state_step.
    unfold processor_handler_VMemE, processor_handler_gen.
    simpl.
    repeat interp_state_step.
    (* Step 5: Decode the instruction *)
    unfold decoder.option_to_instr.
    simpl.
    simplify_bv_extract.
    simpl.
    rewrite !definitions.Z_to_bv_signed; simpl.
    (* Step 6: Decode UTYPE (AUIPC) - similar to LUI but different opcode *)
    unfold decoder.decode_utype.
    simpl.
    simplify_bv_extract.
    simpl.
    rewrite !definitions.Z_to_bv_signed; simpl.
    (* Step 7: Handle register ID conversion *)
    setoid_rewrite (bv5_to_reg_id_Some _ (fin.fin_to_nat_lt rd)).
    setoid_rewrite (nat_to_fin_eq rd (fin.fin_to_nat_lt rd)).
    simpl.
    repeat interp_state_step.
    (* Step 8: Execute AUIPC - computes PC + (imm << 12) *)
    unfold RV32I_step.tick_pc.
    simpl.
    repeat interp_state_step.
    (* Step 9: Prove the final goals *)
    - (* ITree equivalence *)
      reflexivity.
    - split.
      + (* rd gets PC + (imm << 12) *)
        unfold gp_regs.
        setoid_rewrite vector.vlookup_insert.
        (* Need to show bv_concat result equals bv_add PC (bv_shiftl ...) *)
        pose proof bv_concat_zero_eq_shiftl 20 12 imm.
        compute in H.
        (* The AUIPC adds PC to the shifted immediate *)
        (* After sign extension and simplification, this should match *)
        rewrite definitions.bv_sign_extend_idemp.
        f_equal.
        setoid_rewrite H.
        unfold RISCV32.XLEN.
        reflexivity.
      + split.
        * (* PC advances by 4 *)
          simpl.
          reflexivity.
        * split.
          -- (* Memory unchanged *)
             simpl.
             reflexivity.
          -- (* Other registers unchanged *)
             intros r Hneq.
             unfold gp_regs.
             setoid_rewrite vector.vlookup_insert_ne; [reflexivity |].
             intro H.
             apply Hneq.
             exact (eq_sym H).
  Qed.


  (** JALR instruction: rd := PC + 4; PC := (rs1 + sign_extend(imm)) & ~1 *)
  Lemma exec_jalr_step : forall (st : state) imm rs rd,
    RV32I_interp.vec_interp.read_word (bv_to_Z (register.get_pc st)) st =
      Some (encode_rv32I (JALRTYPE _ imm rs rd)) ->
    exists st',
      interp_state riscv_handler RV32I_step.try_step st ≈ Ret (st', false) /\
      register.get_gp rd st' = definitions.bv_add (register.get_pc st) (Z_to_bv 32 4) /\
      register.get_pc st' = definitions.bv_and
                              (definitions.bv_add (register.get_gp rs st) (definitions.bv_sign_extend 32 imm))
                              (definitions.bv_not (Z_to_bv 32 1)) /\
      memory st' = memory st /\
      (forall r, r <> rd -> register.get_gp r st' = register.get_gp r st).
  Proof.
    intros st imm rs rd Hinstr.
    eexists.
    (* Step 1: Unfold try_step and run_hart_active *)
    unfold RV32I_step.try_step, RV32I_step.run_hart_active.
    split.
    repeat interp_state_step.
    (* Step 2: Unfold handler case analysis *)
    unfold riscv_handler, case_, Case_sum1, case_sum1.
    unfold processor_handler_VMemE, processor_handler_gen.
    simpl.
    repeat interp_state_step.
    (* Step 3: Unfold fetch *)
    unfold RV32I_step.fetch.
    repeat interp_state_step.
    unfold instr_fetch_handler.
    (* Step 4: Apply instruction hypothesis *)
    simpl in Hinstr.
    rewrite Hinstr.
    clear Hinstr.
    repeat interp_state_step.
    (* Step 5: Decode the instruction *)
    unfold decoder.option_to_instr.
    simpl.
    simplify_bv_extract.
    simpl.
    rewrite !definitions.Z_to_bv_signed; simpl.
    (* Step 6: Decode JALRTYPE *)
    unfold decoder.decode_jalr.
    simpl.
    simplify_bv_extract.
    simpl.
    rewrite !definitions.Z_to_bv_signed; simpl.
    (* Step 7: Handle register ID conversion *)
    setoid_rewrite (bv5_to_reg_id_Some _ (fin.fin_to_nat_lt rs)).
    setoid_rewrite (nat_to_fin_eq rs (fin.fin_to_nat_lt rs)).
    simpl.
    setoid_rewrite (bv5_to_reg_id_Some _ (fin.fin_to_nat_lt rd)).
    setoid_rewrite (nat_to_fin_eq rd (fin.fin_to_nat_lt rd)).
    simpl.
    repeat interp_state_step.
    (* Step 8: Execute JALR
       - rd := PC + 4 (return address)
       - PC := (rs + sign_extend(imm)) & ~1 (jump target with LSB cleared) *)
    unfold RV32I_step.instr_mod.base_inst.exec_JALROP.
    repeat interp_state_step.
    unfold RV32I_step.tick_pc.
    unfold RV32I_step.instr_mod.base_inst.jump_to.
    repeat interp_state_step.
    (* Step 9: Prove the final goals *)
    reflexivity.
    - (* ITree equivalence *)
      (* Symbolic execution through the remaining binds *)
      simpl.
      split.
      + setoid_rewrite vector.vlookup_insert; reflexivity.
      + split.
        * rewrite definitions.Z_to_bv_bv_unsigned.
          reflexivity.
        * split.
          -- (* Memory unchanged *)
             reflexivity.
          -- (* Other registers unchanged *)
             intros r Hneq.
             unfold gp_regs.
             setoid_rewrite vector.vlookup_insert_ne; [reflexivity | ].
             intro H; apply Hneq; exact (eq_sym H).
  Qed.

End Definitions.

End MacroFusion.
