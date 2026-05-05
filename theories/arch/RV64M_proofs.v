(** RV64M Symbolic Correctness Proofs

    This module provides symbolic correctness proofs for the RV64M extension
    (integer multiplication and division instructions).
    Includes both MTYPE (64-bit) and MTYPEW (32-bit word) operations.
    These proofs hold for all input values using interp_state lemmas.
*)

Require Import RiscVITree.arch.
Require Import RiscVITree.arch.RV64I.
Require Import RiscVITree.instruction.
Require Import RiscVITree.extensions.M.base_insts.
Require Import RiscVITree.data.
Require Import RiscVITree.data.stdpp_impl.
Require Import RiscVITree.register.
Require Import RiscVITree.events.
Require Import RiscVITree.interpreter.
Require Import RiscVITree.step.
Require Import stdpp.fin.
Require stdpp.bitvector.definitions.
From Stdlib Require Import NArith.NArith ZArith.

From ITree Require Import
     ITree
     Events.State
     Events.StateFacts
     Eq.Eqit
     Basics.Monad
     Basics.Category
     Basics.Basics
     Core.ITreeDefinition.

From RiscVITree.vmem Require Import VMConfig.

Import CatNotations.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Local Open Scope itree_scope.

Import RV64I_interp.state_mod.
Import RV64I_interp.events.
Import RV64I_step.instr_mod.m_inst.

(** Combined event handler - same as RV64I_proofs *)
Definition combined_handler : (ProcessorE +' VMemE) ~> Monads.stateT state (itree void1) :=
  case_ RV64I_interp.processor_event_handler (@RV64I_interp.combined_vmem_handler Sv39 Sv39Config).

(** Proof automation for stepping through interp_state *)

Ltac interp_trigger_init :=
  rewrite interp_state_bind, interp_state_trigger;
  unfold combined_handler, case_, Case_sum1, Cat_IFun; simpl.

Ltac interp_trigger :=
  rewrite interp_state_bind, interp_state_trigger; simpl.

Ltac interp_Ret_bind :=
  rewrite Eqit.bind_ret_l; simpl.

Ltac interp_finish :=
  rewrite interp_state_ret; reflexivity.

(* ================================================================== *)
(** * M-Type Multiply/Divide Instructions (64-bit) *)
(* ================================================================== *)

Section MTYPE_Proofs.
  Existing Instance StdppBV.

  Lemma exec_MTYPE_correct :
    forall (s : state) (rs1 rs2 rd : regidx) (op : mtype_op_type),
      Nat.eqb (fin_to_nat rs1) 0 = false ->
      Nat.eqb (fin_to_nat rs2) 0 = false ->
      Nat.eqb (fin_to_nat rd) 0 = false ->
      let x_rs1 := get_gp rs1 s in
      let x_rs2 := get_gp rs2 s in
      let result := match op with
        | MUL => bv_mul x_rs1 x_rs2
        | MULH => mulh_signed x_rs1 x_rs2
        | MULHSU => mulhsu_signed_unsigned x_rs1 x_rs2
        | MULHU => mulhu_unsigned x_rs1 x_rs2
        | DIV =>
            if is_zero x_rs2 then Z_to_bv 64%N (-1)
            else if is_signed_div_overflow x_rs1 x_rs2 then x_rs1
            else bv_quots x_rs1 x_rs2
        | DIVU =>
            if is_zero x_rs2 then Z_to_bv 64%N (-1)
            else bv_divu x_rs1 x_rs2
        | REM =>
            if is_zero x_rs2 then x_rs1
            else if is_signed_div_overflow x_rs1 x_rs2 then Z_to_bv 64%N 0
            else bv_rems x_rs1 x_rs2
        | REMU =>
            if is_zero x_rs2 then x_rs1
            else bv_modu x_rs1 x_rs2
        end in
      interp_state combined_handler (exec_MTYPE rs1 rs2 rd op) s ≈
        Ret (set_gp rd result s, Retire_Success).
  Proof.
    intros s rs1 rs2 rd op Hrs1 Hrs2 Hrd.
    destruct op; unfold exec_MTYPE; simpl;
    interp_trigger_init; rewrite Hrs1; simpl; interp_Ret_bind;
    interp_trigger; rewrite Hrs2; simpl; interp_Ret_bind;
    interp_trigger; rewrite Hrd; simpl; interp_Ret_bind;
    interp_finish.
  Qed.

End MTYPE_Proofs.

(* ================================================================== *)
(** * M-Type Word Multiply/Divide Instructions (RV64M-specific) *)
(* ================================================================== *)

Section MTYPEW_Proofs.
  Existing Instance StdppBV.

  Lemma exec_MTYPEW_correct :
    forall (s : state) (rs1 rs2 rd : regidx) (op : mtypew_op_type),
      Nat.eqb (fin_to_nat rs1) 0 = false ->
      Nat.eqb (fin_to_nat rs2) 0 = false ->
      Nat.eqb (fin_to_nat rd) 0 = false ->
      let x_rs1 := get_gp rs1 s in
      let x_rs2 := get_gp rs2 s in
      let x_rs1_32 := bv_extract 0 32%N x_rs1 in
      let x_rs2_32 := bv_extract 0 32%N x_rs2 in
      let result_32 := match op with
        | MULW => bv_mul x_rs1_32 x_rs2_32
        | DIVW =>
            if is_zero_32 x_rs2_32 then Z_to_bv 32%N (-1)
            else if is_signed_div_overflow_32 x_rs1_32 x_rs2_32 then x_rs1_32
            else bv_quots x_rs1_32 x_rs2_32
        | DIVUW =>
            if is_zero_32 x_rs2_32 then Z_to_bv 32%N (-1)
            else bv_divu x_rs1_32 x_rs2_32
        | REMW =>
            if is_zero_32 x_rs2_32 then x_rs1_32
            else if is_signed_div_overflow_32 x_rs1_32 x_rs2_32 then Z_to_bv 32%N 0
            else bv_rems x_rs1_32 x_rs2_32
        | REMUW =>
            if is_zero_32 x_rs2_32 then x_rs1_32
            else bv_modu x_rs1_32 x_rs2_32
        end in
      interp_state combined_handler (exec_MTYPEW rs1 rs2 rd op) s ≈
        Ret (set_gp rd (sign_extend 64%N result_32) s, Retire_Success).
  Proof.
    intros s rs1 rs2 rd op Hrs1 Hrs2 Hrd.
    destruct op; unfold exec_MTYPEW; simpl;
    interp_trigger_init; rewrite Hrs1; simpl; interp_Ret_bind;
    interp_trigger; rewrite Hrs2; simpl; interp_Ret_bind;
    interp_trigger; rewrite Hrd; simpl; interp_Ret_bind;
    interp_finish.
  Qed.

End MTYPEW_Proofs.
