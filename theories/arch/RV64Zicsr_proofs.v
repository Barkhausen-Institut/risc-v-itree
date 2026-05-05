(** RV64 Zicsr Symbolic Correctness Proofs

    This module provides symbolic correctness proofs for the Zicsr extension
    (CSR instructions) on RV64. Each proof covers the successful case where
    privilege checks pass and the CSR is writable.
*)

Require Import RiscVITree.arch.
Require Import RiscVITree.arch.RV64I.
Require Import RiscVITree.instruction.
Require Import RiscVITree.extensions.Zicsr.base_insts.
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
Import RV64I_step.instr_mod.zicsr_inst.

(** Import vec_interp to bring check_csr_privilege, read_csr, write_csr into scope *)
Import RV64I_interp.vec_interp.

(** Combined event handler *)
Definition combined_handler : (ProcessorE +' VMemE) ~> Monads.stateT state (itree void1) :=
  case_ RV64I_interp.processor_event_handler (@RV64I_interp.combined_vmem_handler Sv39 Sv39Config).

(** Proof automation *)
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
(** * CSRRW: Atomic Read/Write CSR *)
(* ================================================================== *)

Section CSRRW_Proofs.
  Existing Instance StdppBV.

  Lemma exec_CSRRW_correct :
    forall (s : state) (csr : bv 12%N) (rs1 rd : regidx),
      Nat.eqb (fin_to_nat rs1) 0 = false ->
      Nat.eqb (fin_to_nat rd) 0 = false ->
      let csr_z := bv_to_Z csr in
      check_csr_privilege csr_z s = true ->
      csr_is_readonly csr_z = false ->
      interp_state combined_handler (exec_CSRRW csr rs1 rd) s ≈
        Ret (set_gp rd (read_csr csr_z s) (write_csr csr_z (get_gp rs1 s) s),
             Retire_Success).
  Proof.
    intros s csr rs1 rd Hrs1 Hrd csr_z Hpriv Hreadonly.
    unfold exec_CSRRW.
    Opaque check_csr_privilege csr_is_readonly read_csr write_csr.
    (* RegRead rs1 *)
    interp_trigger_init; rewrite Hrs1; simpl; interp_Ret_bind.
    (* if rd≠0 *)
    rewrite Hrd; simpl.
    (* CSRRead csr *)
    interp_trigger.
    unfold csr_z in Hpriv; simpl in Hpriv; rewrite Hpriv; simpl.
    interp_Ret_bind; simpl.
    (* CSRWrite csr src *)
    interp_trigger.
    unfold csr_z in Hpriv, Hreadonly; simpl in Hpriv, Hreadonly; rewrite Hpriv, Hreadonly; simpl.
    interp_Ret_bind; simpl.
    (* RegWrite rd *)
    interp_trigger; rewrite Hrd; simpl; interp_Ret_bind.
    (* ret Retire_Success *)
    interp_finish.
  Qed.

End CSRRW_Proofs.

(* ================================================================== *)
(** * CSRRS: Atomic Read and Set Bits *)
(* ================================================================== *)

Section CSRRS_Proofs.
  Existing Instance StdppBV.

  Lemma exec_CSRRS_correct :
    forall (s : state) (csr : bv 12%N) (rs1 rd : regidx),
      Nat.eqb (fin_to_nat rs1) 0 = false ->
      Nat.eqb (fin_to_nat rd) 0 = false ->
      let csr_z := bv_to_Z csr in
      check_csr_privilege csr_z s = true ->
      csr_is_readonly csr_z = false ->
      interp_state combined_handler (exec_CSRRS csr rs1 rd) s ≈
        Ret (set_gp rd (read_csr csr_z s)
               (write_csr csr_z (bv_or (read_csr csr_z s) (get_gp rs1 s)) s),
             Retire_Success).
  Proof.
    intros s csr rs1 rd Hrs1 Hrd csr_z Hpriv Hreadonly.
    unfold exec_CSRRS.
    Opaque check_csr_privilege csr_is_readonly read_csr write_csr.
    (* CSRRead csr *)
    interp_trigger_init.
    unfold csr_z in Hpriv; simpl in Hpriv; rewrite Hpriv; simpl.
    interp_Ret_bind; simpl.
    (* if rs1≠0 *)
    rewrite Hrs1; simpl.
    (* RegRead rs1 *)
    interp_trigger; rewrite Hrs1; simpl; interp_Ret_bind.
    (* CSRWrite csr new_val *)
    interp_trigger.
    unfold csr_z in Hreadonly; simpl in Hreadonly; rewrite Hpriv, Hreadonly; simpl.
    interp_Ret_bind; simpl.
    (* RegWrite rd *)
    interp_trigger; rewrite Hrd; simpl; interp_Ret_bind.
    (* ret Retire_Success *)
    interp_finish.
  Qed.

End CSRRS_Proofs.

(* ================================================================== *)
(** * CSRRC: Atomic Read and Clear Bits *)
(* ================================================================== *)

Section CSRRC_Proofs.
  Existing Instance StdppBV.

  Lemma exec_CSRRC_correct :
    forall (s : state) (csr : bv 12%N) (rs1 rd : regidx),
      Nat.eqb (fin_to_nat rs1) 0 = false ->
      Nat.eqb (fin_to_nat rd) 0 = false ->
      let csr_z := bv_to_Z csr in
      check_csr_privilege csr_z s = true ->
      csr_is_readonly csr_z = false ->
      interp_state combined_handler (exec_CSRRC csr rs1 rd) s ≈
        Ret (set_gp rd (read_csr csr_z s)
               (write_csr csr_z (bv_and (read_csr csr_z s) (bv_not (get_gp rs1 s))) s),
             Retire_Success).
  Proof.
    intros s csr rs1 rd Hrs1 Hrd csr_z Hpriv Hreadonly.
    unfold exec_CSRRC.
    Opaque check_csr_privilege csr_is_readonly read_csr write_csr.
    (* CSRRead csr *)
    interp_trigger_init.
    unfold csr_z in Hpriv; simpl in Hpriv; rewrite Hpriv; simpl.
    interp_Ret_bind; simpl.
    (* if rs1≠0 *)
    rewrite Hrs1; simpl.
    (* RegRead rs1 *)
    interp_trigger; rewrite Hrs1; simpl; interp_Ret_bind.
    (* CSRWrite csr new_val *)
    interp_trigger.
    unfold csr_z in Hreadonly; simpl in Hreadonly; rewrite Hpriv, Hreadonly; simpl.
    interp_Ret_bind; simpl.
    (* RegWrite rd *)
    interp_trigger; rewrite Hrd; simpl; interp_Ret_bind.
    (* ret Retire_Success *)
    interp_finish.
  Qed.

End CSRRC_Proofs.

(* ================================================================== *)
(** * CSRRWI: Atomic Read/Write CSR Immediate *)
(* ================================================================== *)

Section CSRRWI_Proofs.
  Existing Instance StdppBV.

  Lemma exec_CSRRWI_correct :
    forall (s : state) (csr : bv 12%N) (uimm : bv 5%N) (rd : regidx),
      Nat.eqb (fin_to_nat rd) 0 = false ->
      let csr_z := bv_to_Z csr in
      check_csr_privilege csr_z s = true ->
      csr_is_readonly csr_z = false ->
      interp_state combined_handler (exec_CSRRWI csr uimm rd) s ≈
        Ret (set_gp rd (read_csr csr_z s)
               (write_csr csr_z (zero_extend 64%N uimm) s),
             Retire_Success).
  Proof.
    intros s csr uimm rd Hrd csr_z Hpriv Hreadonly.
    unfold exec_CSRRWI.
    Opaque check_csr_privilege csr_is_readonly read_csr write_csr.
    (* if rd≠0 *)
    rewrite Hrd; simpl.
    (* CSRRead csr *)
    interp_trigger_init.
    unfold csr_z in Hpriv; simpl in Hpriv; rewrite Hpriv; simpl.
    interp_Ret_bind; simpl.
    (* CSRWrite csr src *)
    interp_trigger.
    unfold csr_z in Hreadonly; simpl in Hreadonly; rewrite Hpriv, Hreadonly; simpl.
    interp_Ret_bind; simpl.
    (* RegWrite rd *)
    interp_trigger; rewrite Hrd; simpl; interp_Ret_bind.
    (* ret Retire_Success *)
    interp_finish.
  Qed.

End CSRRWI_Proofs.

(* ================================================================== *)
(** * CSRRSI: Atomic Read and Set Bits Immediate *)
(* ================================================================== *)

Section CSRRSI_Proofs.
  Existing Instance StdppBV.

  Lemma exec_CSRRSI_correct :
    forall (s : state) (csr : bv 12%N) (uimm : bv 5%N) (rd : regidx),
      Nat.eqb (fin_to_nat rd) 0 = false ->
      let csr_z := bv_to_Z csr in
      check_csr_privilege csr_z s = true ->
      csr_is_readonly csr_z = false ->
      interp_state combined_handler (exec_CSRRSI csr uimm rd) s ≈
        Ret (set_gp rd (read_csr csr_z s)
               (write_csr csr_z (bv_or (read_csr csr_z s) (zero_extend 64%N uimm)) s),
             Retire_Success).
  Proof.
    intros s csr uimm rd Hrd csr_z Hpriv Hreadonly.
    unfold exec_CSRRSI.
    Opaque check_csr_privilege csr_is_readonly read_csr write_csr.
    (* CSRRead csr *)
    interp_trigger_init.
    unfold csr_z in Hpriv; simpl in Hpriv; rewrite Hpriv; simpl.
    interp_Ret_bind; simpl.
    (* CSRWrite csr new_val *)
    interp_trigger.
    unfold csr_z in Hreadonly; simpl in Hreadonly; rewrite Hpriv, Hreadonly; simpl.
    interp_Ret_bind; simpl.
    (* RegWrite rd *)
    interp_trigger; rewrite Hrd; simpl; interp_Ret_bind.
    (* ret Retire_Success *)
    interp_finish.
  Qed.

End CSRRSI_Proofs.

(* ================================================================== *)
(** * CSRRCI: Atomic Read and Clear Bits Immediate *)
(* ================================================================== *)

Section CSRRCI_Proofs.
  Existing Instance StdppBV.

  Lemma exec_CSRRCI_correct :
    forall (s : state) (csr : bv 12%N) (uimm : bv 5%N) (rd : regidx),
      Nat.eqb (fin_to_nat rd) 0 = false ->
      let csr_z := bv_to_Z csr in
      check_csr_privilege csr_z s = true ->
      csr_is_readonly csr_z = false ->
      interp_state combined_handler (exec_CSRRCI csr uimm rd) s ≈
        Ret (set_gp rd (read_csr csr_z s)
               (write_csr csr_z (bv_and (read_csr csr_z s)
                                        (bv_not (zero_extend 64%N uimm))) s),
             Retire_Success).
  Proof.
    intros s csr uimm rd Hrd csr_z Hpriv Hreadonly.
    unfold exec_CSRRCI.
    Opaque check_csr_privilege csr_is_readonly read_csr write_csr.
    (* CSRRead csr *)
    interp_trigger_init.
    unfold csr_z in Hpriv; simpl in Hpriv; rewrite Hpriv; simpl.
    interp_Ret_bind; simpl.
    (* CSRWrite csr new_val *)
    interp_trigger.
    unfold csr_z in Hreadonly; simpl in Hreadonly; rewrite Hpriv, Hreadonly; simpl.
    interp_Ret_bind; simpl.
    (* RegWrite rd *)
    interp_trigger; rewrite Hrd; simpl; interp_Ret_bind.
    (* ret Retire_Success *)
    interp_finish.
  Qed.

End CSRRCI_Proofs.
