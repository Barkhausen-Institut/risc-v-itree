(** RV64A Symbolic Correctness Proofs

    Proofs for the A extension (atomic instructions) on RV64.
    Covers LR.W, SC.W (success/failure), and AMO.W in bare mode.
    In Sv39 bare mode, the physical address is the lower 39 bits of the
    effective address (vaddr_width=39 ≠ XLEN=64).
*)

Require Import RiscVITree.arch.
Require Import RiscVITree.arch.RV64I.
Require Import RiscVITree.instruction.
Require Import RiscVITree.extensions.A.base_insts.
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
From RiscVITree.vmem Require Import Translation SATP Address.

Import CatNotations.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Local Open Scope itree_scope.

Import RV64I_interp.state_mod.
Import RV64I_interp.events.
Import RV64I_step.instr_mod.a_inst.
Import RV64I_interp.vec_interp.

(** Reuse bare mode helpers from I proofs *)
Require RiscVITree.arch.RV64I_proofs.

Definition combined_handler : (ProcessorE +' VMemE) ~> Monads.stateT state (itree void1) :=
  case_ RV64I_interp.processor_event_handler (@RV64I_interp.combined_vmem_handler Sv39 Sv39Config).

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
(** * Utility Lemmas *)
(* ================================================================== *)

Section Utilities.
  Existing Instance StdppBV.

  Lemma read_word_set_reservation : forall addr addr' width s,
    read_word addr (set_reservation addr' width s) = read_word addr s.
  Proof.
    intros. unfold read_word.
    unfold get_mem_byte, set_reservation. simpl. reflexivity.
  Qed.

End Utilities.

(* ================================================================== *)
(** * LR.W Helper: VMemRead with res=true *)
(* ================================================================== *)

Section LR_Helper.
  Existing Instance StdppBV.

  Lemma combined_vmem_read_bare_word_lr :
    forall (s : state) (vaddr offset : bv 64%N) (mem_data : bv 32%N),
      satp s = Z_to_bv 64%N 0 ->
      let addr_z := bv_to_Z (bv_extract 0 39%N (bv_add vaddr offset)) in
      RV64I_interp.vec_interp.is_aligned addr_z Word = true ->
      RV64I_interp.vec_interp.read_word addr_z s = Some mem_data ->
      @RV64I_interp.combined_vmem_handler Sv39 Sv39Config _
        (VMemRead vaddr offset Word true) s
      ≈ Ret (set_reservation addr_z Word s, Ok (zero_extend 64%N mem_data)).
  Proof.
    intros s vaddr offset mem_data Hsatp addr_z Halign Hmem.
    unfold RV64I_interp.combined_vmem_handler,
           RV64I_interp.vmem_event_handler.

    (* === VMEMADDR LAYER === *)
    setoid_rewrite interp_state_bind.
    setoid_rewrite interp_state_trigger.

    unfold RV64I_interp.vmemaddr_event_handler,
           translate,
           RV64I_interp.satp_bv_to_mode_size,
           RV64I_interp.addr_bv_to_vaddr_size,
           get_satp.
    cbn [satp_reg_size vaddr_width paddr_width].
    rewrite Hsatp.

    match goal with
    | |- context [extract_satp_mode ?s] =>
        let H := fresh "Hbare" in
        assert (H : extract_satp_mode s = Bare) by (vm_compute; reflexivity);
        rewrite H; clear H
    end.

    simpl subevent.
    cbv beta iota zeta.
    setoid_rewrite Eqit.bind_ret_l.
    cbv beta iota zeta.
    setoid_rewrite interp_state_ret.
    cbv beta iota zeta.

    (* === PMEM LAYER === *)
    rewrite interp_state_bind.
    rewrite interp_state_bind.
    rewrite interp_state_trigger.

    unfold RV64I_interp.vec_interp.pmem_event_handler.
    cbv beta iota zeta.
    (* res=true: if true then set_reservation... reduced by cbv iota *)
    Opaque RV64I_interp.vec_interp.is_aligned.
    Opaque set_reservation.
    simpl.
    rewrite RV64I_proofs.bare_paddr_bv_to_Z.
    unfold addr_z in Halign.
    setoid_rewrite Halign.
    simpl.
    cbv beta iota zeta.
    rewrite read_word_set_reservation.
    unfold addr_z in Hmem.
    setoid_rewrite Hmem.
    cbv beta iota zeta.
    simpl.
    unfold ret, Monad_itree.
    cbv beta.

    rewrite Eqit.bind_ret_l.
    cbv beta iota zeta.
    setoid_rewrite interp_state_ret.
    rewrite Eqit.bind_ret_l.
    simpl.
    rewrite Eqit.map_ret.
    cbv beta iota zeta.
    reflexivity.
  Qed.

End LR_Helper.

(* ================================================================== *)
(** * SC.W Helpers: VMemWrite with res=true *)
(* ================================================================== *)

Section SC_Helpers.
  Existing Instance StdppBV.

  (** SC success: reservation matches, write succeeds *)
  Lemma combined_vmem_write_bare_word_sc_success :
    forall (s : state) (vaddr offset data : bv 64%N),
      satp s = Z_to_bv 64%N 0 ->
      let addr_z := bv_to_Z (bv_extract 0 39%N (bv_add vaddr offset)) in
      RV64I_interp.vec_interp.is_aligned addr_z Word = true ->
      check_reservation addr_z Word s = true ->
      @RV64I_interp.combined_vmem_handler Sv39 Sv39Config _
        (VMemWrite vaddr offset Word data true) s
      ≈ Ret (RV64I_interp.vec_interp.write_word addr_z
               (bv_extract 0 32%N (bv_extract 0 (width_to_bits Word) data))
               (clear_reservation s),
             Ok tt).
  Proof.
    intros s vaddr offset data Hsatp addr_z Halign Hres.
    unfold RV64I_interp.combined_vmem_handler,
           RV64I_interp.vmem_event_handler.
    cbv beta iota zeta.

    (* === VMEMADDR LAYER === *)
    setoid_rewrite interp_state_bind.
    setoid_rewrite interp_state_trigger.

    unfold RV64I_interp.vmemaddr_event_handler,
           translate,
           RV64I_interp.satp_bv_to_mode_size,
           RV64I_interp.addr_bv_to_vaddr_size,
           get_satp.
    cbn [satp_reg_size vaddr_width paddr_width width_to_bits width_to_bytes].
    rewrite Hsatp.

    match goal with
    | |- context [extract_satp_mode ?s] =>
        let H := fresh "Hbare" in
        assert (H : extract_satp_mode s = Bare) by (vm_compute; reflexivity);
        rewrite H; clear H
    end.

    simpl.
    setoid_rewrite Eqit.bind_ret_l; simpl.
    setoid_rewrite interp_state_ret; simpl.

    (* === PMEM LAYER === *)
    rewrite interp_state_bind.
    rewrite interp_state_bind.
    rewrite interp_state_trigger.

    unfold RV64I_interp.vec_interp.pmem_event_handler.
    simpl subevent.
    cbv beta iota zeta.
    (* res=true: enters reservation check branch *)
    Opaque RV64I_interp.vec_interp.is_aligned.
    Opaque check_reservation.
    Opaque clear_reservation.
    simpl.
    rewrite RV64I_proofs.bare_paddr_bv_to_Z.
    (* Rewrite check_reservation hypothesis *)
    unfold addr_z in Hres; simpl in Hres.
    unfold bv_to_Z at 1.
    simpl.
    setoid_rewrite Hres; simpl.
    (* Rewrite is_aligned hypothesis *)
    unfold addr_z in Halign; simpl in Halign; setoid_rewrite Halign.
    cbv beta iota zeta.
    simpl.

    rewrite Eqit.bind_ret_l; simpl.
    rewrite interp_state_ret.
    rewrite Eqit.bind_ret_l; simpl.
    rewrite interp_state_ret.
    rewrite Eqit.map_ret; simpl.
    reflexivity.
  Qed.

  (** SC failure: reservation doesn't match *)
  Lemma combined_vmem_write_bare_word_sc_failure :
    forall (s : state) (vaddr offset data : bv 64%N),
      satp s = Z_to_bv 64%N 0 ->
      let addr_z := bv_to_Z (bv_extract 0 39%N (bv_add vaddr offset)) in
      check_reservation addr_z Word s = false ->
      @RV64I_interp.combined_vmem_handler Sv39 Sv39Config _
        (VMemWrite vaddr offset Word data true) s
      ≈ Ret (clear_reservation s, Err Illegal_Instruction).
  Proof.
    intros s vaddr offset data Hsatp addr_z Hres.
    unfold RV64I_interp.combined_vmem_handler,
           RV64I_interp.vmem_event_handler.
    cbv beta iota zeta.

    (* === VMEMADDR LAYER === *)
    setoid_rewrite interp_state_bind.
    setoid_rewrite interp_state_trigger.

    unfold RV64I_interp.vmemaddr_event_handler,
           translate,
           RV64I_interp.satp_bv_to_mode_size,
           RV64I_interp.addr_bv_to_vaddr_size,
           get_satp.
    cbn [satp_reg_size vaddr_width paddr_width width_to_bits width_to_bytes].
    rewrite Hsatp.

    match goal with
    | |- context [extract_satp_mode ?s] =>
        let H := fresh "Hbare" in
        assert (H : extract_satp_mode s = Bare) by (vm_compute; reflexivity);
        rewrite H; clear H
    end.

    simpl.
    setoid_rewrite Eqit.bind_ret_l; simpl.
    setoid_rewrite interp_state_ret; simpl.

    (* === PMEM LAYER === *)
    rewrite interp_state_bind.
    rewrite interp_state_bind.
    rewrite interp_state_trigger.

    unfold RV64I_interp.vec_interp.pmem_event_handler.
    simpl subevent.
    cbv beta iota zeta.
    Opaque check_reservation.
    Opaque clear_reservation.
    simpl.
    rewrite RV64I_proofs.bare_paddr_bv_to_Z.
    unfold addr_z in Hres; simpl in Hres.
    unfold bv_to_Z; simpl.
    setoid_rewrite Hres; simpl.

    rewrite Eqit.bind_ret_l; simpl.
    rewrite interp_state_ret.
    rewrite Eqit.bind_ret_l; simpl.
    rewrite interp_state_ret.
    rewrite Eqit.map_ret; simpl.
    reflexivity.
  Qed.

End SC_Helpers.

(* ================================================================== *)
(** * LR.W Correctness *)
(* ================================================================== *)

Section LR_Proofs.
  Existing Instance StdppBV.

  Lemma exec_LR_Word_correct :
    forall (s : state) (rs1 rd : regidx) (aq rl : bool) (mem_data : bv 32%N),
      Nat.eqb (fin_to_nat rs1) 0 = false ->
      Nat.eqb (fin_to_nat rd) 0 = false ->
      satp s = Z_to_bv 64%N 0 ->
      let addr_z := bv_to_Z (bv_extract 0 39%N (bv_add (get_gp rs1 s) zero_offset)) in
      RV64I_interp.vec_interp.is_aligned addr_z Word = true ->
      RV64I_interp.vec_interp.read_word addr_z s = Some mem_data ->
      interp_state combined_handler (exec_LR rs1 rd Word aq rl) s ≈
        Ret (set_gp rd (sign_extend_load Word (zero_extend 64%N mem_data))
               (set_reservation addr_z Word s),
             Retire_Success).
  Proof.
    intros s rs1 rd aq rl mem_data Hrs1 Hrd Hsatp addr_z Halign Hmem.
    unfold exec_LR.
    (* RegRead rs1 *)
    interp_trigger_init; rewrite Hrs1; simpl; interp_Ret_bind.
    (* VMemRead with res=true *)
    rewrite interp_state_bind, interp_state_trigger.
    unfold combined_handler, case_, Case_sum1, Cat_IFun.
    cbn -[RV64I_interp.combined_vmem_handler].
    rewrite (combined_vmem_read_bare_word_lr s (get_gp rs1 s)
               zero_offset mem_data Hsatp Halign Hmem).
    rewrite Eqit.bind_ret_l; simpl.
    (* match Ok, RegWrite rd *)
    interp_trigger; rewrite Hrd; simpl; interp_Ret_bind.
    (* ret Retire_Success *)
    interp_finish.
  Qed.

End LR_Proofs.

(* ================================================================== *)
(** * SC.W Correctness *)
(* ================================================================== *)

Section SC_Proofs.
  Existing Instance StdppBV.

  (** SC.W success: reservation matches, write 0 to rd *)
  Lemma exec_SC_Word_correct_success :
    forall (s : state) (rs1 rs2 rd : regidx) (aq rl : bool),
      Nat.eqb (fin_to_nat rs1) 0 = false ->
      Nat.eqb (fin_to_nat rs2) 0 = false ->
      Nat.eqb (fin_to_nat rd) 0 = false ->
      satp s = Z_to_bv 64%N 0 ->
      let addr_z := bv_to_Z (bv_extract 0 39%N (bv_add (get_gp rs1 s) zero_offset)) in
      RV64I_interp.vec_interp.is_aligned addr_z Word = true ->
      check_reservation addr_z Word s = true ->
      interp_state combined_handler (exec_SC rs1 rs2 rd Word aq rl) s ≈
        Ret (set_gp rd (Z_to_bv 64%N 0)
               (RV64I_interp.vec_interp.write_word addr_z
                  (bv_extract 0 32%N (bv_extract 0 (width_to_bits Word) (get_gp rs2 s)))
                  (clear_reservation s)),
             Retire_Success).
  Proof.
    intros s rs1 rs2 rd aq rl Hrs1 Hrs2 Hrd Hsatp addr_z Halign Hres.
    unfold exec_SC.
    (* RegRead rs1 *)
    interp_trigger_init; rewrite Hrs1; simpl; interp_Ret_bind.
    (* RegRead rs2 *)
    interp_trigger; rewrite Hrs2; simpl; interp_Ret_bind.
    (* VMemWrite with res=true *)
    rewrite interp_state_bind, interp_state_trigger.
    unfold combined_handler, case_, Case_sum1, Cat_IFun.
    unfold subevent, resum, ReSum_inr, ReSum_id, Id_IFun, id_.
    cbv beta iota zeta.
    pose proof (combined_vmem_write_bare_word_sc_success s (get_gp rs1 s)
                  zero_offset (get_gp rs2 s) Hsatp Halign Hres) as Hcombined.
    simpl in Hcombined.
    rewrite Hcombined.
    rewrite Eqit.bind_ret_l; simpl.
    (* match Ok, RegWrite rd 0 *)
    interp_trigger; rewrite Hrd; simpl; interp_Ret_bind.
    (* ret Retire_Success *)
    interp_finish.
  Qed.

  (** SC.W failure: reservation doesn't match, write 1 to rd *)
  Lemma exec_SC_Word_correct_failure :
    forall (s : state) (rs1 rs2 rd : regidx) (aq rl : bool),
      Nat.eqb (fin_to_nat rs1) 0 = false ->
      Nat.eqb (fin_to_nat rs2) 0 = false ->
      Nat.eqb (fin_to_nat rd) 0 = false ->
      satp s = Z_to_bv 64%N 0 ->
      let addr_z := bv_to_Z (bv_extract 0 39%N (bv_add (get_gp rs1 s) zero_offset)) in
      check_reservation addr_z Word s = false ->
      interp_state combined_handler (exec_SC rs1 rs2 rd Word aq rl) s ≈
        Ret (set_gp rd (Z_to_bv 64%N 1) (clear_reservation s),
             Retire_Success).
  Proof.
    intros s rs1 rs2 rd aq rl Hrs1 Hrs2 Hrd Hsatp addr_z Hres.
    unfold exec_SC.
    (* RegRead rs1 *)
    interp_trigger_init; rewrite Hrs1; simpl; interp_Ret_bind.
    (* RegRead rs2 *)
    interp_trigger; rewrite Hrs2; simpl; interp_Ret_bind.
    (* VMemWrite with res=true, failure *)
    rewrite interp_state_bind, interp_state_trigger.
    unfold combined_handler, case_, Case_sum1, Cat_IFun.
    unfold subevent, resum, ReSum_inr, ReSum_id, Id_IFun, id_.
    cbv beta iota zeta.
    pose proof (combined_vmem_write_bare_word_sc_failure s (get_gp rs1 s)
                  zero_offset (get_gp rs2 s) Hsatp Hres) as Hcombined.
    simpl in Hcombined.
    rewrite Hcombined.
    rewrite Eqit.bind_ret_l; simpl.
    (* match Err, RegWrite rd 1 *)
    interp_trigger; rewrite Hrd; simpl; interp_Ret_bind.
    (* ret Retire_Success *)
    interp_finish.
  Qed.

End SC_Proofs.

(* ================================================================== *)
(** * AMO.W Correctness *)
(* ================================================================== *)

Section AMO_Proofs.
  Existing Instance StdppBV.

  Lemma exec_AMO_Word_correct :
    forall (s : state) (rs1 rs2 rd : regidx) (aq rl : bool)
           (op : amo_op_type) (mem_data : bv 32%N),
      Nat.eqb (fin_to_nat rs1) 0 = false ->
      Nat.eqb (fin_to_nat rs2) 0 = false ->
      Nat.eqb (fin_to_nat rd) 0 = false ->
      satp s = Z_to_bv 64%N 0 ->
      let addr_z := bv_to_Z (bv_extract 0 39%N (bv_add (get_gp rs1 s) zero_offset)) in
      RV64I_interp.vec_interp.is_aligned addr_z Word = true ->
      RV64I_interp.vec_interp.read_word addr_z s = Some mem_data ->
      let old_val := zero_extend 64%N mem_data in
      let new_val := amo_op_word op old_val (get_gp rs2 s) in
      interp_state combined_handler (exec_AMO rs1 rs2 rd Word aq rl op) s ≈
        Ret (set_gp rd (sign_extend_load Word old_val)
               (RV64I_interp.vec_interp.write_word addr_z
                  (bv_extract 0 32%N (bv_extract 0 (width_to_bits Word) new_val)) s),
             Retire_Success).
  Proof.
    intros s rs1 rs2 rd aq rl op mem_data Hrs1 Hrs2 Hrd Hsatp
           addr_z Halign Hmem old_val new_val.
    unfold exec_AMO.
    (* RegRead rs1 *)
    interp_trigger_init; rewrite Hrs1; simpl; interp_Ret_bind.
    (* RegRead rs2 *)
    interp_trigger; rewrite Hrs2; simpl; interp_Ret_bind.
    (* VMemRead with res=false *)
    rewrite interp_state_bind, interp_state_trigger.
    unfold combined_handler, case_, Case_sum1, Cat_IFun.
    cbn -[RV64I_interp.combined_vmem_handler].
    rewrite (RV64I_proofs.combined_vmem_read_bare_word s (get_gp rs1 s)
               zero_offset mem_data Hsatp Halign Hmem).
    rewrite Eqit.bind_ret_l; simpl.
    (* match Ok, compute new_val, VMemWrite with res=false *)
    rewrite interp_state_bind, interp_state_trigger.
    unfold combined_handler, case_, Case_sum1, Cat_IFun.
    unfold subevent, resum, ReSum_inr, ReSum_id, Id_IFun, id_.
    cbv beta iota zeta.
    pose proof (RV64I_proofs.combined_vmem_write_bare_word s (get_gp rs1 s)
                  zero_offset new_val Hsatp Halign) as Hcombined.
    simpl in Hcombined.
    cbn -[RV64I_interp.combined_vmem_handler].
    unfold new_val, old_val in Hcombined.
    unfold resum, ReSum_id, Id_IFun, id_; cbv beta.
    simpl in Hcombined.
    rewrite Hcombined.
    rewrite Eqit.bind_ret_l; simpl.
    (* match Ok, RegWrite rd *)
    interp_trigger; rewrite Hrd; simpl; interp_Ret_bind.
    (* ret Retire_Success *)
    interp_finish.
  Qed.

End AMO_Proofs.
