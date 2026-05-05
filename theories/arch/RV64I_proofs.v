(** RV64I Symbolic Correctness Proofs

    This module provides symbolic correctness proofs for the RV64I instruction set.
    Unlike RV64I_tests.v which uses concrete values and vm_compute,
    these proofs hold for all input values using interp_state lemmas.
*)

Require Import RiscVITree.arch.
Require Import RiscVITree.arch.RV64I.
Require Import RiscVITree.instruction.
Require Import RiscVITree.extensions.I.base_insts.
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

(* Import VMConfig for Sv39 mode *)
From RiscVITree.vmem Require Import VMConfig.
(* Import Translation and SATP for bare mode proofs *)
From RiscVITree.vmem Require Import Translation SATP Address.


Import CatNotations.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Local Open Scope itree_scope.

Import RV64I_interp.state_mod.
Import RV64I_interp.events.
Import RV64I_step.instr_mod.base_inst.

(** Combined event handler - same as RV64I_tests *)
Definition combined_handler : (ProcessorE +' VMemE) ~> Monads.stateT state (itree void1) :=
  case_ RV64I_interp.processor_event_handler (@RV64I_interp.combined_vmem_handler Sv39 Sv39Config).

(** Proof automation for stepping through interp_state *)

(** Step through first trigger (unfolds handler) *)
Ltac interp_trigger_init :=
  rewrite interp_state_bind, interp_state_trigger;
  unfold combined_handler, case_, Case_sum1, Cat_IFun; simpl.

(** Step through subsequent triggers (handler already unfolded) *)
Ltac interp_trigger :=
  rewrite interp_state_bind, interp_state_trigger; simpl.

(** Apply bind-ret law after handler produces Ret *)
Ltac interp_Ret_bind :=
  rewrite Eqit.bind_ret_l; simpl.

(** Finish: interpret final Ret and close by reflexivity *)
Ltac interp_finish :=
  rewrite interp_state_ret; reflexivity.

(* ================================================================== *)
(** * I-Type Immediate Instructions *)
(* ================================================================== *)

Section ITYPE_Proofs.
  Existing Instance StdppBV.

  Lemma exec_ITYPE_correct :
    forall (s : state) (imm : bv 12%N) (rs1 rd : regidx) (op : itype_op_type),
      Nat.eqb (fin_to_nat rs1) 0 = false ->
      Nat.eqb (fin_to_nat rd) 0 = false ->
      let immext := sign_extend 64%N imm in
      let wval := match op with
        | ADDI => bv_add
        | SLTI => fun x y => zero_extend 64%N (bv_slt x y)
        | SLTIU => fun x y => zero_extend 64%N (bv_sltu x y)
        | ANDI => bv_and
        | ORI => bv_or
        | XORI => bv_xor
        end in
      interp_state combined_handler (exec_ITYPE imm rs1 rd op) s ≈
        Ret (set_gp rd (wval (get_gp rs1 s) immext) s, Retire_Success).
  Proof.
    intros s imm rs1 rd op Hrs1 Hrd.
    destruct op; unfold exec_ITYPE, ITYPE_aux; simpl;
    interp_trigger_init; rewrite Hrs1; simpl; interp_Ret_bind;
    interp_trigger; rewrite Hrd; simpl; interp_Ret_bind;
    interp_finish.
  Qed.

End ITYPE_Proofs.

(* ================================================================== *)
(** * R-Type Register-Register Instructions *)
(* ================================================================== *)

Section RTYPE_Proofs.
  Existing Instance StdppBV.

  Lemma exec_RTYPE_correct :
    forall (s : state) (rs1 rs2 rd : regidx) (op : rtype_op_type),
      Nat.eqb (fin_to_nat rs1) 0 = false ->
      Nat.eqb (fin_to_nat rs2) 0 = false ->
      Nat.eqb (fin_to_nat rd) 0 = false ->
      let log2_xlen := N.log2 64%N in
      let mask_shamt := fun (y : bv 64%N) =>
        zero_extend 64%N (bv_extract 0 log2_xlen y) in
      let wval := match op with
        | ADD => bv_add
        | SUB => bv_sub
        | AND => bv_and
        | OR => bv_or
        | XOR => bv_xor
        | SLT => fun x y => zero_extend 64%N (bv_slt x y)
        | SLTU => fun x y => zero_extend 64%N (bv_sltu x y)
        | SLL => fun x y => bv_shiftl x (mask_shamt y)
        | SRL => fun x y => bv_shiftr x (mask_shamt y)
        | SRA => fun x y => bv_ashiftr x (mask_shamt y)
        end in
      interp_state combined_handler (exec_RTYPE rs1 rs2 rd op) s ≈
        Ret (set_gp rd (wval (get_gp rs1 s) (get_gp rs2 s)) s, Retire_Success).
  Proof.
    intros s rs1 rs2 rd op Hrs1 Hrs2 Hrd.
    destruct op; unfold exec_RTYPE, RTYPE_aux; simpl;
    interp_trigger_init; rewrite Hrs1; simpl; interp_Ret_bind;
    interp_trigger; rewrite Hrs2; simpl; interp_Ret_bind;
    interp_trigger; rewrite Hrd; simpl; interp_Ret_bind;
    interp_finish.
  Qed.

End RTYPE_Proofs.

(* ================================================================== *)
(** * Shift Immediate Instructions *)
(* ================================================================== *)

Section SHIFTIOP_Proofs.
  Existing Instance StdppBV.

  Lemma exec_SHIFTIOP_correct :
    forall (s : state) (shamt : bv 6%N) (rs1 rd : regidx) (op : shifti_op_type),
      Nat.eqb (fin_to_nat rs1) 0 = false ->
      Nat.eqb (fin_to_nat rd) 0 = false ->
      let log2_xlen := N.log2 64%N in
      let shamt_bits := bv_extract 0 log2_xlen shamt in
      let shamt_ext := zero_extend 64%N shamt_bits in
      let wval := match op with
        | SLLI => fun x => bv_shiftl x shamt_ext
        | SRLI => fun x => bv_shiftr x shamt_ext
        | SRAI => fun x => bv_ashiftr x shamt_ext
        end in
      interp_state combined_handler (exec_SHIFTIOP shamt rs1 rd op) s ≈
        Ret (set_gp rd (wval (get_gp rs1 s)) s, Retire_Success).
  Proof.
    intros s shamt rs1 rd op Hrs1 Hrd.
    destruct op; unfold exec_SHIFTIOP; simpl;
    interp_trigger_init; rewrite Hrs1; simpl; interp_Ret_bind;
    interp_trigger; rewrite Hrd; simpl; interp_Ret_bind;
    interp_finish.
  Qed.

End SHIFTIOP_Proofs.

(* ================================================================== *)
(** * U-Type Upper Immediate Instructions *)
(* ================================================================== *)

Section UTYPE_Proofs.
  Existing Instance StdppBV.

  (** LUI: rd = sign_extend(imm << 12) *)
  Lemma exec_LUI_correct :
    forall (s : state) (imm : bv 20%N) (rd : regidx),
      Nat.eqb (fin_to_nat rd) 0 = false ->
      interp_state combined_handler (exec_UType imm rd LUI) s ≈
        Ret (set_gp rd (sign_extend 64%N (bv_concat 64%N imm (Z_to_bv 12%N 0))) s,
             Retire_Success).
  Proof.
    intros s imm rd Hrd.
    unfold exec_UType.
    interp_trigger_init; rewrite Hrd; simpl; interp_Ret_bind.
    interp_finish.
  Qed.

  (** AUIPC: rd = pc + sign_extend(imm << 12) *)
  Lemma exec_AUIPC_correct :
    forall (s : state) (imm : bv 20%N) (rd : regidx),
      Nat.eqb (fin_to_nat rd) 0 = false ->
      interp_state combined_handler (exec_UType imm rd AUIPC) s ≈
        Ret (set_gp rd (bv_add (get_pc s)
               (sign_extend 64%N (bv_concat 64%N imm (Z_to_bv 12%N 0)))) s,
             Retire_Success).
  Proof.
    intros s imm rd Hrd.
    unfold exec_UType.
    interp_trigger_init; interp_Ret_bind.
    interp_trigger; rewrite Hrd; simpl; interp_Ret_bind.
    interp_finish.
  Qed.

End UTYPE_Proofs.

(* ================================================================== *)
(** * B-Type Branch Instructions *)
(* ================================================================== *)

Section BTYPE_Proofs.
  Existing Instance StdppBV.

  (** Branch taken: next_pc = pc + sign_extend(imm) *)
  Lemma exec_BType_taken :
    forall (s : state) (imm : bv 13%N) (rs1 rs2 : regidx) (op : btype_op_type),
      Nat.eqb (fin_to_nat rs1) 0 = false ->
      Nat.eqb (fin_to_nat rs2) 0 = false ->
      (match op with
        | BEQ => bv_equal (get_gp rs1 s) (get_gp rs2 s)
        | BNE => negb (bv_equal (get_gp rs1 s) (get_gp rs2 s))
        | BLT => bv_lt (get_gp rs1 s) (get_gp rs2 s)
        | BGE => negb (bv_lt (get_gp rs1 s) (get_gp rs2 s))
        | BLTU => bv_ltu (get_gp rs1 s) (get_gp rs2 s)
        | BGEU => negb (bv_ltu (get_gp rs1 s) (get_gp rs2 s))
        end) = true ->
      interp_state combined_handler (exec_BType imm rs1 rs2 op) s ≈
        Ret (set_next_pc (bv_add (get_pc s) (sign_extend 64%N imm)) s,
             Retire_Success).
  Proof.
    intros s imm rs1 rs2 op Hrs1 Hrs2 Htaken.
    destruct op; unfold exec_BType, jump_to; simpl;
    interp_trigger_init; rewrite Hrs1; simpl; interp_Ret_bind;
    interp_trigger; rewrite Hrs2; simpl; interp_Ret_bind;
    interp_trigger; interp_Ret_bind;
    simpl in Htaken; rewrite Htaken; simpl;
    interp_trigger; interp_Ret_bind;
    interp_finish.
  Qed.

  (** Branch not taken: state unchanged *)
  Lemma exec_BType_not_taken :
    forall (s : state) (imm : bv 13%N) (rs1 rs2 : regidx) (op : btype_op_type),
      Nat.eqb (fin_to_nat rs1) 0 = false ->
      Nat.eqb (fin_to_nat rs2) 0 = false ->
      (match op with
        | BEQ => bv_equal (get_gp rs1 s) (get_gp rs2 s)
        | BNE => negb (bv_equal (get_gp rs1 s) (get_gp rs2 s))
        | BLT => bv_lt (get_gp rs1 s) (get_gp rs2 s)
        | BGE => negb (bv_lt (get_gp rs1 s) (get_gp rs2 s))
        | BLTU => bv_ltu (get_gp rs1 s) (get_gp rs2 s)
        | BGEU => negb (bv_ltu (get_gp rs1 s) (get_gp rs2 s))
        end) = false ->
      interp_state combined_handler (exec_BType imm rs1 rs2 op) s ≈
        Ret (s, Retire_Success).
  Proof.
    intros s imm rs1 rs2 op Hrs1 Hrs2 Hnotaken.
    destruct op; unfold exec_BType; simpl;
    interp_trigger_init; rewrite Hrs1; simpl; interp_Ret_bind;
    interp_trigger; rewrite Hrs2; simpl; interp_Ret_bind;
    interp_trigger; interp_Ret_bind;
    simpl in Hnotaken; rewrite Hnotaken; simpl;
    interp_finish.
  Qed.

End BTYPE_Proofs.

(* ================================================================== *)
(** * LOAD Instructions (Bare Mode) *)
(* ================================================================== *)

Section LOAD_Proofs.
  Existing Instance StdppBV.

  (** Helper: extract_satp_mode on zero SATP returns Bare mode (Sv39) *)
  Lemma extract_satp_mode_zero_bare :
    @extract_satp_mode StdppBV Sv39 Sv39Config
      (@Build_SATP StdppBV Sv39 Sv39Config (bv_extract 0 64%N (Z_to_bv 64%N 0))) = Bare.
  Proof. vm_compute. reflexivity. Qed.

  (** Helper: bv_to_Z of physical address in bare mode equals bv_to_Z of truncated virtual address.
      In bare mode with Sv39, the physical address is computed as:
        bv_extract 0 56 (zero_extend 56 (bv_extract 0 39 addr))
      Since vaddr_width=39 for Sv39, the 64-bit address is truncated to 39 bits.
      The physical address bv_to_Z equals the bv_to_Z of the 39-bit truncated address. *)
  Lemma bare_paddr_bv_to_Z (addr : bv 64%N) :
    bv_to_Z (bv_extract 0 56%N (zero_extend 56%N (bv_extract 0 39%N addr))) =
    bv_to_Z (bv_extract 0 39%N addr).
  Proof.
    rewrite extract_exact.
    unfold bv_to_Z, zero_extend, StdppBV.
    apply definitions.bv_zero_extend_unsigned. lia.
  Qed.

  (** Combined VMem handler returns correct result for bare mode Word read.
      In bare mode (SATP = 0) with Sv39, the virtual address is truncated to 39 bits
      (vaddr_width=39), so the physical address is the lower 39 bits of the effective address. *)
  Lemma combined_vmem_read_bare_word :
    forall (s : state) (vaddr offset : bv 64%N) (mem_data : bv 32%N),
      satp s = Z_to_bv 64%N 0 ->
      let addr_z := bv_to_Z (bv_extract 0 39%N (bv_add vaddr offset)) in
      RV64I_interp.vec_interp.is_aligned addr_z Word = true ->
      RV64I_interp.vec_interp.read_word addr_z s = Some mem_data ->
      @RV64I_interp.combined_vmem_handler Sv39 Sv39Config _
        (VMemRead vaddr offset Word false) s
      ≈ Ret (s, Ok (zero_extend 64%N mem_data)).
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

    (* Bare mode: extract_satp_mode on zero SATP returns Bare *)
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
    Opaque RV64I_interp.vec_interp.is_aligned.
    simpl.
    rewrite bare_paddr_bv_to_Z.
    unfold addr_z in Halign.
    setoid_rewrite Halign.
    simpl.
    cbv beta iota zeta.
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

  (** LOAD Word correctness in bare mode.
      In Sv39 bare mode, only the lower 39 bits of the effective address are used. *)
  Lemma exec_LOAD_Word_correct :
    forall (s : state) (imm : bv 12%N) (rs1 rd : regidx)
           (is_unsigned : bool) (mem_data : bv 32%N),
      Nat.eqb (fin_to_nat rs1) 0 = false ->
      Nat.eqb (fin_to_nat rd) 0 = false ->
      satp s = Z_to_bv 64%N 0 ->
      let eff_addr := bv_add (get_gp rs1 s) (sign_extend 64%N imm) in
      let phys_addr_z := bv_to_Z (bv_extract 0 39%N eff_addr) in
      RV64I_interp.vec_interp.is_aligned phys_addr_z Word = true ->
      RV64I_interp.vec_interp.read_word phys_addr_z s = Some mem_data ->
      let data := zero_extend 64%N mem_data in
      let result := if is_unsigned then data
                    else sign_extend 64%N (bv_extract 0 (width_to_bits Word) data) in
      interp_state combined_handler (exec_LOAD imm rs1 rd is_unsigned Word) s ≈
        Ret (set_gp rd result s, Retire_Success).
  Proof.
    intros s imm rs1 rd is_unsigned mem_data Hrs1 Hrd Hsatp eff_addr phys_addr_z Halign Hmem.
    unfold exec_LOAD; simpl.
    interp_trigger_init; rewrite Hrs1; simpl; interp_Ret_bind.
    rewrite interp_state_bind, interp_state_trigger.
    unfold combined_handler, case_, Case_sum1, Cat_IFun.
    cbn -[RV64I_interp.combined_vmem_handler].
    rewrite (combined_vmem_read_bare_word s (get_gp rs1 s)
               (sign_extend 64%N imm) mem_data Hsatp Halign Hmem).
    rewrite Eqit.bind_ret_l; simpl.
    interp_trigger; rewrite Hrd; simpl; interp_Ret_bind.
    interp_finish.
  Qed.

End LOAD_Proofs.

(* ================================================================== *)
(** * STORE Instructions (Bare Mode) *)
(* ================================================================== *)

Section STORE_Proofs.
  Existing Instance StdppBV.

  (** Combined VMem handler returns correct result for bare mode Word write.
      In Sv39 bare mode, the physical address is the lower 39 bits of the effective address. *)
  Lemma combined_vmem_write_bare_word :
    forall (s : state) (vaddr offset data : bv 64%N),
      satp s = Z_to_bv 64%N 0 ->
      let addr_z := bv_to_Z (bv_extract 0 39%N (bv_add vaddr offset)) in
      RV64I_interp.vec_interp.is_aligned addr_z Word = true ->
      @RV64I_interp.combined_vmem_handler Sv39 Sv39Config _
        (VMemWrite vaddr offset Word data false) s
      ≈ Ret (RV64I_interp.vec_interp.write_word addr_z
               (bv_extract 0 32%N (bv_extract 0 (width_to_bits Word) data)) s,
             Ok tt).
  Proof.
    intros s vaddr offset data Hsatp addr_z Halign.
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

    Opaque RV64I_interp.vec_interp.is_aligned.
    simpl.
    rewrite bare_paddr_bv_to_Z.
    unfold addr_z in Halign.
    setoid_rewrite Halign.
    cbv beta iota zeta.
    simpl.

    rewrite Eqit.bind_ret_l; simpl.
    rewrite interp_state_ret.
    rewrite Eqit.bind_ret_l; simpl.
    rewrite interp_state_ret.

    rewrite Eqit.map_ret; simpl.
    reflexivity.
  Qed.

  (** STORE Word correctness in bare mode.
      In Sv39 bare mode, only the lower 39 bits of the effective address are used. *)
  Lemma exec_STORE_Word_correct :
    forall (s : state) (imm : bv 12%N) (rs1 rs2 : regidx),
      Nat.eqb (fin_to_nat rs1) 0 = false ->
      Nat.eqb (fin_to_nat rs2) 0 = false ->
      satp s = Z_to_bv 64%N 0 ->
      let eff_addr := bv_add (get_gp rs1 s) (sign_extend 64%N imm) in
      let phys_addr_z := bv_to_Z (bv_extract 0 39%N eff_addr) in
      RV64I_interp.vec_interp.is_aligned phys_addr_z Word = true ->
      interp_state combined_handler (exec_STORE imm rs1 rs2 Word) s ≈
        Ret (RV64I_interp.vec_interp.write_word phys_addr_z
               (bv_extract 0 32%N (bv_extract 0 (width_to_bits Word) (get_gp rs2 s))) s,
             Retire_Success).
  Proof.
    intros s imm rs1 rs2 Hrs1 Hrs2 Hsatp eff_addr phys_addr_z Halign.
    unfold exec_STORE; simpl.
    interp_trigger_init; rewrite Hrs1; simpl; interp_Ret_bind.
    interp_trigger; rewrite Hrs2; simpl; interp_Ret_bind.
    rewrite interp_state_bind, interp_state_trigger.
    unfold combined_handler, case_, Case_sum1, Cat_IFun.
    unfold subevent, resum, ReSum_inr, ReSum_id, Id_IFun, id_.
    cbv beta iota zeta.
    pose proof (combined_vmem_write_bare_word s (get_gp rs1 s)
               (sign_extend 64%N imm) (get_gp rs2 s) Hsatp Halign) as Hcombined.
    simpl in Hcombined.
    rewrite Hcombined.
    rewrite Eqit.bind_ret_l; simpl.
    interp_finish.
  Qed.

End STORE_Proofs.

(* ================================================================== *)
(** * JAL Instruction *)
(* ================================================================== *)

Section JAL_Proofs.
  Existing Instance StdppBV.

  (** JAL: rd = next_pc, next_pc = pc + sign_extend(imm) *)
  Lemma exec_JALOP_correct :
    forall (s : state) (imm : bv 21%N) (rd : regidx),
      Nat.eqb (fin_to_nat rd) 0 = false ->
      interp_state combined_handler (exec_JALOP imm rd) s ≈
        Ret (set_gp rd (get_next_pc s)
               (set_next_pc (bv_add (get_pc s) (sign_extend 64%N imm)) s),
             Retire_Success).
  Proof.
    intros s imm rd Hrd.
    unfold exec_JALOP, jump_to.
    interp_trigger_init; interp_Ret_bind.
    interp_trigger; interp_Ret_bind.
    rewrite interp_state_bind, interp_state_bind, interp_state_trigger; simpl.
    interp_Ret_bind.
    rewrite interp_state_ret.
    interp_Ret_bind.
    interp_trigger; rewrite Hrd; simpl; interp_Ret_bind.
    interp_finish.
  Qed.

End JAL_Proofs.

(* ================================================================== *)
(** * JALR Instruction *)
(* ================================================================== *)

Section JALR_Proofs.
  Existing Instance StdppBV.

  (** JALR: rd = next_pc, next_pc = (rs1 + sign_extend(imm)) & ~1 *)
  Lemma exec_JALROP_correct :
    forall (s : state) (imm : bv 12%N) (rs1 rd : regidx),
      Nat.eqb (fin_to_nat rs1) 0 = false ->
      Nat.eqb (fin_to_nat rd) 0 = false ->
      let target := bv_and (bv_add (get_gp rs1 s) (sign_extend 64%N imm))
                           (bv_not (Z_to_bv 64%N 1)) in
      interp_state combined_handler (exec_JALROP imm rs1 rd) s ≈
        Ret (set_gp rd (get_next_pc s) (set_next_pc target s),
             Retire_Success).
  Proof.
    intros s imm rs1 rd Hrs1 Hrd.
    unfold exec_JALROP, jump_to.
    interp_trigger_init; interp_Ret_bind.
    interp_trigger; rewrite Hrs1; simpl; interp_Ret_bind.
    rewrite interp_state_bind, interp_state_bind, interp_state_trigger; simpl.
    interp_Ret_bind.
    rewrite interp_state_ret.
    interp_Ret_bind.
    interp_trigger; rewrite Hrd; simpl; interp_Ret_bind.
    interp_finish.
  Qed.

End JALR_Proofs.

(* ================================================================== *)
(** * FENCE Instruction *)
(* ================================================================== *)

Section FENCE_Proofs.
  Existing Instance StdppBV.

  (** FENCE is a no-op in sequential model *)
  Lemma exec_FENCE_correct :
    forall (s : state) (pred succ : bv 4%N),
      interp_state combined_handler (exec_FENCE pred succ) s ≈
        Ret (s, Retire_Success).
  Proof.
    intros s pred succ.
    unfold exec_FENCE; simpl.
    interp_finish.
  Qed.

End FENCE_Proofs.

(* ================================================================== *)
(** * ADDIW Instruction (RV64I-specific) *)
(* ================================================================== *)

Section ADDIWOP_Proofs.
  Existing Instance StdppBV.

  (** ADDIW: rd = sign_extend_64(truncate_32(rs1 + sign_extend(imm))) *)
  Lemma exec_ADDIWOP_correct :
    forall (s : state) (imm : bv 12%N) (rs1 rd : regidx),
      Nat.eqb (fin_to_nat rs1) 0 = false ->
      Nat.eqb (fin_to_nat rd) 0 = false ->
      let immext := sign_extend 64%N imm in
      let sum := bv_add (get_gp rs1 s) immext in
      let result := sign_extend 64%N (bv_extract 0 32%N sum) in
      interp_state combined_handler (exec_ADDIWOP imm rs1 rd) s ≈
        Ret (set_gp rd result s, Retire_Success).
  Proof.
    intros s imm rs1 rd Hrs1 Hrd.
    unfold exec_ADDIWOP; simpl.
    interp_trigger_init; rewrite Hrs1; simpl; interp_Ret_bind.
    interp_trigger; rewrite Hrd; simpl; interp_Ret_bind.
    interp_finish.
  Qed.

End ADDIWOP_Proofs.

(* ================================================================== *)
(** * RTYPEW Instructions (RV64I-specific) *)
(* ================================================================== *)

Section RTYPEW_Proofs.
  Existing Instance StdppBV.

  (** RTYPEW for ADDW/SUBW: rd = sign_extend_64(op_32(rs1[31:0], rs2[31:0]))

      Note: SLLW/SRLW/SRAW have a different control flow (rs2 is read first
      for shift amount outside RTYPEW_aux), so they need separate treatment. *)
  Lemma exec_RTYPEW_add_sub_correct :
    forall (s : state) (rs1 rs2 rd : regidx) (op : rtypew_op_type),
      Nat.eqb (fin_to_nat rs1) 0 = false ->
      Nat.eqb (fin_to_nat rs2) 0 = false ->
      Nat.eqb (fin_to_nat rd) 0 = false ->
      (op = ADDW \/ op = SUBW) ->
      let wval := match op with
        | ADDW => bv_add
        | SUBW => bv_sub
        | _ => bv_add (* unused, constrained by hypothesis *)
        end in
      let x_rs1_32 := bv_extract 0 32%N (get_gp rs1 s) in
      let x_rs2_32 := bv_extract 0 32%N (get_gp rs2 s) in
      interp_state combined_handler (exec_RTYPEW rs1 rs2 rd op) s ≈
        Ret (set_gp rd (sign_extend 64%N (wval x_rs1_32 x_rs2_32)) s,
             Retire_Success).
  Proof.
    intros s rs1 rs2 rd op Hrs1 Hrs2 Hrd Hop.
    destruct Hop as [-> | ->]; unfold exec_RTYPEW, RTYPEW_aux; simpl;
    interp_trigger_init; rewrite Hrs2; simpl; interp_Ret_bind;
    interp_trigger; rewrite Hrs1; simpl; interp_Ret_bind;
    interp_trigger; rewrite Hrs2; simpl; interp_Ret_bind;
    interp_trigger; rewrite Hrd; simpl; interp_Ret_bind;
    interp_finish.
  Qed.

End RTYPEW_Proofs.
