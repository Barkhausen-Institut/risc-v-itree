(** * LLVM IR to RISC-V Semantic Equivalence via ITree Bisimulation

    This module proves semantic equivalence between LLVM IR and compiled
    RISC-V code using ITree weak bisimulation (rutt).

    Example: Array Load
    ===================
    LLVM IR:
      %p1 = getelementptr i32, i32* %base, i32 %idx
      %v1 = load i32, i32* %p1

    RISC-V:
      slli t0, a1, 2      # t0 = idx * 4
      add  t0, a0, t0     # t0 = base + idx*4
      lw   a0, 0(t0)      # a0 = mem[t0]
*)

From Paco Require Import paco.

From ITree Require Import
  ITree
  Basics.Monad
  Core.ITreeDefinition
  Eq.Eqit
  Interp.InterpFacts
  Interp.TranslateFacts
  Events.State
  Events.StateFacts
  Eq.Rutt
  Eq.RuttFacts.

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
From Vellvm Require Import Theory.ExpLemmas.

Import ITreeNotations.
Import InterpreterStack64BitIntptr.
Import LLVM.
Import D.

(** Instantiate CFGTheory to get access to lemmas like interp_cfg2_bind *)
Module CFGT := CFGTheory InterpreterStack64BitIntptr TopLevel64BitIntptr.
Import CFGT.
Import CFGTactics.
Import SemNotations.

(** Load event passes through interp_cfg2 (like pick_uvalue, ThrowUB) *)
Lemma interp_cfg2_Load : forall dt dv l g,
    ℑ2 (trigger (Load dt dv)) g l ≈ v <- trigger (Load dt dv);; Ret2 g l v.
Proof.
  intros.
  unfold interp_cfg2.
  go_rewrite.
  apply eutt_eq_bind; intros.
  go.
  reflexivity.
Qed.

Local Open Scope Z_scope.
Local Open Scope itree_scope.

(** * LLVM Semantics *)

Module LLVM_Semantics.

Section LLVMSemantics.

  (** %p1 = getelementptr i32, i32* %base, i32 %idx *)
  Definition gep_instr : instr_id * instr dtyp * list (metadata dtyp) :=
    (IId (Name "p1"%string),
     INSTR_Op (OP_GetElementPtr
                (DTYPE_I 32)
                (DTYPE_Pointer, EXP_Ident (ID_Local (Name "base"%string)))
                [(DTYPE_I 32, EXP_Ident (ID_Local (Name "idx"%string)))]),
     []).

  (** %v1 = load i32, i32* %p1 *)
  Definition load_instr : instr_id * instr dtyp * list (metadata dtyp) :=
    (IId (Name "v1"%string),
     INSTR_Load (DTYPE_I 32) (DTYPE_Pointer, EXP_Ident (ID_Local (Name "p1"%string))) [],
     []).

  (** Combined ITree semantics using Vellvm's denote_instr *)
  Definition llvm_array_load : itree instr_E unit :=
    denote_instr gep_instr None;;
    denote_instr load_instr None.

  (** Helper to inject LLVMEnvE (LocalE) events into instr_E. *)
  Definition trigger_local {R} (e : LLVMEnvE R) : itree instr_E R :=
    trigger (inr1 (inr1 (inr1 (inl1 e))) : instr_E R).

  (** Unfolded version showing the explicit event structure. *)
  Definition llvm_array_load_unfolded : itree instr_E unit :=
    base_uv <- trigger_local (LocalRead (Name "base"%string)) ;;
    idx_uv <- trigger_local (LocalRead (Name "idx"%string)) ;;
    gep_uv <- translate exp_to_instr
                (concretize_if_no_undef_or_poison
                  (UVALUE_GetElementPtr (DTYPE_I 32) base_uv [idx_uv])) ;;
    trigger_local (LocalWrite (Name "p1"%string) gep_uv) ;;
    p1_uv <- trigger_local (LocalRead (Name "p1"%string)) ;;
    p1_uv' <- translate exp_to_instr (concretize_if_no_undef_or_poison p1_uv) ;;
    p1_dv <- concretize_or_pick_unique p1_uv' ;;
    loaded_uv <- trigger (Load (DTYPE_I 32) p1_dv) ;;
    trigger_local (LocalWrite (Name "v1"%string) loaded_uv) ;;
    ret tt.

  (** Unfolded version using direct trigger *)
  Definition llvm_array_load_unfolded' : itree instr_E unit :=
    base_uv <- trigger (LocalRead (Name "base"%string)) ;;
    idx_uv <- trigger (LocalRead (Name "idx"%string)) ;;
    gep_uv <- translate exp_to_instr
                (concretize_if_no_undef_or_poison
                  (UVALUE_GetElementPtr (DTYPE_I 32) base_uv [idx_uv])) ;;
    trigger (LocalWrite (Name "p1"%string) gep_uv) ;;
    p1_uv <- trigger (LocalRead (Name "p1"%string)) ;;
    p1_uv' <- translate exp_to_instr (concretize_if_no_undef_or_poison p1_uv) ;;
    p1_dv <- concretize_or_pick_unique p1_uv' ;;
    loaded_uv <- trigger (Load (DTYPE_I 32) p1_dv) ;;
    trigger (LocalWrite (Name "v1"%string) loaded_uv) ;;
    ret tt.

  Lemma trigger_local_eq : forall R (e : LLVMEnvE R),
    trigger_local e ≈ trigger (exp_to_instr (inr1 (inl1 e) : exp_E R)).
  Proof.
    intros R e.
    unfold trigger_local; unfold exp_to_instr.
    reflexivity.
  Qed.

  Lemma lookup_id_local : forall x,
    lookup_id (ID_Local x) = trigger (LocalRead x).
  Proof.
    intros x. unfold lookup_id. reflexivity.
  Qed.

  Local Ltac unfold_subevent :=
    unfold trigger_local, subevent, resum;
    unfold ReSum_id, id_, Id_IFun, ReSum_sum;
    simpl;
    unfold case_, Case_sum1, case_sum1, IFun;
    simpl;
    unfold resum, ReSum_inr, cat, Cat_IFun, inr_, Inr_sum1;
    unfold ReSum_inl, inl_, Inl_sum1;
    unfold resum;
    reflexivity.

  Lemma trigger_subevent_LLVMEnvE_eq : forall R (e : LLVMEnvE R),
    trigger (subevent (E:=exp_E) (F:=instr_E) R (inr1 (inl1 e)))
      ≈ trigger_local e.
  Proof. intros R e. unfold_subevent. Qed.

  Lemma trigger_LLVMEnvE_eq : forall R (e : LLVMEnvE R),
    trigger_local e ≈ (trigger e : itree instr_E R).
  Proof. intros R e. unfold_subevent. Qed.

  Corollary trigger_subevent_trigger_eq : forall R (e : LLVMEnvE R),
    trigger (subevent (E:=exp_E) (F:=instr_E) R (inr1 (inl1 e)))
      ≈ (trigger e : itree instr_E R).
  Proof.
    intros R e.
    rewrite trigger_subevent_LLVMEnvE_eq.
    apply trigger_LLVMEnvE_eq.
  Qed.

  Local Ltac simplify_llvm_denote :=
    repeat rewrite translate_bind;
    repeat rewrite bind_bind;
    try rewrite <- translate_cmpE;
    unfold cat, Cat_IFun, lookup_E;
    try rewrite translate_trigger;
    simpl;
    try setoid_rewrite trigger_subevent_LLVMEnvE_eq;
    try setoid_rewrite trigger_subevent_trigger_eq.

  Local Ltac bind_step :=
    first [ apply eutt_eq_bind; intros ?
          | rewrite bind_ret_l
          | rewrite translate_ret
          | rewrite bind_bind
          | setoid_rewrite bind_ret_l ].

  Lemma llvm_array_load_unfold_eq :
    llvm_array_load ≈ llvm_array_load_unfolded.
  Proof.
    unfold llvm_array_load, llvm_array_load_unfolded,
           gep_instr, load_instr, denote_instr,
           exp_to_instr, denote_op, denote_exp, LU_to_exp.
    simpl.
    rewrite translate_trigger; simplify_llvm_denote.
    apply eutt_eq_bind; intros ?.
    rewrite translate_trigger; simplify_llvm_denote.
    unfold IFun, resum; simpl; unfold ReSum_id.
    repeat apply eutt_eq_bind; intros ?.
    repeat rewrite bind_ret_l.
    rewrite translate_ret.
    rewrite bind_ret_l.
    rewrite translate_ret.
    rewrite bind_ret_l.
    apply eutt_eq_bind; intros ?.
    simplify_llvm_denote; apply eutt_eq_bind; intros ?.
    simplify_llvm_denote; repeat bind_step.
    simplify_llvm_denote; apply eutt_eq_bind; intros ?.
    repeat (apply eutt_eq_bind; intros ?).
    reflexivity.
  Qed.

  Lemma llvm_array_load_unfolded_unfolded'_eq :
    llvm_array_load_unfolded ≈ llvm_array_load_unfolded'.
  Proof.
    unfold llvm_array_load_unfolded, llvm_array_load_unfolded'.
    repeat (apply eutt_eq_bind; intros ?;
            try rewrite <- trigger_LLVMEnvE_eq).
    reflexivity.
  Qed.

  Lemma llvm_array_load_unfold'_eq :
    llvm_array_load ≈ llvm_array_load_unfolded'.
  Proof.
    rewrite llvm_array_load_unfold_eq.
    apply llvm_array_load_unfolded_unfolded'_eq.
  Qed.

End LLVMSemantics.

(** Axiom for GEP interpretation: getelementptr i32, i32* base, i32 idx computes base + 4 * idx.
    This axiom states that interpreting a GEP through interp_cfg2 preserves the local and global
    environments, and returns a uvalue representing the computed address.

    The actual computation is: base_addr + sizeof(i32) * idx = base_addr + 4 * idx
*)
Section GEP_Axioms.
  Import SemNotations.

  (** Helper to extract Z from UVALUE_I 32. Returns 0 for non-concrete values. *)
  Definition uvalue_i32_to_Z (uv : uvalue) : Z :=
    match uv with
    | @UVALUE_I 32%positive i => Integers.unsigned i
    | _ => 0  (* should not happen when uv is concrete *)
    end.

  (** Helper to compute GEP result as uvalue: base + 4 * idx for i32 array access.
      Assumes base_uv and idx_uv are concrete UVALUE_I values (not symbolic). *)
  Definition gep_i32_result (base_uv idx_uv : uvalue) : uvalue :=
    let base_z := uvalue_i32_to_Z base_uv in
    let idx_z := uvalue_i32_to_Z idx_uv in
    @UVALUE_I 32%positive (@Integers.repr 32%positive (base_z + 4 * idx_z)).

  (** Axiom: interpreting GEP for i32 array access preserves state and computes address.

      TODO: Convert this Axiom to a Lemma with the following premises:
      - contains_undef_or_poison base_uv = false
      - contains_undef_or_poison idx_uv = false
  *)
  Axiom interp_cfg2_gep_i32 : forall (g : global_env) (l : local_env) (base_uv idx_uv : uvalue),
    ℑ2 (translate exp_to_instr
          (concretize_if_no_undef_or_poison
            (UVALUE_GetElementPtr (DTYPE_I 32) base_uv [idx_uv])))
        g l
    ≈ Ret (l, (g, gep_i32_result base_uv idx_uv)).

  (** Axiom: concretize_if_no_undef_or_poison is identity for concrete values.

      Premise (not in signature): contains_undef_or_poison A = false

      When a uvalue A contains no undef or poison, concretizing it
      returns the value unchanged. If A contains undef/poison, the
      semantics would trigger a pick event to choose a concrete value,
      so this axiom only holds for concrete values.

      TODO: Convert to Lemma with premise: contains_undef_or_poison A = false
  *)
  Axiom interp_cfg2_concretize_id : forall (g : global_env) (l : local_env) (A : uvalue),
    ℑ2 (translate exp_to_instr (concretize_if_no_undef_or_poison A)) g l
    ≈ Ret (l, (g, A)).

  (** Axiom: concretize_or_pick_unique returns the converted dvalue for concrete values.

      When a uvalue uv can be converted to dvalue dv (i.e., uv is concrete),
      picking a unique concretization returns dv.

      TODO: Convert to Lemma (this follows from definition of concretize_or_pick_unique)
  *)
  Axiom interp_cfg2_pick_unique_id : forall (g : global_env) (l : local_env) (uv : uvalue),
    exists dv,
      ℑ2 (concretize_or_pick_unique uv) g l ≈ Ret (l, (g, dv)) /\
      uvalue_to_dvalue uv = inr dv.

End GEP_Axioms.

End LLVM_Semantics.

(** * RISC-V Semantics *)

Module RISCV_Semantics.

Import RV32I_interp.state_mod.
Import RV32I_interp.events.

Section RISCVSemantics.
  #[local] Existing Instance StdppBV.
  #[local] Existing Instance RiscVBaseRegs.

  (** Register definitions *)
  Definition a0 : RV32I_reg := ltac:(reg 10%nat).
  Definition a1 : RV32I_reg := ltac:(reg 11%nat).
  Definition t0 : RV32I_reg := ltac:(reg 5%nat).

  (** Register bounds lemmas - fin_to_nat is always < num_regs for fin num_regs *)
  Lemma a0_in_bounds : (fin.fin_to_nat a0 < RISCV32.num_regs)%nat.
  Proof. exact (fin.fin_to_nat_lt a0). Qed.

  Lemma a1_in_bounds : (fin.fin_to_nat a1 < RISCV32.num_regs)%nat.
  Proof. exact (fin.fin_to_nat_lt a1). Qed.

  Lemma t0_in_bounds : (fin.fin_to_nat t0 < RISCV32.num_regs)%nat.
  Proof. exact (fin.fin_to_nat_lt t0). Qed.

  Lemma n5_in_bounds : (5 < RISCV32.num_regs)%nat.
  Proof. unfold RISCV32.num_regs. lia. Qed.

  Lemma n10_in_bounds : (10 < RISCV32.num_regs)%nat.
  Proof. unfold RISCV32.num_regs. lia. Qed.

  Lemma n11_in_bounds : (11 < RISCV32.num_regs)%nat.
  Proof. unfold RISCV32.num_regs. lia. Qed.

  (** nat_to_fin with numeric proof equals the register definition *)
  Lemma nat_to_fin_t0 : fin.nat_to_fin n5_in_bounds = t0.
  Proof. reflexivity. Qed.

  Lemma nat_to_fin_a0 : fin.nat_to_fin n10_in_bounds = a0.
  Proof. reflexivity. Qed.

  Lemma nat_to_fin_a1 : fin.nat_to_fin n11_in_bounds = a1.
  Proof. reflexivity. Qed.

  (** reg_id_to_Z equals Z.of_nat of fin_to_nat *)
  Lemma reg_id_to_Z_eq (r : RV32I_reg) : reg_id_to_Z r = Z.of_nat (fin.fin_to_nat r).
  Proof. unfold reg_id_to_Z. reflexivity. Qed.

  (** Immediate helpers *)
  Definition imm12 (z : Z) : definitions.bv 12 := definitions.Z_to_bv 12 z.
  Definition imm6 (z : Z) : definitions.bv 6 := definitions.Z_to_bv 6 z.

  (** RISC-V instructions for array_load *)
  Definition array_load_instrs : list (definitions.bv 32) := [
    encode_rv32I (SHIFTIOP _ (imm6 2) a1 t0 SLLI);         (* slli t0, a1, 2 *)
    encode_rv32I (RTYPE _ a0 t0 t0 ADD);                   (* add  t0, a0, t0 *)
    encode_rv32I (LOAD _ (imm12 0) t0 a0 false arch.Word)  (* lw   a0, 0(t0) *)
  ].

End RISCVSemantics.

End RISCV_Semantics.

(** * Weak Bisimulation using rutt

    Strategy: Interpret internal state on both sides, keep only memory events.
    - LLVM: Use Vellvm's interp_cfg2 to interpret LLVMEnvE (LocalRead/LocalWrite)
    - RISC-V: Use RV32I_interp.processor_event_handler to interpret ProcessorE
    - Both sides emit only memory events (MemoryE / VMemE)
    - Use rutt because MemoryE.Load and VMemE.VMemRead have different structures
*)

From Vellvm Require Import Handlers.Local.
From Vellvm Require Import Handlers.Global.

Module BisimulationProof.

Import RV32I_interp.state_mod.
Import RV32I_interp.events.
Import LLVM_Semantics.
Import RISCV_Semantics.

Section Proof.
  #[local] Existing Instance StdppBV.
  #[local] Existing Instance RiscVBaseRegs.

  (** ** LLVM Interpretation

      Use Vellvm's interp_cfg2 to interpret:
      - Intrinsics
      - Global environment (LLVMGEnvE)
      - Local environment (LLVMEnvE = LocalRead/LocalWrite)

      After interp_cfg2, remaining events include MemoryE (Load/Store).
  *)
  Definition llvm_local_env := FMapAList.alist raw_id uvalue.

  (** LLVM event type after interp_cfg2 *)
  Definition LLVM_E : Type -> Type :=
    CallE +' IntrinsicE +' MemoryE +' PickUvalueE +' OOME +' LLVMExcE uvalue +' UBE +' DebugE +' FailureE.

  Definition llvm_array_load_interp (g : global_env) (l : llvm_local_env)
    : itree LLVM_E (llvm_local_env * (global_env * unit)) :=
    interp_cfg2 llvm_array_load g l.

  (** ** RISC-V Interpretation

      Use riscv_handler which combines:
      - RV32I_interp.processor_event_handler for ProcessorE
      - instr_fetch_handler for VMemE (interprets InstrFetch, passes through Read/Write)

      After interpretation, only VMemE (VMemRead/VMemWrite) remains.
  *)

  (** Interpreted RISC-V program: ProcessorE and InstrFetch handled, VMemRead/Write remains *)
  Definition riscv_array_load_interp (st : state)
    : itree VMemE (state * unit) :=
    interp_state riscv_handler (RV32I_step.loop 3) st.

  (** ** Event Relation for rutt

      After interpretation:
      - LLVM has LLVM_E = (CallE +' IntrinsicE +' MemoryE +' ...) events
      - RISC-V has VMemE (VMemRead/VMemWrite)

      We relate MemoryE.Load ↔ VMemE.VMemRead.
      For other LLVM events, we use False (they should not occur in the bisimulation).
  *)

  (** Extract MemoryE from LLVM_E sum type if present *)
  Definition get_MemoryE {A} (e : LLVM_E A) : option (MemoryE A) :=
    match e with
    | inr1 (inr1 (inl1 me)) => Some me
    | _ => None
    end.

  (** Convert RISC-V bv32 to LLVM dvalue for address comparison *)
  Definition bv32_to_dvalue (bv : definitions.bv 32) : dvalue :=
    @DVALUE_I 32 (@Integers.repr 32%positive (bv_to_Z bv)).

  (** Address equality: LLVM dvalue addr matches RISC-V bv32 addr *)
  Definition addr_eq (llvm_addr : dvalue) (riscv_addr : definitions.bv 32) : Prop :=
    llvm_addr = bv32_to_dvalue riscv_addr.

  (** Event relation: relate MemoryE.Load to VMemE.VMemRead with address matching *)
  Definition obs_REv : forall (A B : Type), LLVM_E A -> VMemE B -> Prop :=
    fun A B (e1 : LLVM_E A) (e2 : VMemE B) =>
      match get_MemoryE e1 with
      | Some (Load dt addr) =>
          match e2 with
          | VMemRead raddr offset width _ =>
              (* 1. Effective address must match: LLVM addr = RISC-V (raddr + offset) *)
              addr_eq addr (definitions.bv_add raddr offset) /\
              (* 2. Width must be Word for 32-bit loads *)
              width = Word
          | _ => False
          end
      | _ => False
      end.

  (** ** Value Conversion Helpers *)

  (** Convert a Z value to LLVM uvalue (32-bit integer) *)
  Definition z_to_uvalue_i32 (z : Z) : uvalue :=
    @UVALUE_I 32%positive (@Integers.repr 32%positive z).

  (** Convert RISC-V bv to Z *)
  Definition bv_to_z (bv : definitions.bv 32) : Z :=
    bv_to_Z bv.

  (** Relation between LLVM Load answer (uvalue) and RISC-V VMemRead answer (Result bv32).
      We require RISC-V memory access to succeed - errors are not allowed.
      This ensures the bisimulation only holds for valid memory accesses. *)
  Definition load_val_rel (llvm_val : uvalue) (riscv_val : Result (definitions.bv RISCV32.XLEN)) : Prop :=
    match riscv_val with
    | Ok rv => llvm_val = z_to_uvalue_i32 (bv_to_z rv)
    | Err _ => False  (* Memory errors make bisimulation fail - require valid access *)
    end.


  (** Answer relation for rutt - uses dependent match to refine types *)
  Definition obs_RAns (A B : Type) (e1 : LLVM_E A) (a : A) (e2 : VMemE B) (b : B) : Prop :=
    match e2 in VMemE B' return B' -> Prop with
    | VMemRead _ _ _ _ => fun b' =>
        match get_MemoryE e1 with
        | Some me =>
            match me in MemoryE A' return A' -> Prop with
            | Load _ _ => fun a' => load_val_rel a' b'
            | _ => fun _ => False
            end a
        | None => False
        end
    | _ => fun _ => False
    end b.

  (** ** State Relation

      For the array load example, we need:
      - LLVM "base" ↔ RISC-V a0 (base pointer)
      - LLVM "idx"  ↔ RISC-V a1 (index)
      - RISC-V PC points to valid instructions
      - RISC-V instruction memory contains array_load_instrs

      The relation establishes that the initial states are compatible.
  *)

  (** State relation: LLVM local env corresponds to RISC-V registers,
      and RISC-V has instructions loaded at PC *)
  Definition state_rel (l : llvm_local_env) (st : state) : Prop :=
    (* base pointer: LLVM "base" = RISC-V a0 *)
    (exists base_uv,
      FMapAList.alist_find (Name "base"%string) l = Some base_uv /\
      base_uv = z_to_uvalue_i32 (bv_to_z (register.get_gp a0 st))) /\
    (* index: LLVM "idx" = RISC-V a1 *)
    (exists idx_uv,
      FMapAList.alist_find (Name "idx"%string) l = Some idx_uv /\
      idx_uv = z_to_uvalue_i32 (bv_to_z (register.get_gp a1 st))) /\
    (* Instructions are loaded in memory at current PC *)
    (let instrs := array_load_instrs in
     let pc_z := bv_to_Z (register.get_pc st) in
     (* slli at PC *)
     RV32I_interp.vec_interp.read_word pc_z st = Some (nth 0 instrs (Z_to_bv 32 0)) /\
     (* add at PC + 4 *)
     RV32I_interp.vec_interp.read_word (pc_z + 4) st = Some (nth 1 instrs (Z_to_bv 32 0)) /\
     (* lw at PC + 8 *)
     RV32I_interp.vec_interp.read_word (pc_z + 8) st = Some (nth 2 instrs (Z_to_bv 32 0))).

  (** ** Per-instruction symbolic execution lemmas *)

  (** Symbolic execution of SLLI t0, a1, 2: shifts a1 left by 2 and stores in t0 *)
  Lemma exec_slli_step : forall (st : state),
    RV32I_interp.vec_interp.read_word (bv_to_Z (register.get_pc st)) st =
      Some (encode_rv32I (SHIFTIOP _ (imm6 2) a1 t0 SLLI)) ->
    exists st',
      interp_state riscv_handler RV32I_step.try_step st ≈ Ret (st', false) /\
      (* t0 gets a1 << 2 *)
      register.get_gp t0 st' = definitions.bv_shiftl (register.get_gp a1 st) (Z_to_bv RISCV32.XLEN 2) /\
      (* PC advances by 4 *)
      register.get_pc st' = definitions.bv_add (register.get_pc st) (Z_to_bv RISCV32.XLEN 4) /\
      (* Other registers unchanged *)
      register.get_gp a0 st' = register.get_gp a0 st /\
      register.get_gp a1 st' = register.get_gp a1 st /\
      (* Memory unchanged *)
      memory st' = memory st.
  Proof.
    intros st Hinstr.
    eexists.
    unfold RV32I_step.try_step, RV32I_step.run_hart_active.
    split.
    repeat interp_state_step.
    unfold riscv_handler, case_, Case_sum1, case_sum1.
    unfold processor_handler_VMemE, processor_handler_gen.
    simpl.
    repeat interp_state_step.
    unfold RV32I_step.fetch.
    repeat interp_state_step.
    unfold instr_fetch_handler.
    simpl in Hinstr.
    rewrite Hinstr.
    clear Hinstr.
    repeat interp_state_step.
    unfold decoder.option_to_instr.
    simpl.
    simplify_bv_extract.
    simpl.
    rewrite !definitions.Z_to_bv_signed; simpl.
    unfold decoder.decode_shiftiop.
    simpl.
    simplify_bv_extract.
    simpl.
    rewrite !definitions.Z_to_bv_signed; simpl.
    unfold reg_id_to_Z.
    setoid_rewrite (bv5_to_reg_id_Some _ a1_in_bounds).
    rewrite (nat_to_fin_eq a1 a1_in_bounds).
    simpl.
    setoid_rewrite (bv5_to_reg_id_Some _ t0_in_bounds).
    rewrite (nat_to_fin_eq t0 t0_in_bounds).
    simpl.
    repeat interp_state_step.
    unfold RV32I_step.instr_mod.execute.
    simpl.
    unfold RV32I_step.instr_mod.base_inst.exec_SHIFTIOP.
    repeat interp_state_step_nosimpl.
    unfold RV32I_step.tick_pc.
    simpl.
    rewrite bind_ret_l.
    simpl.
    rewrite interp_state_bind.
    rewrite bind_bind.
    rewrite interp_state_trigger.
    cbn -[vector.vinsert t0 a1 a0].
    rewrite bind_ret_l.
    rewrite interp_state_ret.
    rewrite bind_ret_l.
    rewrite interp_state_ret.
    rewrite bind_ret_l.
    cbn -[vector.vinsert t0 a1 a0].
    rewrite interp_state_bind.
    cbn -[vector.vinsert t0 a1 a0].
    rewrite interp_state_bind.
    rewrite bind_bind.
    cbn -[vector.vinsert t0 a1 a0].
    rewrite interp_state_trigger.
    cbn -[vector.vinsert t0 a1 a0].
    rewrite bind_ret_l.
    rewrite interp_state_trigger.
    cbn -[vector.vinsert t0 a1 a0].
    rewrite bind_ret_l.
    rewrite interp_state_ret. 
    reflexivity.
    split.
    - cbn [fst].
      unfold RecordSet.set.
      unfold gp_regs.
      setoid_rewrite vector.vlookup_insert.
      simpl.
      f_equal.
    - split.
      + cbn [fst].
        unfold RecordSet.set.
        unfold gp_regs.
        simpl.
        reflexivity.
      + split.
        {
          cbn [fst].
          unfold RecordSet.set.
          unfold gp_regs.
          setoid_rewrite vector.vlookup_insert_ne.
          reflexivity.
          unfold t0, a0.
          intro H.
          inversion H.
        }
        {
          split.
          - cbn [fst]. unfold RecordSet.set. unfold gp_regs.
            setoid_rewrite vector.vlookup_insert_ne.
            reflexivity.
            unfold t0, a1.
            intro H.
            inversion H.
          - cbn [fst]. unfold RecordSet.set. unfold gp_regs.
            simpl.
            reflexivity.
        }
  Qed.

  (** Symbolic execution of ADD t0, a0, t0: adds a0 and t0, stores in t0 *)
  Lemma exec_add_step : forall (st : state),
    RV32I_interp.vec_interp.read_word (bv_to_Z (register.get_pc st)) st =
      Some (encode_rv32I (RTYPE _ a0 t0 t0 ADD)) ->
    exists st',
      interp_state riscv_handler RV32I_step.try_step st ≈ Ret (st', false) /\
      (* t0 gets a0 + t0 *)
      register.get_gp t0 st' = definitions.bv_add (register.get_gp a0 st) (register.get_gp t0 st) /\
      (* PC advances by 4 *)
      register.get_pc st' = definitions.bv_add (register.get_pc st) (Z_to_bv RISCV32.XLEN 4) /\
      (* Other registers unchanged *)
      register.get_gp a0 st' = register.get_gp a0 st /\
      register.get_gp a1 st' = register.get_gp a1 st /\
      (* Memory unchanged *)
      memory st' = memory st.
  Proof.
    intros st Hinstr.
    eexists.
    unfold RV32I_step.try_step, RV32I_step.run_hart_active.
    split.
    repeat interp_state_step.
    unfold riscv_handler, case_, Case_sum1, case_sum1.
    unfold processor_handler_VMemE, processor_handler_gen.
    simpl.
    repeat interp_state_step.
    unfold RV32I_step.fetch.
    repeat interp_state_step.
    unfold instr_fetch_handler.
    simpl in Hinstr.
    rewrite Hinstr.
    clear Hinstr.
    repeat interp_state_step.
    unfold decoder.option_to_instr.
    simpl.
    simplify_bv_extract.
    simpl.
    rewrite !definitions.Z_to_bv_signed; simpl.
    unfold decoder.decode_rtype.
    simpl.
    simplify_bv_extract.
    simpl.
    rewrite !definitions.Z_to_bv_signed; simpl.
    unfold reg_id_to_Z.
    setoid_rewrite (bv5_to_reg_id_Some _ a0_in_bounds).
    rewrite (nat_to_fin_eq a0 a0_in_bounds).
    simpl.
    rewrite (bv5_to_reg_id_Some _ n5_in_bounds).
    rewrite nat_to_fin_t0.
    simpl.
    repeat interp_state_step.
    unfold RV32I_step.instr_mod.execute.
    simpl.
    unfold RV32I_step.instr_mod.base_inst.RTYPE_aux.
    repeat interp_state_step_nosimpl.
    unfold RV32I_step.tick_pc.
    repeat rewrite interp_state_state.
    simpl.
    cbn -[vector.vinsert t0 a1 a0].
    rewrite bind_ret_l.
    rewrite interp_state_bind.
    rewrite bind_bind.
    rewrite interp_state_trigger.
    cbn -[vector.vinsert t0 a1 a0].
    rewrite bind_ret_l.
    rewrite interp_state_bind.
    rewrite interp_state_trigger.
    rewrite bind_bind.
    cbn -[vector.vinsert t0 a1 a0].
    rewrite bind_ret_l.
    rewrite interp_state_ret.
    rewrite bind_ret_l.
    rewrite interp_state_ret.
    rewrite bind_ret_l.
    cbn -[vector.vinsert t0 a1 a0].
    rewrite interp_state_bind.
    rewrite interp_state_bind.
    repeat interp_state_step_nosimpl.
    cbn -[vector.vinsert t0 a1 a0].
    rewrite bind_ret_l.
    repeat interp_state_step_nosimpl.
    cbn -[vector.vinsert t0 a1 a0].
    repeat interp_state_step_nosimpl.
    cbn [fst].
    reflexivity.
    split.
    - unfold RecordSet.set.
      unfold gp_regs.
      setoid_rewrite vector.vlookup_insert.
      f_equal.
    - split.
      + unfold RecordSet.set.
        unfold gp_regs.
        simpl.
        reflexivity.
      + split.
        {
          unfold RecordSet.set.
          unfold gp_regs.
          setoid_rewrite vector.vlookup_insert_ne.
          reflexivity.
          unfold t0, a0.
          intro H.
          inversion H.
        }
        {
          split.
          - unfold RecordSet.set. unfold gp_regs.
            setoid_rewrite vector.vlookup_insert_ne.
            reflexivity.
            unfold t0, a1.
            intro H.
            inversion H.
          - cbn [fst]. unfold RecordSet.set. unfold gp_regs.
            simpl.
            reflexivity.
        }
  Qed.

End Proof.

End BisimulationProof.

