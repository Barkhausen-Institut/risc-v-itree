(** RV64F Symbolic Correctness Proofs

    Proofs for the F extension (single-precision floating-point) on RV64.
    Covers all F instruction types in bare mode with static rounding mode.
    In Sv39 bare mode, the physical address is the lower 39 bits of the
    effective address (vaddr_width=39 ≠ XLEN=64).
    Includes RV64-only: FCVT.L.S, FCVT.LU.S, FCVT.S.L, FCVT.S.LU.
*)

Require Import RiscVITree.arch.
Require Import RiscVITree.arch.RV64I.
Require Import RiscVITree.instruction.
Require Import RiscVITree.extensions.F.base_insts.
Require Import RiscVITree.extensions.F.fp_ops.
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
Import RV64I_step.instr_mod.f_inst.
Import RV64I_interp.vec_interp.

(** Reuse bare mode helpers from I proofs *)
Require RiscVITree.arch.RV64I_proofs.

Definition combined_handler : (ProcessorE +' VMemE) ~> Monads.stateT state (itree void1) :=
  case_ RV64I_interp.processor_event_handler (@RV64I_interp.combined_vmem_handler Sv39 Sv39Config).

(** Handler dispatch lemmas — proven by reflexivity at kernel level.
    This bypasses simpl/cbv issues with module-qualified event constructors. *)
Lemma handler_FPRegRead : forall s r,
  combined_handler _ (subevent _ (FPRegRead r)) s ≈ Ret (s, get_fp r s).
Proof. intros; reflexivity. Qed.

Lemma handler_FPRegWrite : forall s r v,
  combined_handler _ (subevent _ (FPRegWrite r v)) s ≈ Ret (set_fp r v s, tt).
Proof. intros; reflexivity. Qed.

Lemma handler_RegRead : forall s r,
  combined_handler _ (subevent _ (RegRead r)) s ≈
    if Nat.eqb (fin_to_nat r) 0 then Ret (s, Z_to_bv 64%N 0) else Ret (s, get_gp r s).
Proof. intros; reflexivity. Qed.

Lemma handler_RegWrite : forall s r v,
  combined_handler _ (subevent _ (RegWrite r v)) s ≈
    if Nat.eqb (fin_to_nat r) 0 then Ret (s, tt) else Ret (set_gp r v s, tt).
Proof. intros; reflexivity. Qed.

(** Proof automation using handler lemmas *)
Ltac interp_trigger_init :=
  rewrite interp_state_bind, interp_state_trigger;
  first [ rewrite handler_FPRegRead
        | rewrite handler_FPRegWrite
        | rewrite handler_RegRead
        | rewrite handler_RegWrite ].

Ltac interp_trigger :=
  rewrite interp_state_bind, interp_state_trigger;
  first [ rewrite handler_FPRegRead
        | rewrite handler_FPRegWrite
        | rewrite handler_RegRead
        | rewrite handler_RegWrite ].

Ltac interp_Ret_bind :=
  rewrite Eqit.bind_ret_l; cbn beta delta [fst snd] iota zeta.

Ltac interp_finish :=
  rewrite interp_state_ret; reflexivity.

(* ================================================================== *)
(** * Helper Lemmas *)
(* ================================================================== *)

Section Helpers.
  Existing Instance StdppBV.

  (** get_rounding_mode with static (non-DYN) rounding mode. *)
  Lemma interp_get_rounding_mode_static :
    forall (s : state) (rm_bits : bv 3%N),
      rm_from_bits rm_bits <> DYN ->
      interp_state combined_handler (get_rounding_mode rm_bits) s
      ≈ Ret (s, rm_from_bits rm_bits).
  Proof.
    intros s rm_bits Hstatic.
    unfold get_rounding_mode.
    destruct (rm_from_bits rm_bits) eqn:Hrm;
      try (rewrite interp_state_ret; reflexivity).
      contradiction.
  Qed.

  (** update_fflags with all-zero flags — no CSR interaction. *)
  Lemma interp_update_fflags_zero :
    forall (s : state) (flags : fp_flags),
      flags.(nv) = false ->
      flags.(dz) = false ->
      flags.(of) = false ->
      flags.(uf) = false ->
      flags.(nx) = false ->
      interp_state combined_handler (update_fflags flags) s
      ≈ Ret (s, tt).
  Proof.
    intros s flags Hnv Hdz Hof Huf Hnx.
    unfold update_fflags.
    rewrite Hnv, Hdz, Hof, Huf, Hnx.
    simpl.
    rewrite interp_state_ret.
    reflexivity.
  Qed.

End Helpers.

(* ================================================================== *)
(** * Category 1: Simple Register Moves *)
(* ================================================================== *)

Section FMV_Proofs.
  Existing Instance StdppBV.

  (** FMV.X.W: Move FP register bits to integer register *)
  Lemma exec_FMV_X_W_correct :
    forall (s : state) (fs1 : regidx) (rd : regidx),
      Nat.eqb (fin_to_nat rd) 0 = false ->
      interp_state combined_handler (exec_FMV_X_W fs1 rd) s ≈
        Ret (set_gp rd (sign_extend 64%N (get_fp fs1 s)) s,
             Retire_Success).
  Proof.
    intros s fs1 rd Hrd.
    unfold exec_FMV_X_W.
    (* FPRegRead fs1 *)
    interp_trigger_init; interp_Ret_bind.
    (* RegWrite rd *)
    interp_trigger; rewrite Hrd; cbn beta delta [fst snd] iota zeta; interp_Ret_bind.
    (* ret Retire_Success *)
    interp_finish.
  Qed.

  (** FMV.W.X: Move integer register bits to FP register *)
  Lemma exec_FMV_W_X_correct :
    forall (s : state) (rs1 : regidx) (fd : regidx),
      Nat.eqb (fin_to_nat rs1) 0 = false ->
      interp_state combined_handler (exec_FMV_W_X rs1 fd) s ≈
        Ret (set_fp fd (bv_extract 0 32%N (get_gp rs1 s)) s,
             Retire_Success).
  Proof.
    intros s rs1 fd Hrs1.
    unfold exec_FMV_W_X.
    (* RegRead rs1 *)
    interp_trigger_init; rewrite Hrs1; cbn beta delta [fst snd] iota zeta; interp_Ret_bind.
    (* FPRegWrite fd *)
    interp_trigger; interp_Ret_bind.
    (* ret Retire_Success *)
    interp_finish.
  Qed.

  (** FCLASS.S: Classify floating-point value *)
  Lemma exec_FCLASS_correct :
    forall (s : state) (fs1 : regidx) (rd : regidx),
      Nat.eqb (fin_to_nat rd) 0 = false ->
      interp_state combined_handler (exec_FCLASS fs1 rd) s ≈
        Ret (set_gp rd (zero_extend 64%N (fclass_s (get_fp fs1 s))) s,
             Retire_Success).
  Proof.
    intros s fs1 rd Hrd.
    unfold exec_FCLASS.
    (* FPRegRead fs1 *)
    interp_trigger_init; interp_Ret_bind.
    (* RegWrite rd *)
    interp_trigger; rewrite Hrd; cbn beta delta [fst snd] iota zeta; interp_Ret_bind.
    (* ret Retire_Success *)
    interp_finish.
  Qed.

End FMV_Proofs.

(* ================================================================== *)
(** * Category 2: Sign Injection *)
(* ================================================================== *)

Section FSGNJ_Proofs.
  Existing Instance StdppBV.

  Definition fsgnj_op (op : ftype_sgnj_op) (a b : bv 32%N) : bv 32%N :=
    match op with
    | FSGNJ_S => fsgnj_s a b
    | FSGNJN_S => fsgnjn_s a b
    | FSGNJX_S => fsgnjx_s a b
    end.

  Lemma exec_FSGNJ_correct :
    forall (s : state) (fs1 fs2 fd : regidx) (op : ftype_sgnj_op),
      interp_state combined_handler (exec_FSGNJ fs1 fs2 fd op) s ≈
        Ret (set_fp fd (fsgnj_op op (get_fp fs1 s) (get_fp fs2 s)) s,
             Retire_Success).
  Proof.
    intros s fs1 fs2 fd op.
    unfold exec_FSGNJ.
    (* FPRegRead fs1 *)
    interp_trigger_init; interp_Ret_bind.
    (* FPRegRead fs2 *)
    interp_trigger; interp_Ret_bind.
    (* FPRegWrite fd *)
    interp_trigger.
    destruct op; cbn beta delta [fst snd] iota zeta; interp_Ret_bind; interp_finish.
  Qed.

End FSGNJ_Proofs.

(* ================================================================== *)
(** * Category 3: Memory Operations (Bare Mode, Sv39) *)
(* ================================================================== *)

Section FLOAD_FSTORE_Proofs.
  Existing Instance StdppBV.

  (** FLW: Load floating-point word from memory.
      In Sv39 bare mode, phys addr is the lower 39 bits of eff_addr. *)
  Lemma exec_FLOAD_correct :
    forall (s : state) (imm : bv 12%N) (rs1 fd : regidx) (mem_data : bv 32%N),
      Nat.eqb (fin_to_nat rs1) 0 = false ->
      satp s = Z_to_bv 64%N 0 ->
      let eff_addr := bv_add (get_gp rs1 s) (sign_extend 64%N imm) in
      let addr_z := bv_to_Z (bv_extract 0 39%N eff_addr) in
      RV64I_interp.vec_interp.is_aligned addr_z Word = true ->
      RV64I_interp.vec_interp.read_word addr_z s = Some mem_data ->
      interp_state combined_handler (exec_FLOAD imm rs1 fd) s ≈
        Ret (set_fp fd (bv_extract 0 32%N (zero_extend 64%N mem_data)) s,
             Retire_Success).
  Proof.
    intros s imm rs1 fd mem_data Hrs1 Hsatp eff_addr addr_z Halign Hmem.
    unfold exec_FLOAD.
    (* RegRead rs1 *)
    interp_trigger_init; rewrite Hrs1; cbn beta delta [fst snd] iota zeta; interp_Ret_bind.
    (* VMemRead *)
    rewrite interp_state_bind, interp_state_trigger.
    unfold combined_handler, case_, Case_sum1, Cat_IFun.
    cbn -[RV64I_interp.combined_vmem_handler].
    rewrite (RV64I_proofs.combined_vmem_read_bare_word s (get_gp rs1 s)
               (sign_extend 64%N imm) mem_data Hsatp Halign Hmem).
    rewrite Eqit.bind_ret_l; cbn beta delta [fst snd] iota zeta.
    (* match Ok, FPRegWrite fd *)
    simpl.
    interp_trigger; interp_Ret_bind.
    (* ret Retire_Success *)
    interp_finish.
  Qed.

  (** FSW: Store floating-point word to memory.
      In Sv39 bare mode, phys addr is the lower 39 bits of eff_addr. *)
  Lemma exec_FSTORE_correct :
    forall (s : state) (imm : bv 12%N) (rs1 fs2 : regidx),
      Nat.eqb (fin_to_nat rs1) 0 = false ->
      satp s = Z_to_bv 64%N 0 ->
      let eff_addr := bv_add (get_gp rs1 s) (sign_extend 64%N imm) in
      let addr_z := bv_to_Z (bv_extract 0 39%N eff_addr) in
      RV64I_interp.vec_interp.is_aligned addr_z Word = true ->
      interp_state combined_handler (exec_FSTORE imm rs1 fs2) s ≈
        Ret (RV64I_interp.vec_interp.write_word addr_z
               (bv_extract 0 32%N (bv_extract 0 (width_to_bits Word)
                  (zero_extend 64%N (get_fp fs2 s)))) s,
             Retire_Success).
  Proof.
    intros s imm rs1 fs2 Hrs1 Hsatp eff_addr addr_z Halign.
    unfold exec_FSTORE.
    (* RegRead rs1 *)
    interp_trigger_init; rewrite Hrs1; cbn beta delta [fst snd] iota zeta; interp_Ret_bind.
    (* FPRegRead fs2 *)
    interp_trigger; interp_Ret_bind.
    (* VMemWrite *)
    rewrite interp_state_bind, interp_state_trigger.
    unfold combined_handler, case_, Case_sum1, Cat_IFun.
    unfold subevent, resum, ReSum_inr, ReSum_id, Id_IFun, id_.
    cbv beta iota zeta.
    pose proof (RV64I_proofs.combined_vmem_write_bare_word s (get_gp rs1 s)
                  (sign_extend 64%N imm) (zero_extend 64%N (get_fp fs2 s))
                  Hsatp Halign) as Hcombined.
    simpl in Hcombined.
    rewrite Hcombined.
    rewrite Eqit.bind_ret_l; cbn beta delta [fst snd] iota zeta.
    (* match Ok, ret Retire_Success *)
    simpl.
    interp_finish.
  Qed.

End FLOAD_FSTORE_Proofs.

(* ================================================================== *)
(** * Category 4-5: Arithmetic with Static RM and Zero Flags *)
(* ================================================================== *)

Section FARITH_Proofs.
  Existing Instance StdppBV.

  Definition farith_compute (op : ftype_arith_op) (a b : bv 32%N)
    (rm : rounding_mode) : bv 32%N * fp_flags :=
    match op with
    | FADD_S => fadd_s a b rm
    | FSUB_S => fsub_s a b rm
    | FMUL_S => fmul_s a b rm
    | FDIV_S => fdiv_s a b rm
    end.

  Lemma exec_FARITH_correct :
    forall (s : state) (fs1 fs2 fd : regidx) (rm_bits : bv 3%N)
           (op : ftype_arith_op),
      rm_from_bits rm_bits <> DYN ->
      let '(result, flags) := farith_compute op (get_fp fs1 s) (get_fp fs2 s)
                                (rm_from_bits rm_bits) in
      flags.(nv) = false ->
      flags.(dz) = false ->
      flags.(of) = false ->
      flags.(uf) = false ->
      flags.(nx) = false ->
      interp_state combined_handler (exec_FARITH fs1 fs2 fd rm_bits op) s ≈
        Ret (set_fp fd result s, Retire_Success).
  Proof.
    intros s fs1 fs2 fd rm_bits op Hstatic.
    destruct (farith_compute op _ _ _) as [result flags] eqn:Hcomp.
    intros Hnv Hdz Hof Huf Hnx.
    unfold exec_FARITH.
    (* get_rounding_mode *)
    rewrite interp_state_bind.
    rewrite (interp_get_rounding_mode_static s rm_bits Hstatic).
    interp_Ret_bind.
    (* FPRegRead fs1 *)
    interp_trigger; interp_Ret_bind.
    (* FPRegRead fs2 *)
    interp_trigger; interp_Ret_bind.
    (* Compute result *)
    unfold farith_compute in Hcomp.
    destruct op; rewrite Hcomp; cbn beta delta [fst snd] iota zeta.
    all: (
      (* FPRegWrite fd *)
      interp_trigger; interp_Ret_bind;
      (* update_fflags *)
      rewrite interp_state_bind;
      rewrite (interp_update_fflags_zero _ _ Hnv Hdz Hof Huf Hnx);
      interp_Ret_bind;
      (* ret Retire_Success *)
      interp_finish
    ).
  Qed.

End FARITH_Proofs.

Section FSQRT_Proofs.
  Existing Instance StdppBV.

  Lemma exec_FSQRT_correct :
    forall (s : state) (fs1 fd : regidx) (rm_bits : bv 3%N),
      rm_from_bits rm_bits <> DYN ->
      let '(result, flags) := fsqrt_s (get_fp fs1 s) (rm_from_bits rm_bits) in
      flags.(nv) = false ->
      flags.(dz) = false ->
      flags.(of) = false ->
      flags.(uf) = false ->
      flags.(nx) = false ->
      interp_state combined_handler (exec_FSQRT fs1 fd rm_bits) s ≈
        Ret (set_fp fd result s, Retire_Success).
  Proof.
    intros s fs1 fd rm_bits Hstatic.
    destruct (fsqrt_s _ _) as [result flags] eqn:Hcomp.
    intros Hnv Hdz Hof Huf Hnx.
    unfold exec_FSQRT.
    (* get_rounding_mode *)
    rewrite interp_state_bind.
    rewrite (interp_get_rounding_mode_static s rm_bits Hstatic).
    interp_Ret_bind.
    (* FPRegRead fs1 *)
    interp_trigger; interp_Ret_bind.
    (* Compute result *)
    rewrite Hcomp. cbn beta delta [fst snd] iota zeta.
    (* FPRegWrite fd *)
    interp_trigger; interp_Ret_bind.
    (* update_fflags *)
    rewrite interp_state_bind.
    rewrite (interp_update_fflags_zero _ _ Hnv Hdz Hof Huf Hnx).
    interp_Ret_bind.
    (* ret Retire_Success *)
    interp_finish.
  Qed.

End FSQRT_Proofs.

Section FFMA_Proofs.
  Existing Instance StdppBV.

  Definition ffma_compute (op : ftype_fma_op) (a b c : bv 32%N)
    (rm : rounding_mode) : bv 32%N * fp_flags :=
    match op with
    | FMADD_S => fmadd_s a b c rm
    | FMSUB_S => fmsub_s a b c rm
    | FNMADD_S => fnmadd_s a b c rm
    | FNMSUB_S => fnmsub_s a b c rm
    end.

  Lemma exec_FFMA_correct :
    forall (s : state) (fs1 fs2 fs3 fd : regidx) (rm_bits : bv 3%N)
           (op : ftype_fma_op),
      rm_from_bits rm_bits <> DYN ->
      let '(result, flags) := ffma_compute op (get_fp fs1 s) (get_fp fs2 s)
                                (get_fp fs3 s) (rm_from_bits rm_bits) in
      flags.(nv) = false ->
      flags.(dz) = false ->
      flags.(of) = false ->
      flags.(uf) = false ->
      flags.(nx) = false ->
      interp_state combined_handler (exec_FFMA fs1 fs2 fs3 fd rm_bits op) s ≈
        Ret (set_fp fd result s, Retire_Success).
  Proof.
    intros s fs1 fs2 fs3 fd rm_bits op Hstatic.
    destruct (ffma_compute op _ _ _ _) as [result flags] eqn:Hcomp.
    intros Hnv Hdz Hof Huf Hnx.
    unfold exec_FFMA.
    (* get_rounding_mode *)
    rewrite interp_state_bind.
    rewrite (interp_get_rounding_mode_static s rm_bits Hstatic).
    interp_Ret_bind.
    (* FPRegRead fs1 *)
    interp_trigger; interp_Ret_bind.
    (* FPRegRead fs2 *)
    interp_trigger; interp_Ret_bind.
    (* FPRegRead fs3 *)
    interp_trigger; interp_Ret_bind.
    (* Compute result *)
    unfold ffma_compute in Hcomp.
    destruct op; rewrite Hcomp; cbn beta delta [fst snd] iota zeta.
    all: (
      interp_trigger; interp_Ret_bind;
      rewrite interp_state_bind;
      rewrite (interp_update_fflags_zero _ _ Hnv Hdz Hof Huf Hnx);
      interp_Ret_bind;
      interp_finish
    ).
  Qed.

End FFMA_Proofs.

Section FMINMAX_Proofs.
  Existing Instance StdppBV.

  Definition fminmax_compute (op : ftype_minmax_op) (a b : bv 32%N)
    : bv 32%N * fp_flags :=
    match op with
    | FMIN_S => fmin_s a b
    | FMAX_S => fmax_s a b
    end.

  Lemma exec_FMINMAX_correct :
    forall (s : state) (fs1 fs2 fd : regidx) (op : ftype_minmax_op),
      let '(result, flags) := fminmax_compute op (get_fp fs1 s) (get_fp fs2 s) in
      flags.(nv) = false ->
      flags.(dz) = false ->
      flags.(of) = false ->
      flags.(uf) = false ->
      flags.(nx) = false ->
      interp_state combined_handler (exec_FMINMAX fs1 fs2 fd op) s ≈
        Ret (set_fp fd result s, Retire_Success).
  Proof.
    intros s fs1 fs2 fd op.
    destruct (fminmax_compute op _ _) as [result flags] eqn:Hcomp.
    intros Hnv Hdz Hof Huf Hnx.
    unfold exec_FMINMAX.
    (* FPRegRead fs1 *)
    interp_trigger_init; interp_Ret_bind.
    (* FPRegRead fs2 *)
    interp_trigger; interp_Ret_bind.
    (* Compute result *)
    unfold fminmax_compute in Hcomp.
    destruct op; rewrite Hcomp; cbn beta delta [fst snd] iota zeta.
    all: (
      interp_trigger; interp_Ret_bind;
      rewrite interp_state_bind;
      rewrite (interp_update_fflags_zero _ _ Hnv Hdz Hof Huf Hnx);
      interp_Ret_bind;
      interp_finish
    ).
  Qed.

End FMINMAX_Proofs.

Section FCMP_Proofs.
  Existing Instance StdppBV.

  Definition fcmp_compute (op : ftype_cmp_op) (a b : bv 32%N)
    : bv 32%N * fp_flags :=
    match op with
    | FEQ_S => feq_s a b
    | FLT_S => flt_s a b
    | FLE_S => fle_s a b
    end.

  Lemma exec_FCMP_correct :
    forall (s : state) (fs1 fs2 : regidx) (rd : regidx)
           (op : ftype_cmp_op),
      Nat.eqb (fin_to_nat rd) 0 = false ->
      let '(result, flags) := fcmp_compute op (get_fp fs1 s) (get_fp fs2 s) in
      flags.(nv) = false ->
      flags.(dz) = false ->
      flags.(of) = false ->
      flags.(uf) = false ->
      flags.(nx) = false ->
      interp_state combined_handler (exec_FCMP fs1 fs2 rd op) s ≈
        Ret (set_gp rd (zero_extend 64%N result) s, Retire_Success).
  Proof.
    intros s fs1 fs2 rd op Hrd.
    destruct (fcmp_compute op _ _) as [result flags] eqn:Hcomp.
    intros Hnv Hdz Hof Huf Hnx.
    unfold exec_FCMP.
    (* FPRegRead fs1 *)
    interp_trigger_init; interp_Ret_bind.
    (* FPRegRead fs2 *)
    interp_trigger; interp_Ret_bind.
    (* Compute result *)
    unfold fcmp_compute in Hcomp.
    destruct op; rewrite Hcomp; cbn beta delta [fst snd] iota zeta.
    all: (
      interp_trigger; rewrite Hrd; cbn beta delta [fst snd] iota zeta; interp_Ret_bind;
      rewrite interp_state_bind;
      rewrite (interp_update_fflags_zero _ _ Hnv Hdz Hof Huf Hnx);
      interp_Ret_bind;
      interp_finish
    ).
  Qed.

End FCMP_Proofs.

Section FCVT_Proofs.
  Existing Instance StdppBV.

  (** FCVT.W.S / FCVT.WU.S: Float to 32-bit integer *)
  Definition fcvt_f2i_compute (op : ftype_cvt_f2i_op) (a : bv 32%N)
    (rm : rounding_mode) : bv 32%N * fp_flags :=
    match op with
    | FCVT_W_S => fcvt_w_s a rm
    | FCVT_WU_S => fcvt_wu_s a rm
    end.

  Lemma exec_FCVT_F2I_correct :
    forall (s : state) (fs1 : regidx) (rd : regidx) (rm_bits : bv 3%N)
           (op : ftype_cvt_f2i_op),
      Nat.eqb (fin_to_nat rd) 0 = false ->
      rm_from_bits rm_bits <> DYN ->
      let '(result, flags) := fcvt_f2i_compute op (get_fp fs1 s)
                                (rm_from_bits rm_bits) in
      flags.(nv) = false ->
      flags.(dz) = false ->
      flags.(of) = false ->
      flags.(uf) = false ->
      flags.(nx) = false ->
      interp_state combined_handler (exec_FCVT_F2I fs1 rd rm_bits op) s ≈
        Ret (set_gp rd (sign_extend 64%N result) s, Retire_Success).
  Proof.
    intros s fs1 rd rm_bits op Hrd Hstatic.
    destruct (fcvt_f2i_compute op _ _) as [result flags] eqn:Hcomp.
    intros Hnv Hdz Hof Huf Hnx.
    unfold exec_FCVT_F2I.
    (* get_rounding_mode *)
    rewrite interp_state_bind.
    rewrite (interp_get_rounding_mode_static s rm_bits Hstatic).
    interp_Ret_bind.
    (* FPRegRead fs1 *)
    interp_trigger; interp_Ret_bind.
    (* Compute result *)
    unfold fcvt_f2i_compute in Hcomp.
    destruct op; rewrite Hcomp; cbn beta delta [fst snd] iota zeta.
    all: (
      interp_trigger; rewrite Hrd; cbn beta delta [fst snd] iota zeta; interp_Ret_bind;
      rewrite interp_state_bind;
      rewrite (interp_update_fflags_zero _ _ Hnv Hdz Hof Huf Hnx);
      interp_Ret_bind;
      interp_finish
    ).
  Qed.

  (** FCVT.S.W / FCVT.S.WU: 32-bit integer to float *)
  Lemma exec_FCVT_I2F_correct :
    forall (s : state) (rs1 : regidx) (fd : regidx) (rm_bits : bv 3%N)
           (op : ftype_cvt_i2f_op),
      Nat.eqb (fin_to_nat rs1) 0 = false ->
      rm_from_bits rm_bits <> DYN ->
      let '(result, flags) := fcvt_i2f_compute (get_gp rs1 s)
                                (rm_from_bits rm_bits) op in
      flags.(nv) = false ->
      flags.(dz) = false ->
      flags.(of) = false ->
      flags.(uf) = false ->
      flags.(nx) = false ->
      interp_state combined_handler (exec_FCVT_I2F rs1 fd rm_bits op) s ≈
        Ret (set_fp fd result s, Retire_Success).
  Proof.
    intros s rs1 fd rm_bits op Hrs1 Hstatic.
    destruct (fcvt_i2f_compute _ _ _) as [result flags] eqn:Hcomp.
    intros Hnv Hdz Hof Huf Hnx.
    unfold exec_FCVT_I2F.
    (* get_rounding_mode *)
    rewrite interp_state_bind.
    rewrite (interp_get_rounding_mode_static s rm_bits Hstatic).
    interp_Ret_bind.
    (* RegRead rs1 *)
    interp_trigger; rewrite Hrs1; cbn beta delta [fst snd] iota zeta; interp_Ret_bind.
    (* Compute result *)
    setoid_rewrite Hcomp. cbn beta delta [fst snd] iota zeta.
    (* FPRegWrite fd *)
    interp_trigger; interp_Ret_bind.
    (* update_fflags *)
    rewrite interp_state_bind.
    rewrite (interp_update_fflags_zero _ _ Hnv Hdz Hof Huf Hnx).
    interp_Ret_bind.
    (* ret Retire_Success *)
    interp_finish.
  Qed.

End FCVT_Proofs.

(* ================================================================== *)
(** * RV64-Only: 64-bit Integer Conversions *)
(* ================================================================== *)

Section FCVT64_Proofs.
  Existing Instance StdppBV.

  (** FCVT.L.S / FCVT.LU.S: Float to 64-bit integer *)
  Definition fcvt_f2i64_compute (op : ftype_cvt_f2i64_op) (a : bv 32%N)
    (rm : rounding_mode) : bv 64%N * fp_flags :=
    match op with
    | FCVT_L_S => fcvt_l_s a rm
    | FCVT_LU_S => fcvt_lu_s a rm
    end.

  Lemma exec_FCVT_F2I64_correct :
    forall (s : state) (fs1 : regidx) (rd : regidx) (rm_bits : bv 3%N)
           (op : ftype_cvt_f2i64_op),
      Nat.eqb (fin_to_nat rd) 0 = false ->
      rm_from_bits rm_bits <> DYN ->
      let '(result, flags) := fcvt_f2i64_compute op (get_fp fs1 s)
                                (rm_from_bits rm_bits) in
      flags.(nv) = false ->
      flags.(dz) = false ->
      flags.(of) = false ->
      flags.(uf) = false ->
      flags.(nx) = false ->
      interp_state combined_handler (exec_FCVT_F2I64 fs1 rd rm_bits op) s ≈
        Ret (set_gp rd (bv_extract 0 64%N result) s, Retire_Success).
  Proof.
    intros s fs1 rd rm_bits op Hrd Hstatic.
    destruct (fcvt_f2i64_compute op _ _) as [result flags] eqn:Hcomp.
    intros Hnv Hdz Hof Huf Hnx.
    unfold exec_FCVT_F2I64.
    (* get_rounding_mode *)
    rewrite interp_state_bind.
    rewrite (interp_get_rounding_mode_static s rm_bits Hstatic).
    interp_Ret_bind.
    (* FPRegRead fs1 *)
    interp_trigger; interp_Ret_bind.
    (* Compute result *)
    unfold fcvt_f2i64_compute in Hcomp.
    destruct op; rewrite Hcomp; cbn beta delta [fst snd] iota zeta.
    all: (
      interp_trigger; rewrite Hrd; cbn beta delta [fst snd] iota zeta; interp_Ret_bind;
      rewrite interp_state_bind;
      rewrite (interp_update_fflags_zero _ _ Hnv Hdz Hof Huf Hnx);
      interp_Ret_bind;
      interp_finish
    ).
  Qed.

  (** FCVT.S.L / FCVT.S.LU: 64-bit integer to float *)
  Lemma exec_FCVT_I642F_correct :
    forall (s : state) (rs1 : regidx) (fd : regidx) (rm_bits : bv 3%N)
           (op : ftype_cvt_i642f_op),
      Nat.eqb (fin_to_nat rs1) 0 = false ->
      rm_from_bits rm_bits <> DYN ->
      let '(result, flags) := fcvt_i642f_compute (get_gp rs1 s)
                                (rm_from_bits rm_bits) op in
      flags.(nv) = false ->
      flags.(dz) = false ->
      flags.(of) = false ->
      flags.(uf) = false ->
      flags.(nx) = false ->
      interp_state combined_handler (exec_FCVT_I642F rs1 fd rm_bits op) s ≈
        Ret (set_fp fd result s, Retire_Success).
  Proof.
    intros s rs1 fd rm_bits op Hrs1 Hstatic.
    destruct (fcvt_i642f_compute _ _ _) as [result flags] eqn:Hcomp.
    intros Hnv Hdz Hof Huf Hnx.
    unfold exec_FCVT_I642F.
    (* get_rounding_mode *)
    rewrite interp_state_bind.
    rewrite (interp_get_rounding_mode_static s rm_bits Hstatic).
    interp_Ret_bind.
    (* RegRead rs1 *)
    interp_trigger; rewrite Hrs1; cbn beta delta [fst snd] iota zeta; interp_Ret_bind.
    (* Compute result *)
    setoid_rewrite Hcomp. cbn beta delta [fst snd] iota zeta.
    (* FPRegWrite fd *)
    interp_trigger; interp_Ret_bind.
    (* update_fflags *)
    rewrite interp_state_bind.
    rewrite (interp_update_fflags_zero _ _ Hnv Hdz Hof Huf Hnx).
    interp_Ret_bind.
    (* ret Retire_Success *)
    interp_finish.
  Qed.

End FCVT64_Proofs.
