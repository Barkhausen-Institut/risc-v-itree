(** * ALU32 Consistency

    This file establishes that koika's [execALU32] hardware
    implementation computes the correct bitvector operation for each
    R-type instruction, and that the result matches what ITree's
    [exec_RTYPE] would write to the destination register.

    Structure:
    1. Koika interpretation: type-check and run [execALU32]
       via [CompactSemantics.interp_action]
    2. Full consistency: connect [exec_RTYPE] (ITree) with
       [execALU32] (Koika) through [wval_rtype],
       using bits↔bv bridge from [bits_bv]
*)

From Koika Require Import Frontend.
From Koika Require Import Std.
Require Import Koika.CompactSemantics.
Require Import stdpp.bitvector.definitions.

From Stdlib Require Import ZArith NArith Lia.

From rv Require Import RVEncoding.
From rv Require Import RVCore.

From RiscVITree.extensions.I Require Import base_insts.
From RiscVITree.arch Require Import RV32I.
From RiscVITree.application.koika Require Import bits_bv.

Import BitFuns.
Import RV32I_step.instr_mod.base_inst.

Open Scope N_scope.
Open Scope Z_scope.

(* ================================================================== *)
(** ** Encoding: rtype_op_type to funct3/funct7 *)
(* ================================================================== *)

Definition rtype_to_funct3 (op : rtype_op_type) : bits 3 :=
  match op with
  | ADD  => funct3_ADD
  | SUB  => funct3_SUB
  | SLL  => funct3_SLL
  | SLT  => funct3_SLT
  | SLTU => funct3_SLTU
  | XOR  => funct3_XOR
  | SRL  => funct3_SRL
  | SRA  => funct3_SRA
  | OR   => funct3_OR
  | AND  => funct3_AND
  end.

Definition rtype_to_funct7 (op : rtype_op_type) : bits 7 :=
  match op with
  | ADD  => funct7_ADD
  | SUB  => funct7_SUB
  | SLL  => funct7_SLL
  | SLT  => funct7_SLT
  | SLTU => funct7_SLTU
  | XOR  => funct7_XOR
  | SRL  => funct7_SRL
  | SRA  => funct7_SRA
  | OR   => funct7_OR
  | AND  => funct7_AND
  end.

(* ================================================================== *)
(** * Part 1: Koika Interpretation *)
(* ================================================================== *)

Section ALU32_Interp.
  Context {reg_t: Type} {reg_t_eq_dec: EqDec reg_t}.
  Context {R: reg_t -> type} {REnv: Env reg_t}.
  Context (r: REnv.(env_t) R).
  Context (L l: CompactLogs.Log R REnv).

  (* ---------------------------------------------------------------- *)
  (** ** Expected ALU result specification *)
  (* ---------------------------------------------------------------- *)

  Definition rtype_alu_spec (op : rtype_op_type) (a b : bits 32) : bits 32 :=
    let shamt := Bits.slice 0 5 b in
    match op with
    | ADD  => Bits.plus a b
    | SUB  => Bits.minus a b
    | SLL  => BitFuns.lsl a shamt
    | SLT  => Bits.extend_end (BitFuns.bitfun_of_predicate Bits.signed_lt a b) 32 false
    | SLTU => Bits.extend_end (BitFuns.bitfun_of_predicate Bits.unsigned_lt a b) 32 false
    | XOR  => Bits.xor a b
    | SRL  => BitFuns.lsr a shamt
    | SRA  => BitFuns.asr a shamt
    | OR   => Bits.or a b
    | AND  => Bits.and a b
    end.

  (* ---------------------------------------------------------------- *)
  (** ** execALU32 *)
  (* ---------------------------------------------------------------- *)

  (** [execALU32] is the instruction-level execution wrapper.
      For R-type instructions (not LUI/AUIPC/I-type), it extracts
      funct3/funct7 from the instruction word and dispatches to [alu32]. *)

  Definition typed_execALU32 :=
    tc_function R empty_Sigma (execALU32 (reg_t:=reg_t)).

  (** Encode an R-type instruction word for a given operation.
      Layout (LSB to MSB): opcode[6:0] rd[11:7] funct3[14:12]
      rs1[19:15] rs2[24:20] funct7[31:25].
      Only opcode, funct3, funct7 matter for the ALU path;
      rd/rs1/rs2 fields are set to zero. *)
  Definition encode_rtype_bits (op : rtype_op_type) : bits 32 :=
    vect_app opcode_OP
      (vect_app (Bits.of_N 5 0%N)
        (vect_app (rtype_to_funct3 op)
          (vect_app (Bits.of_N 5 0%N)
            (vect_app (Bits.of_N 5 0%N)
              (rtype_to_funct7 op))))).

  (** Raw interpreter call for execALU32 *)
  Definition run_execALU32_full (inst : bits 32)
    (rs1_val rs2_val imm_val pc_val : bits 32) :=
    let inputs :=
      #{ ("inst", bits_t 32) => inst;
         ("rs1_val", bits_t 32) => rs1_val;
         ("rs2_val", bits_t 32) => rs2_val;
         ("imm_val", bits_t 32) => imm_val;
         ("pc", bits_t 32) => pc_val }# in
    CompactSemantics.interp_action r empty_sigma inputs L l typed_execALU32.

  (** Extract just the result value from execALU32 *)
  Definition run_execALU32 (inst : bits 32)
    (rs1_val rs2_val imm_val pc_val : bits 32) : option (bits 32) :=
    match run_execALU32_full inst rs1_val rs2_val imm_val pc_val with
    | Some (_, v, _) => Some v
    | None => None
    end.

  (** For R-type instructions, [execALU32] computes the same value
      as [rtype_alu_spec] (identical to what [alu32] produces).
      The [imm_val] and [pc_val] arguments are irrelevant since
      R-type takes the register ALU path. *)
  Lemma execALU32_full_correct :
    forall (op : rtype_op_type) (a b imm pc_val : bits 32),
    exists log' ctx',
      run_execALU32_full (encode_rtype_bits op) a b imm pc_val =
        Some (log', rtype_alu_spec op a b, ctx').
  Proof.
    destruct op; intros a b imm pc_val; do 2 eexists;
    unfold run_execALU32_full;
    rewrite <- interp_action_cps_correct;
    cbv -[Bits.plus Bits.minus Bits.and Bits.or Bits.xor
           BitFuns.lsl BitFuns.lsr BitFuns.asr
           BitFuns.bitfun_of_predicate Bits.signed_lt Bits.unsigned_lt];
    reflexivity.
  Qed.


  Theorem execALU32_rtype_correct :
    forall (op : rtype_op_type) (a b imm pc_val : bits 32),
      run_execALU32 (encode_rtype_bits op) a b imm pc_val =
        Some (rtype_alu_spec op a b).
  Proof.
    intros op a b imm pc_val.
    unfold run_execALU32.
    destruct (execALU32_full_correct op a b imm pc_val) as [log' [ctx' H]].
    rewrite H. reflexivity.
  Qed.

End ALU32_Interp.

(* ================================================================== *)
(** * Part 2: Full Consistency — exec_RTYPE ↔ execALU32 *)
(* ================================================================== *)

(** Additional imports for ITree interp_state and processor state.
    Placed here (after Koika proofs) to avoid interfering with
    [interp_action_cps_correct] in the Koika section above. *)
From RiscVITree.arch Require Import RV32I_proofs.
From RiscVITree Require Import arch data data.stdpp_impl register register.base events.
Require Import stdpp.fin.

From ITree Require Import
     ITree
     Events.State
     Events.StateFacts
     Eq.Eqit.

Import RV32I_interp.state_mod.
Import RV32I_interp.events.
Existing Instance StdppBV.
Existing Instance RiscVBaseRegs.

(** The value computed by [exec_RTYPE], specialized to XLEN=32. *)
Definition wval_rtype (op : rtype_op_type) (a b : bv 32%N) : bv 32%N :=
  match op with
  | ADD  => bv_add a b
  | SUB  => bv_sub a b
  | AND  => bv_and a b
  | OR   => bv_or a b
  | XOR  => bv_xor a b
  | SLT  => bv_zero_extend 32
               (if (bv_signed a <? bv_signed b)%Z
                then Z_to_bv 1 1 else Z_to_bv 1 0)
  | SLTU => bv_zero_extend 32
               (if (bv_unsigned a <? bv_unsigned b)%Z
                then Z_to_bv 1 1 else Z_to_bv 1 0)
  | SLL  => bv_shiftl a (bv_zero_extend 32 (bv_extract 0 5 b))
  | SRL  => bv_shiftr a (bv_zero_extend 32 (bv_extract 0 5 b))
  | SRA  => bv_ashiftr a (bv_zero_extend 32 (bv_extract 0 5 b))
  end.

(** Koika's [rtype_alu_spec] matches [wval_rtype] after conversion. *)
Theorem rtype_rd_value_consistent :
  forall (op : rtype_op_type) (a b : bv 32%N),
    bits_to_bv (rtype_alu_spec op (bv_to_bits 32 a) (bv_to_bits 32 b)) =
      wval_rtype op a b.
Proof.
  destruct op; intros a b; simpl; unfold rtype_alu_spec.
  - apply bits_bv_plus.
  - apply bits_bv_minus.
  - apply bits_bv_slt.
  - apply bits_bv_sltu.
  - apply bits_bv_and.
  - apply bits_bv_or.
  - apply bits_bv_xor.
  - apply bits_bv_sll.
  - apply bits_bv_srl.
  - apply bits_bv_sra.
Qed.

(** For R-type instructions, ITree's [exec_RTYPE] and Koika's [execALU32]
    compute the same rd value:

    - ITree: [interp_state combined_handler (exec_RTYPE ...)] produces a
      state [s'] where [rd] holds a certain value [rd_val]

    - Koika: [run_execALU32] computes [bv_to_bits 32 rd_val]

    The existential [rd_val] is the value both sides agree on. *)
Theorem exec_RTYPE_execALU32_consistent :
  forall {reg_t : Type} {reg_t_eq_dec : EqDec reg_t}
         {R : reg_t -> type} {REnv : Env reg_t}
         (r : REnv.(env_t) R)
         (L l : CompactLogs.Log R REnv)
         (op : rtype_op_type) (rs1 rs2 rd : regidx) (s : state),
    Nat.eqb (fin_to_nat rs1) 0 = false ->
    Nat.eqb (fin_to_nat rs2) 0 = false ->
    Nat.eqb (fin_to_nat rd) 0 = false ->
    exists rd_val : bv 32%N,
      (** ITree: [exec_RTYPE] writes [rd_val] to [rd] *)
      interp_state combined_handler (exec_RTYPE rs1 rs2 rd op) s ≈
        Ret (set_gp rd rd_val s, Retire_Success)
      /\
      (** Koika: [execALU32] computes [bv_to_bits 32 rd_val] *)
      run_execALU32 r L l
        (encode_rtype_bits op)
        (bv_to_bits 32 (get_gp rs1 s)) (bv_to_bits 32 (get_gp rs2 s))
        (Bits.of_N 32 0%N) (Bits.of_N 32 0%N)
      = Some (bv_to_bits 32 rd_val).
Proof.
  intros reg_t0 reg_t_eq_dec0 R0 REnv0 r0 L0 l0 op rs1 rs2 rd s Hrs1 Hrs2 Hrd.
  exists (wval_rtype op (get_gp rs1 s) (get_gp rs2 s)).
  split.
  - (* ITree side: from exec_RTYPE_correct *)
    pose proof (exec_RTYPE_correct s rs1 rs2 rd op Hrs1 Hrs2 Hrd) as Hrt.
    destruct op; exact Hrt.
  - (* Koika side: from execALU32_rtype_correct + rtype_rd_value_consistent *)
    rewrite execALU32_rtype_correct. f_equal.
    pose proof (rtype_rd_value_consistent op
                  (get_gp rs1 s) (get_gp rs2 s)) as H.
    rewrite <- H.
    symmetry.
    apply bv_bits_bv.
Qed.
