(** * Shared RISC-V Facts and Handlers for Case Studies

    This module provides reusable event handlers and lemmas for interpreting
    RISC-V processor and memory events using ITree state monads.

    Used by:
    - LLVM-RISC-V bisimulation case study
    - Macro-operation fusion case study
*)

From ITree Require Import
  ITree
  Basics.Monad
  Core.ITreeDefinition
  Events.State
  Events.StateFacts.

From RiscVITree Require Import arch.
From RiscVITree Require Import data.
From RiscVITree Require Import data.stdpp_impl.
From RiscVITree Require Import events.
From RiscVITree Require Import arch.RV32I.
From RiscVITree Require Import register.base.
From RecordUpdate Require Import RecordUpdate.

Require stdpp.bitvector.definitions.

From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
Import ITreeNotations.
Local Open Scope Z_scope.
Local Open Scope itree_scope.

Module RiscVFacts.

Import RV32I_interp.state_mod.
Import RV32I_interp.events.

Section Handlers.
  #[local] Existing Instance StdppBV.
  #[local] Existing Instance RiscVBaseRegs.

  (** ** Processor Event Handler

      Polymorphic handler for ProcessorE events.
      Since it only uses Ret, this works for any target event type E.
      Uses dependent match to handle GADT return types. *)
  Definition processor_handler_gen (E : Type -> Type) : ProcessorE ~> Monads.stateT state (itree E) :=
    fun R e st => Ret match e in ProcessorE T return (state * T) with
      | RegRead r => (st, register.get_gp r st)
      | RegWrite r v => (register.set_gp r v st, tt)
      | FPRegRead r => (st, get_fp r st)
      | FPRegWrite r v => (set_fp r v st, tt)
      | NextPCWrite i => (register.set_next_pc i st, tt)
      | NextPCRead => (st, register.get_next_pc st)
      | PCRead => (st, register.get_pc st)
      | PCWrite addr => (register.set_pc addr st, tt)
      | CSRRead addr =>
          let addr_z := bv_to_Z addr in
          match csr_read addr_z st with
          | Some val => (st, Ok val)
          | None => (st, Err Illegal_Instruction)
          end
      | CSRWrite addr val =>
          let addr_z := bv_to_Z addr in
          (csr_write addr_z val st, Ok tt)
      | PrivRead => (st, get_priv st)
      | PrivWrite new_priv => (set priv (fun _ => new_priv) st, tt)
    end.

  (** Specialized processor handler for VMemE target *)
  Definition processor_handler_VMemE : ProcessorE ~> Monads.stateT state (itree VMemE) :=
    processor_handler_gen VMemE.

  (** ** Instruction Fetch Handler

      Interprets VMemInstrFetch by reading from memory state.
      Passes through VMemRead/VMemWrite events unchanged. *)
  Definition instr_fetch_handler : VMemE ~> Monads.stateT state (itree VMemE) :=
    fun R (e : VMemE R) st =>
      match e with
      | VMemInstrFetch addr =>
          let addr_z := bv_to_Z addr in
          match RV32I_interp.vec_interp.read_word addr_z st with
          | Some instr => Ret (st, Ok instr)
          | None => Ret (st, Err Illegal_Instruction)
          end
      | VMemRead addr offset width res =>
          r <- trigger (VMemRead addr offset width res) ;; Ret (st, r)
      | VMemWrite addr offset width data res =>
          r <- trigger (VMemWrite addr offset width data res) ;; Ret (st, r)
      end.

  (** ** Combined RISC-V Handler

      Combines processor_handler_VMemE and instr_fetch_handler:
      - ProcessorE events: interpreted via state (register/PC operations)
      - VMemInstrFetch: interpreted by reading from memory state
      - VMemRead/VMemWrite: passed through unchanged *)
  Definition riscv_handler : (ProcessorE +' VMemE) ~> Monads.stateT state (itree VMemE) :=
    case_ processor_handler_VMemE instr_fetch_handler.

End Handlers.

Section PCFacts.
  #[local] Existing Instance StdppBV.
  #[local] Existing Instance RiscVBaseRegs.

  (** ** PC Increment Lemmas

      These lemmas establish that bitvector PC addition matches Z addition
      when there is no overflow (which holds for valid program counters). *)

  (** PC increment lemma: bv_add of PC + 4 at bitvector level equals Z addition.
      Note: This holds when pc + 4 doesn't overflow (which is true for valid PCs). *)
  Lemma pc_add_4_unsigned (pc : definitions.bv RISCV32.XLEN) :
    (bv_to_Z pc + 4 < definitions.bv_modulus RISCV32.XLEN)%Z ->
    bv_to_Z (definitions.bv_add pc (definitions.Z_to_bv RISCV32.XLEN 4)) =
    bv_to_Z pc + 4.
  Proof.
    intros Hbound.
    rewrite !definitions.bv_add_unsigned.
    rewrite definitions.bv_wrap_small.
    - rewrite definitions.Z_to_bv_unsigned.
      rewrite definitions.bv_wrap_small; [reflexivity| ].
      split; [lia |].
      compute; reflexivity.
    - unfold bv_to_Z in Hbound.
      simpl in Hbound.
      rewrite bv_Z_roundtrip; [| lia | unfold RISCV32.XLEN;compute;reflexivity].
      split; [| assumption].
      pose proof (definitions.bv_unsigned_in_range _ pc) as [Hlo Hhi].
      lia.
  Qed.

  (** PC increment lemma for adding 4 twice (PC + 8). *)
  Lemma pc_add_8_unsigned (pc : definitions.bv RISCV32.XLEN) :
    (bv_to_Z pc + 8 < definitions.bv_modulus RISCV32.XLEN)%Z ->
    bv_to_Z
      (definitions.bv_add
        (definitions.bv_add pc (definitions.Z_to_bv RISCV32.XLEN 4))
        (definitions.Z_to_bv RISCV32.XLEN 4)) =
      bv_to_Z pc + 8.
  Proof.
    intros Hbound.
    assert (Hbound4 : (bv_to_Z pc + 4 < definitions.bv_modulus RISCV32.XLEN)%Z) by lia.
    (* Unfold the outer bv_add first *)
    rewrite definitions.bv_add_unsigned.
    rewrite definitions.bv_wrap_small.
    - (* Simplify the inner bv_add using pc_add_4_unsigned *)
      change (definitions.bv_unsigned (definitions.bv_add pc (definitions.Z_to_bv RISCV32.XLEN 4)))
        with (bv_to_Z (definitions.bv_add pc (definitions.Z_to_bv RISCV32.XLEN 4))).
      rewrite (pc_add_4_unsigned pc Hbound4).
      rewrite definitions.Z_to_bv_unsigned.
      rewrite definitions.bv_wrap_small; [lia| ].
      split; [lia |].
      compute; reflexivity.
    - (* Prove the bound for the outer wrap *)
      change (definitions.bv_unsigned (definitions.bv_add pc (definitions.Z_to_bv RISCV32.XLEN 4)))
        with (bv_to_Z (definitions.bv_add pc (definitions.Z_to_bv RISCV32.XLEN 4))).
      rewrite (pc_add_4_unsigned pc Hbound4).
      rewrite bv_Z_roundtrip; [| lia | unfold RISCV32.XLEN; compute; reflexivity].
      split.
      + pose proof (definitions.bv_unsigned_in_range _ pc) as [Hlo Hhi].
        unfold bv_to_Z in Hbound4.
        simpl.
        lia.
      + lia.
  Qed.

  (** PC increment lemma for PC + 12 (3 instructions). *)
  Lemma pc_add_12_unsigned (pc : definitions.bv RISCV32.XLEN) :
    (bv_to_Z pc + 12 < definitions.bv_modulus RISCV32.XLEN)%Z ->
    bv_to_Z
      (definitions.bv_add
        (definitions.bv_add
          (definitions.bv_add pc (definitions.Z_to_bv RISCV32.XLEN 4))
          (definitions.Z_to_bv RISCV32.XLEN 4))
        (definitions.Z_to_bv RISCV32.XLEN 4)) =
      bv_to_Z pc + 12.
  Proof.
    intros Hbound.
    assert (Hbound8 : (bv_to_Z pc + 8 < definitions.bv_modulus RISCV32.XLEN)%Z) by lia.
    rewrite definitions.bv_add_unsigned.
    rewrite definitions.bv_wrap_small.
    - change (definitions.bv_unsigned
                (definitions.bv_add
                   (definitions.bv_add pc (definitions.Z_to_bv RISCV32.XLEN 4))
                   (definitions.Z_to_bv RISCV32.XLEN 4)))
        with (bv_to_Z
                (definitions.bv_add
                   (definitions.bv_add pc (definitions.Z_to_bv RISCV32.XLEN 4))
                   (definitions.Z_to_bv RISCV32.XLEN 4))).
      rewrite (pc_add_8_unsigned pc Hbound8).
      rewrite definitions.Z_to_bv_unsigned.
      rewrite definitions.bv_wrap_small; [lia| ].
      split; [lia |].
      compute; reflexivity.
    - change (definitions.bv_unsigned
                (definitions.bv_add
                   (definitions.bv_add pc (definitions.Z_to_bv RISCV32.XLEN 4))
                   (definitions.Z_to_bv RISCV32.XLEN 4)))
        with (bv_to_Z
                (definitions.bv_add
                   (definitions.bv_add pc (definitions.Z_to_bv RISCV32.XLEN 4))
                   (definitions.Z_to_bv RISCV32.XLEN 4))).
      rewrite (pc_add_8_unsigned pc Hbound8).
      rewrite bv_Z_roundtrip; [| lia | unfold RISCV32.XLEN; compute; reflexivity].
      split.
      + pose proof (definitions.bv_unsigned_in_range _ pc) as [Hlo Hhi].
        unfold bv_to_Z.
        simpl.
        lia.
      + lia.
  Qed.

  (** PC increment lemma for PC + 16 (4 instructions). *)
  Lemma pc_add_16_unsigned (pc : definitions.bv RISCV32.XLEN) :
    (bv_to_Z pc + 16 < definitions.bv_modulus RISCV32.XLEN)%Z ->
    bv_to_Z
      (definitions.bv_add
        (definitions.bv_add
          (definitions.bv_add
            (definitions.bv_add pc (definitions.Z_to_bv RISCV32.XLEN 4))
            (definitions.Z_to_bv RISCV32.XLEN 4))
          (definitions.Z_to_bv RISCV32.XLEN 4))
        (definitions.Z_to_bv RISCV32.XLEN 4)) =
      bv_to_Z pc + 16.
  Proof.
    intros Hbound.
    assert (Hbound12 : (bv_to_Z pc + 12 < definitions.bv_modulus RISCV32.XLEN)%Z) by lia.
    rewrite definitions.bv_add_unsigned.
    rewrite definitions.bv_wrap_small.
    - change (definitions.bv_unsigned
                (definitions.bv_add
                   (definitions.bv_add
                      (definitions.bv_add pc (definitions.Z_to_bv RISCV32.XLEN 4))
                      (definitions.Z_to_bv RISCV32.XLEN 4))
                   (definitions.Z_to_bv RISCV32.XLEN 4)))
        with (bv_to_Z
                (definitions.bv_add
                   (definitions.bv_add
                      (definitions.bv_add pc (definitions.Z_to_bv RISCV32.XLEN 4))
                      (definitions.Z_to_bv RISCV32.XLEN 4))
                   (definitions.Z_to_bv RISCV32.XLEN 4))).
      rewrite (pc_add_12_unsigned pc Hbound12).
      rewrite definitions.Z_to_bv_unsigned.
      rewrite definitions.bv_wrap_small; [lia| ].
      split; [lia |].
      compute; reflexivity.
    - change (definitions.bv_unsigned
                (definitions.bv_add
                   (definitions.bv_add
                      (definitions.bv_add pc (definitions.Z_to_bv RISCV32.XLEN 4))
                      (definitions.Z_to_bv RISCV32.XLEN 4))
                   (definitions.Z_to_bv RISCV32.XLEN 4)))
        with (bv_to_Z
                (definitions.bv_add
                   (definitions.bv_add
                      (definitions.bv_add pc (definitions.Z_to_bv RISCV32.XLEN 4))
                      (definitions.Z_to_bv RISCV32.XLEN 4))
                   (definitions.Z_to_bv RISCV32.XLEN 4))).
      rewrite (pc_add_12_unsigned pc Hbound12).
      rewrite bv_Z_roundtrip; [| lia | unfold RISCV32.XLEN; compute; reflexivity].
      split.
      + pose proof (definitions.bv_unsigned_in_range _ pc) as [Hlo Hhi].
        unfold bv_to_Z.
        simpl.
        lia.
      + lia.
  Qed.

  (** PC increment lemma for PC + 20 (5 instructions). *)
  Lemma pc_add_20_unsigned (pc : definitions.bv RISCV32.XLEN) :
    (bv_to_Z pc + 20 < definitions.bv_modulus RISCV32.XLEN)%Z ->
    bv_to_Z
      (definitions.bv_add
        (definitions.bv_add
          (definitions.bv_add
            (definitions.bv_add
              (definitions.bv_add pc (definitions.Z_to_bv RISCV32.XLEN 4))
              (definitions.Z_to_bv RISCV32.XLEN 4))
            (definitions.Z_to_bv RISCV32.XLEN 4))
          (definitions.Z_to_bv RISCV32.XLEN 4))
        (definitions.Z_to_bv RISCV32.XLEN 4)) =
      bv_to_Z pc + 20.
  Proof.
    intros Hbound.
    assert (Hbound16 : (bv_to_Z pc + 16 < definitions.bv_modulus RISCV32.XLEN)%Z) by lia.
    rewrite definitions.bv_add_unsigned.
    rewrite definitions.bv_wrap_small.
    - change (definitions.bv_unsigned
                (definitions.bv_add
                   (definitions.bv_add
                      (definitions.bv_add
                         (definitions.bv_add pc (definitions.Z_to_bv RISCV32.XLEN 4))
                         (definitions.Z_to_bv RISCV32.XLEN 4))
                      (definitions.Z_to_bv RISCV32.XLEN 4))
                   (definitions.Z_to_bv RISCV32.XLEN 4)))
        with (bv_to_Z
                (definitions.bv_add
                   (definitions.bv_add
                      (definitions.bv_add
                         (definitions.bv_add pc (definitions.Z_to_bv RISCV32.XLEN 4))
                         (definitions.Z_to_bv RISCV32.XLEN 4))
                      (definitions.Z_to_bv RISCV32.XLEN 4))
                   (definitions.Z_to_bv RISCV32.XLEN 4))).
      rewrite (pc_add_16_unsigned pc Hbound16).
      rewrite definitions.Z_to_bv_unsigned.
      rewrite definitions.bv_wrap_small; [lia| ].
      split; [lia |].
      compute; reflexivity.
    - change (definitions.bv_unsigned
                (definitions.bv_add
                   (definitions.bv_add
                      (definitions.bv_add
                         (definitions.bv_add pc (definitions.Z_to_bv RISCV32.XLEN 4))
                         (definitions.Z_to_bv RISCV32.XLEN 4))
                      (definitions.Z_to_bv RISCV32.XLEN 4))
                   (definitions.Z_to_bv RISCV32.XLEN 4)))
        with (bv_to_Z
                (definitions.bv_add
                   (definitions.bv_add
                      (definitions.bv_add
                         (definitions.bv_add pc (definitions.Z_to_bv RISCV32.XLEN 4))
                         (definitions.Z_to_bv RISCV32.XLEN 4))
                      (definitions.Z_to_bv RISCV32.XLEN 4))
                   (definitions.Z_to_bv RISCV32.XLEN 4))).
      rewrite (pc_add_16_unsigned pc Hbound16).
      rewrite bv_Z_roundtrip; [| lia | unfold RISCV32.XLEN; compute; reflexivity].
      split.
      + pose proof (definitions.bv_unsigned_in_range _ pc) as [Hlo Hhi].
        unfold bv_to_Z.
        simpl.
        lia.
      + lia.
  Qed.

End PCFacts.

Section MemoryFacts.
  #[local] Existing Instance StdppBV.
  #[local] Existing Instance RiscVBaseRegs.

  (** ** Memory Lemmas

      These lemmas establish properties about memory reads. *)

  (** read_word only depends on memory field *)
  Lemma read_word_memory_eq : forall addr s1 s2,
    memory s1 = memory s2 ->
    RV32I_interp.vec_interp.read_word addr s1 = RV32I_interp.vec_interp.read_word addr s2.
  Proof.
    intros addr s1 s2 Hmem.
    unfold RV32I_interp.vec_interp.read_word.
    unfold register.get_mem_byte.
    simpl.
    rewrite Hmem.
    reflexivity.
  Qed.

End MemoryFacts.

End RiscVFacts.
