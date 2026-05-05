(** Correctness Lemmas for A Extension Instructions

    This module provides correctness lemmas for the RISC-V A extension,
    focusing on LR (Load-Reserved) and SC (Store-Conditional) operations.

    Key properties:
    - Reservation semantics: LR sets, SC clears
    - SC success/failure conditions
    - Reservation state invariants
*)

From ITree Require Import
  ITree
  Basics.Monad
  Basics.Category
  Basics.Basics
  Core.ITreeDefinition
  Eq.Eqit
  Events.State.

From RiscVITree Require Import arch.
From RiscVITree Require Import data.
From RiscVITree Require Import data.stdpp_impl.
From RiscVITree Require Import events.
From RiscVITree Require Import interpreter.
From RiscVITree Require Import register.base.
From RiscVITree Require Import extensions.A.base_insts.
Import ITreeNotations.
Import CatNotations.

From Stdlib Require Import ZArith Bool.
Require stdpp.prelude.

Local Open Scope Z_scope.

(** * Reservation State Lemmas

    These lemmas establish the basic properties of reservation
    state operations: set, check, and clear.
*)

Module ReservationLemmas (Import a : config).

  Module Import st := register.base.State a.

  Section ReservationProps.
    Existing Instance StdppBV.

    (** reservation field after set_reservation *)
    Lemma reservation_set_reservation : forall (addr : Z) (width : WIDTH) (s : state),
      reservation (set_reservation addr width s) = Some (addr, width).
    Proof.
      intros.
      unfold set_reservation.
      simpl.
      reflexivity.
    Qed.

    (** Setting a reservation makes check_reservation return true for that address/width.
        Only Word and Doubleword are valid widths for LR/SC. *)
    Lemma set_reservation_valid : forall (addr : Z) (width : WIDTH) (s : state),
      (width = arch.Word \/ width = arch.Doubleword) ->
      check_reservation addr width (set_reservation addr width s) = true.
    Proof.
      intros addr width s Hwidth.
      unfold check_reservation.
      rewrite reservation_set_reservation.
      rewrite Z.eqb_refl.
      destruct Hwidth.
      - simpl.
        rewrite H.
        reflexivity.
      - simpl.
        rewrite H.
        reflexivity.
    Qed.
    
    (** Clearing a reservation makes check_reservation return false *)
    Lemma clear_reservation_invalid : forall (addr : Z) (width : WIDTH) (s : state),
      check_reservation addr width (clear_reservation s) = false.
    Proof.
      intros addr width s.
      unfold check_reservation, clear_reservation.
      simpl.
      reflexivity.
    Qed.

    (** check_reservation is false for a different address *)
    Lemma check_reservation_diff_addr : forall (addr1 addr2 : Z) (width : WIDTH) (s : state),
      addr1 <> addr2 ->
      check_reservation addr2 width (set_reservation addr1 width s) = false.
    Proof.
      intros addr1 addr2 width s Hneq.
      unfold check_reservation, set_reservation.
      simpl.
      apply Z.eqb_neq in Hneq.
      rewrite Z.eqb_sym, Hneq.
      destruct width.
      reflexivity.
      reflexivity.
      reflexivity.
      reflexivity.
    Qed.

    (** check_reservation is false for a different width *)
    Lemma check_reservation_diff_width : forall (addr : Z) (w1 w2 : WIDTH) (s : state),
      (match w1, w2 with
       | arch.Word, arch.Word => False
       | arch.Doubleword, arch.Doubleword => False
       | _, _ => True
       end) ->
      check_reservation addr w2 (set_reservation addr w1 s) = false.
    Proof.
      intros addr w1 w2 s Hdiff.
      unfold check_reservation, set_reservation.
      simpl.
      rewrite Z.eqb_refl.
      destruct w1, w2; try reflexivity; contradiction.
    Qed.

    (** No reservation in initial state *)
    Lemma initial_no_reservation : forall pc_init next_pc_init gp_init zero_init
                                          satp_init mstatus_init priv_init
                                          (addr : Z) (width : WIDTH),
      check_reservation addr width
        (initial_regs pc_init next_pc_init gp_init zero_init
                      satp_init mstatus_init priv_init) = false.
    Proof.
      intros.
      unfold check_reservation, initial_regs.
      simpl.
      reflexivity.
    Qed.

    (** get_reservation after set_reservation *)
    Lemma get_set_reservation : forall (addr : Z) (width : WIDTH) (s : state),
      get_reservation (set_reservation addr width s) = Some (addr, width).
    Proof.
      intros.
      unfold get_reservation, set_reservation.
      simpl.
      reflexivity.
    Qed.

    (** get_reservation after clear_reservation *)
    Lemma get_clear_reservation : forall (s : state),
      get_reservation (clear_reservation s) = None.
    Proof.
      intros.
      unfold get_reservation, clear_reservation.
      simpl.
      reflexivity.
    Qed.

    (** Reservation operations preserve other state components *)
    Lemma set_reservation_preserves_pc : forall (addr : Z) (width : WIDTH) (s : state),
      pc (set_reservation addr width s) = pc s.
    Proof.
      intros. unfold set_reservation. simpl. reflexivity.
    Qed.

    Lemma set_reservation_preserves_gp_regs : forall (addr : Z) (width : WIDTH) (s : state),
      gp_regs (set_reservation addr width s) = gp_regs s.
    Proof.
      intros. unfold set_reservation. simpl. reflexivity.
    Qed.

    Lemma set_reservation_preserves_memory : forall (addr : Z) (width : WIDTH) (s : state),
      memory (set_reservation addr width s) = memory s.
    Proof.
      intros. unfold set_reservation. simpl. reflexivity.
    Qed.

    Lemma clear_reservation_preserves_pc : forall (s : state),
      pc (clear_reservation s) = pc s.
    Proof.
      intros. unfold clear_reservation. simpl. reflexivity.
    Qed.

    Lemma clear_reservation_preserves_gp_regs : forall (s : state),
      gp_regs (clear_reservation s) = gp_regs s.
    Proof.
      intros. unfold clear_reservation. simpl. reflexivity.
    Qed.

    Lemma clear_reservation_preserves_memory : forall (s : state),
      memory (clear_reservation s) = memory s.
    Proof.
      intros. unfold clear_reservation. simpl. reflexivity.
    Qed.

  End ReservationProps.

End ReservationLemmas.

(** * LR/SC Semantic Properties

    High-level properties about LR and SC instruction semantics.
    These properties are stated in terms of the event semantics
    defined in base_insts.v.
*)

Section LR_SC_Properties.

  (** Property: LR sets reservation on the accessed address

      When exec_LR executes successfully:
      1. The value at address is loaded into rd
      2. A reservation is set on the address with the specified width
      3. Subsequent SC to the same address/width should succeed

      This property follows from the VMemRead event with res=true
      being handled by pmem_event_handler which calls set_reservation.
  *)

  (** Property: SC clears reservation regardless of success

      When exec_SC executes:
      1. If reservation matches (addr, width): write succeeds, rd=0
      2. If reservation doesn't match: write fails, rd=1
      3. In both cases, reservation is cleared

      This property follows from pmem_event_handler always calling
      clear_reservation when res=true on a write.
  *)

  (** Property: SC fails without prior LR

      If the reservation is None (no prior LR or cleared by
      another operation), SC will fail and return 1 in rd.

      This follows from check_reservation returning false when
      reservation is None.
  *)

  (** Property: SC fails with mismatched address

      If SC is issued to a different address than the LR that
      set the reservation, the SC will fail.

      This follows from check_reservation comparing addresses
      and returning false on mismatch.
  *)

  (** Property: SC fails with mismatched width

      If SC is issued with a different width than the LR
      (e.g., LR.W followed by SC.D), the SC will fail.

      This follows from check_reservation comparing widths
      and only accepting Word/Word or Doubleword/Doubleword matches.
  *)

End LR_SC_Properties.

(** * Bidirectional Lemmas for check_reservation *)

Module CheckReservationLemmas (Import a : config).
  Module Import st := base.State a.

  Section CheckProps.
    Existing Instance StdppBV.

    (** check_reservation true implies reservation matches *)
    Lemma check_reservation_true_spec : forall (addr : Z) (width : WIDTH) (s : state),
      check_reservation addr width s = true ->
      exists res_addr res_width,
        reservation s = Some (res_addr, res_width) /\
        addr = res_addr /\
        match width, res_width with
        | arch.Word, arch.Word => True
        | arch.Doubleword, arch.Doubleword => True
        | _, _ => False
        end.
    Proof.
      intros addr width s H.
      unfold check_reservation in H.
      destruct (reservation s) as [[res_addr res_width]|] eqn:Hres.
      - exists res_addr, res_width.
        split. { reflexivity. }
        apply andb_prop in H.
        destruct H as [Haddr Hwidth].
        apply Z.eqb_eq in Haddr.
        split. { assumption. }
        destruct width, res_width; try discriminate Hwidth; trivial.
      - discriminate H.
    Qed.

    (** check_reservation false means no matching reservation *)
    Lemma check_reservation_false_spec : forall (addr : Z) (width : WIDTH) (s : state),
      check_reservation addr width s = false ->
      reservation s = None \/
      (exists res_addr res_width,
         reservation s = Some (res_addr, res_width) /\
         (addr <> res_addr \/
          match width, res_width with
          | arch.Word, arch.Word => False
          | arch.Doubleword, arch.Doubleword => False
          | _, _ => True
          end)).
    Proof.
      intros addr width s H.
      unfold check_reservation in H.
      destruct (reservation s) as [[res_addr res_width]|] eqn:Hres.
      - right.
        exists res_addr, res_width.
        split. { reflexivity. }
        apply andb_false_iff in H.
        destruct H as [Haddr | Hwidth].
        + left.
          apply Z.eqb_neq in Haddr.
          assumption.
        + right.
          destruct width, res_width; try discriminate Hwidth; trivial.
      - left. reflexivity.
    Qed.

  End CheckProps.

End CheckReservationLemmas.

