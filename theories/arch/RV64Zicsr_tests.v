(** RV64Zicsr Test Programs

    This module contains test programs for the RV64Zicsr extension (CSR operations),
    demonstrating CSRTYPE and CSRITYPE operations:
    CSRRW, CSRRS, CSRRC, CSRRWI, CSRRSI, CSRRCI
*)

Require Import RiscVITree.arch.RV64I.
Require Import RiscVITree.instruction.
Require Import RiscVITree.rv_encdec.encoder.
Require Import RiscVITree.rv_encdec.decoder.
Require Import RiscVITree.extensions.I.base_insts.
Require Import RiscVITree.extensions.Zicsr.base_insts.
Require Import RiscVITree.data.stdpp_impl.
Require Import RiscVITree.register.
Require Import RiscVITree.interpreter.
Require Import stdpp.bitvector.definitions.
From Stdlib Require Import Lists.List.
From Stdlib Require Import ZArith.

From ITree Require Import
     ITree
     Events.State
     Basics.Monad
     Core.ITreeDefinition
     Basics.Category
     Basics.Basics.

(* Import VMConfig for Sv39 mode *)
From RiscVITree.vmem Require Import VMConfig.

Import ListNotations.
Import CatNotations.
Local Open Scope N_scope.
Local Open Scope Z_scope.

Import RV64I_interp.state_mod.
Import RV64I_interp.events.

(** Combined event handler for ProcessorE +' VMemE *)
Definition combined_handler : (ProcessorE +' VMemE) ~> Monads.stateT state (itree void1) :=
  case_ RV64I_interp.processor_event_handler (@RV64I_interp.combined_vmem_handler Sv39 Sv39Config).

(** Load a list of instructions into memory starting at address 0 *)
Fixpoint load_instructions (instrs : list (definitions.bv 32)) (addr : Z) (s : state) : state :=
  match instrs with
  | [] => s
  | i :: rest =>
      let s' := RV64I_interp.vec_interp.write_word addr i s in
      load_instructions rest (addr + 4)%Z s'
  end.

(** Helper functions for immediate values *)
Definition imm12 (z : Z) : definitions.bv 12 := definitions.Z_to_bv 12 z.
Definition imm5 (z : Z) : definitions.bv 5 := definitions.Z_to_bv 5 z.

(** Define common registers *)
Definition x0 : RV64I_reg := ltac:(reg 0%nat).
Definition x1 : RV64I_reg := ltac:(reg 1%nat).
Definition x2 : RV64I_reg := ltac:(reg 2%nat).
Definition x3 : RV64I_reg := ltac:(reg 3%nat).
Definition x4 : RV64I_reg := ltac:(reg 4%nat).
Definition x5 : RV64I_reg := ltac:(reg 5%nat).
Definition x6 : RV64I_reg := ltac:(reg 6%nat).
Definition x7 : RV64I_reg := ltac:(reg 7%nat).

(** Well-known CSR addresses for testing *)
Definition CSR_MSCRATCH : definitions.bv 12 := imm12 0x340.

Definition XLEN := 64%N.

(** Helper values *)
Definition zero_val : definitions.bv XLEN := definitions.Z_to_bv XLEN 0.

(** Initial processor state with empty memory
    Note: priv = 3 (Machine mode) to allow CSR access *)
Definition base_state : state :=
  initial_regs
    zero_val  (* pc initial value *)
    zero_val  (* next_pc initial value *)
    (fun _ => zero_val)
    zero_val  (* zero register *)
    zero_val  (* satp initial value *)
    zero_val  (* mstatus initial value *)
    3%N.      (* priv initial value - Machine mode for CSR access *)

(** * Test Program 1: CSRRW - CSR Read/Write

    Tests CSRRW: atomically swap CSR with register value.
    Using mscratch (0x340) which is a general-purpose M-mode scratch register.

    Binary instructions:
    0x00000: ADDI   x1, x0, 42       (x1 = 42, value to write)
    0x00004: CSRRW  x2, mscratch, x1 (x2 = old mscratch (0), mscratch = 42)
    0x00008: CSRRW  x3, mscratch, x0 (x3 = mscratch (42), mscratch = 0)

    Expected results:
    - x1 = 42
    - x2 = 0 (old mscratch value)
    - x3 = 42 (mscratch after first CSRRW)
*)
Definition test_csrrw_instrs : list (definitions.bv 32) := [
  encode_rv64I (ITYPE _ (imm12 42) x0 x1 ADDI);
  encode_rv64I (CSRTYPE _ CSR_MSCRATCH x1 x2 CSRRW);
  encode_rv64I (CSRTYPE _ CSR_MSCRATCH x0 x3 CSRRW)
].

Definition initial_state_csrrw : state :=
  load_instructions test_csrrw_instrs 0 base_state.

Definition prog_csrrw := run_risc_program combined_handler unit (RV64I_step.loop 10) initial_state_csrrw.

Definition run_csrrw : option (state * unit) :=
  run_itree 100 prog_csrrw.

Lemma test_csrrw_results:
  forall s x, Some (s, x) = run_csrrw ->
    definitions.bv_unsigned (get_gp x1 s) = 42 /\
    definitions.bv_unsigned (get_gp x2 s) = 0 /\
    definitions.bv_unsigned (get_gp x3 s) = 42.
Proof.
  intros s x.
  destruct x.
  destruct s.
  vm_compute.
  intros H.
  inversion H.
  clear.
  repeat split; reflexivity.
Qed.

(** * Test Program 2: CSRRS - CSR Read and Set Bits

    Tests CSRRS: read CSR and set bits from register.

    Binary instructions:
    0x00000: ADDI   x1, x0, 0x0F     (x1 = 15, bits to set)
    0x00004: CSRRW  x0, mscratch, x0 (clear mscratch to 0)
    0x00008: CSRRS  x2, mscratch, x1 (x2 = 0, mscratch |= 15 = 15)
    0x0000C: ADDI   x3, x0, 0xF0     (x3 = 240, more bits to set)
    0x00010: CSRRS  x4, mscratch, x3 (x4 = 15, mscratch |= 240 = 255)
    0x00014: CSRRS  x5, mscratch, x0 (x5 = 255, read-only when rs1=x0)

    Expected results:
    - x1 = 15
    - x2 = 0 (old value before set)
    - x3 = 240
    - x4 = 15 (value after first set)
    - x5 = 255 (15 | 240)
*)
Definition test_csrrs_instrs : list (definitions.bv 32) := [
  encode_rv64I (ITYPE _ (imm12 0x0F) x0 x1 ADDI);
  encode_rv64I (CSRTYPE _ CSR_MSCRATCH x0 x0 CSRRW);
  encode_rv64I (CSRTYPE _ CSR_MSCRATCH x1 x2 CSRRS);
  encode_rv64I (ITYPE _ (imm12 0xF0) x0 x3 ADDI);
  encode_rv64I (CSRTYPE _ CSR_MSCRATCH x3 x4 CSRRS);
  encode_rv64I (CSRTYPE _ CSR_MSCRATCH x0 x5 CSRRS)
].

Definition initial_state_csrrs : state :=
  load_instructions test_csrrs_instrs 0 base_state.

Definition prog_csrrs := run_risc_program combined_handler unit (RV64I_step.loop 15) initial_state_csrrs.

Definition run_csrrs : option (state * unit) :=
  run_itree 200 prog_csrrs.

Lemma test_csrrs_results:
  forall s x, Some (s, x) = run_csrrs ->
    definitions.bv_unsigned (get_gp x1 s) = 15 /\
    definitions.bv_unsigned (get_gp x2 s) = 0 /\
    definitions.bv_unsigned (get_gp x3 s) = 240 /\
    definitions.bv_unsigned (get_gp x4 s) = 15 /\
    definitions.bv_unsigned (get_gp x5 s) = 255.
Proof.
  intros s x.
  destruct x.
  destruct s.
  vm_compute.
  intros H.
  inversion H.
  clear.
  repeat split; reflexivity.
Qed.

(** * Test Program 3: CSRRC - CSR Read and Clear Bits

    Tests CSRRC: read CSR and clear bits from register.

    Binary instructions:
    0x00000: ADDI   x1, x0, 0xFF     (x1 = 255, initial value)
    0x00004: CSRRW  x0, mscratch, x1 (mscratch = 255)
    0x00008: ADDI   x2, x0, 0x0F     (x2 = 15, bits to clear)
    0x0000C: CSRRC  x3, mscratch, x2 (x3 = 255, mscratch &= ~15 = 240)
    0x00010: CSRRS  x4, mscratch, x0 (x4 = 240, read current value)

    Expected results:
    - x1 = 255
    - x2 = 15
    - x3 = 255 (old value before clear)
    - x4 = 240 (255 & ~15)
*)
Definition test_csrrc_instrs : list (definitions.bv 32) := [
  encode_rv64I (ITYPE _ (imm12 0xFF) x0 x1 ADDI);
  encode_rv64I (CSRTYPE _ CSR_MSCRATCH x1 x0 CSRRW);
  encode_rv64I (ITYPE _ (imm12 0x0F) x0 x2 ADDI);
  encode_rv64I (CSRTYPE _ CSR_MSCRATCH x2 x3 CSRRC);
  encode_rv64I (CSRTYPE _ CSR_MSCRATCH x0 x4 CSRRS)
].

Definition initial_state_csrrc : state :=
  load_instructions test_csrrc_instrs 0 base_state.

Definition prog_csrrc := run_risc_program combined_handler unit (RV64I_step.loop 15) initial_state_csrrc.

Definition run_csrrc : option (state * unit) :=
  run_itree 200 prog_csrrc.

Lemma test_csrrc_results:
  forall s x, Some (s, x) = run_csrrc ->
    definitions.bv_unsigned (get_gp x1 s) = 255 /\
    definitions.bv_unsigned (get_gp x2 s) = 15 /\
    definitions.bv_unsigned (get_gp x3 s) = 255 /\
    definitions.bv_unsigned (get_gp x4 s) = 240.
Proof.
  intros s x.
  destruct x.
  destruct s.
  vm_compute.
  intros H.
  inversion H.
  clear.
  repeat split; reflexivity.
Qed.

(** * Test Program 4: CSRRWI/CSRRSI/CSRRCI - Immediate Variants

    Tests immediate variants of CSR instructions.

    Binary instructions:
    0x00000: CSRRWI x1, mscratch, 31  (x1 = 0, mscratch = 31)
    0x00004: CSRRSI x2, mscratch, 0   (x2 = 31, no change when uimm=0)
    0x00008: CSRRCI x3, mscratch, 15  (x3 = 31, mscratch &= ~15 = 16)
    0x0000C: CSRRSI x4, mscratch, 8   (x4 = 16, mscratch |= 8 = 24)
    0x00010: CSRRS  x5, mscratch, x0  (x5 = 24, final value)

    Expected results:
    - x1 = 0 (old value)
    - x2 = 31
    - x3 = 31 (before clear)
    - x4 = 16 (after clear)
    - x5 = 24 (16 | 8)
*)
Definition test_csri_instrs : list (definitions.bv 32) := [
  encode_rv64I (CSRITYPE _ CSR_MSCRATCH (imm5 31) x1 CSRRWI);
  encode_rv64I (CSRITYPE _ CSR_MSCRATCH (imm5 0) x2 CSRRSI);
  encode_rv64I (CSRITYPE _ CSR_MSCRATCH (imm5 15) x3 CSRRCI);
  encode_rv64I (CSRITYPE _ CSR_MSCRATCH (imm5 8) x4 CSRRSI);
  encode_rv64I (CSRTYPE _ CSR_MSCRATCH x0 x5 CSRRS)
].

Definition initial_state_csri : state :=
  load_instructions test_csri_instrs 0 base_state.

Definition prog_csri := run_risc_program combined_handler unit (RV64I_step.loop 15) initial_state_csri.

Definition run_csri : option (state * unit) :=
  run_itree 200 prog_csri.

Lemma test_csri_results:
  forall s x, Some (s, x) = run_csri ->
    definitions.bv_unsigned (get_gp x1 s) = 0 /\
    definitions.bv_unsigned (get_gp x2 s) = 31 /\
    definitions.bv_unsigned (get_gp x3 s) = 31 /\
    definitions.bv_unsigned (get_gp x4 s) = 16 /\
    definitions.bv_unsigned (get_gp x5 s) = 24.
Proof.
  intros s x.
  destruct x.
  destruct s.
  vm_compute.
  intros H.
  inversion H.
  clear.
  repeat split; reflexivity.
Qed.
