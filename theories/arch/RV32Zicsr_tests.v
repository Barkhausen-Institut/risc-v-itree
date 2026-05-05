(** RV32Zicsr Test Programs

    This module contains test programs for the RV32Zicsr extension (CSR operations),
    demonstrating CSRTYPE and CSRITYPE operations:
    CSRRW, CSRRS, CSRRC, CSRRWI, CSRRSI, CSRRCI
*)

Require Import RiscVITree.arch.RV32I.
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

(* Import VMConfig for Sv32 mode *)
From RiscVITree.vmem Require Import VMConfig.

Import ListNotations.
Import CatNotations.
Local Open Scope N_scope.
Local Open Scope Z_scope.

Import RV32I_interp.state_mod.
Import RV32I_interp.events.

(** Combined event handler for ProcessorE +' VMemE *)
Definition combined_handler : (ProcessorE +' VMemE) ~> Monads.stateT state (itree void1) :=
  case_ RV32I_interp.processor_event_handler (@RV32I_interp.combined_vmem_handler Sv32 Sv32Config).

(** Load a list of instructions into memory starting at address 0 *)
Fixpoint load_instructions (instrs : list (definitions.bv 32)) (addr : Z) (s : state) : state :=
  match instrs with
  | [] => s
  | i :: rest =>
      let s' := RV32I_interp.vec_interp.write_word addr i s in
      load_instructions rest (addr + 4)%Z s'
  end.

(** Helper functions for immediate values *)
Definition imm12 (z : Z) : definitions.bv 12 := definitions.Z_to_bv 12 z.
Definition imm5 (z : Z) : definitions.bv 5 := definitions.Z_to_bv 5 z.

(** Define common registers *)
Definition x0 : RV32I_reg := ltac:(reg 0%nat).
Definition x1 : RV32I_reg := ltac:(reg 1%nat).
Definition x2 : RV32I_reg := ltac:(reg 2%nat).
Definition x3 : RV32I_reg := ltac:(reg 3%nat).
Definition x4 : RV32I_reg := ltac:(reg 4%nat).
Definition x5 : RV32I_reg := ltac:(reg 5%nat).
Definition x6 : RV32I_reg := ltac:(reg 6%nat).
Definition x7 : RV32I_reg := ltac:(reg 7%nat).

(** Well-known CSR addresses for testing *)
Definition CSR_MSCRATCH : definitions.bv 12 := imm12 0x340.

Definition XLEN := 32%N.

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
  encode_rv32I (ITYPE _ (imm12 42) x0 x1 ADDI);
  encode_rv32I (CSRTYPE _ CSR_MSCRATCH x1 x2 CSRRW);
  encode_rv32I (CSRTYPE _ CSR_MSCRATCH x0 x3 CSRRW)
].

Definition initial_state_csrrw : state :=
  load_instructions test_csrrw_instrs 0 base_state.

Definition prog_csrrw := run_risc_program combined_handler unit (RV32I_step.loop 10) initial_state_csrrw.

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
  encode_rv32I (ITYPE _ (imm12 0x0F) x0 x1 ADDI);
  encode_rv32I (CSRTYPE _ CSR_MSCRATCH x0 x0 CSRRW);
  encode_rv32I (CSRTYPE _ CSR_MSCRATCH x1 x2 CSRRS);
  encode_rv32I (ITYPE _ (imm12 0xF0) x0 x3 ADDI);
  encode_rv32I (CSRTYPE _ CSR_MSCRATCH x3 x4 CSRRS);
  encode_rv32I (CSRTYPE _ CSR_MSCRATCH x0 x5 CSRRS)
].

Definition initial_state_csrrs : state :=
  load_instructions test_csrrs_instrs 0 base_state.

Definition prog_csrrs := run_risc_program combined_handler unit (RV32I_step.loop 15) initial_state_csrrs.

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
  encode_rv32I (ITYPE _ (imm12 0xFF) x0 x1 ADDI);
  encode_rv32I (CSRTYPE _ CSR_MSCRATCH x1 x0 CSRRW);
  encode_rv32I (ITYPE _ (imm12 0x0F) x0 x2 ADDI);
  encode_rv32I (CSRTYPE _ CSR_MSCRATCH x2 x3 CSRRC);
  encode_rv32I (CSRTYPE _ CSR_MSCRATCH x0 x4 CSRRS)
].

Definition initial_state_csrrc : state :=
  load_instructions test_csrrc_instrs 0 base_state.

Definition prog_csrrc := run_risc_program combined_handler unit (RV32I_step.loop 15) initial_state_csrrc.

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
  encode_rv32I (CSRITYPE _ CSR_MSCRATCH (imm5 31) x1 CSRRWI);
  encode_rv32I (CSRITYPE _ CSR_MSCRATCH (imm5 0) x2 CSRRSI);
  encode_rv32I (CSRITYPE _ CSR_MSCRATCH (imm5 15) x3 CSRRCI);
  encode_rv32I (CSRITYPE _ CSR_MSCRATCH (imm5 8) x4 CSRRSI);
  encode_rv32I (CSRTYPE _ CSR_MSCRATCH x0 x5 CSRRS)
].

Definition initial_state_csri : state :=
  load_instructions test_csri_instrs 0 base_state.

Definition prog_csri := run_risc_program combined_handler unit (RV32I_step.loop 15) initial_state_csri.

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

(** * Test Program 5: MRET - Machine Return
    Tests MRET: return from machine-mode trap handler.

    Setup:
    - Set MEPC to return address (0x100)
    - Set mstatus with MPP=0 (User), MPIE=1, MIE=1
      Note: Using 0x88 (MPIE=1, MIE=1) which fits in 12-bit signed immediate

    Binary instructions:
    0x00000: ADDI   x1, x0, 0x100    (x1 = 256, return address)
    0x00004: CSRRW  x0, mepc, x1     (mepc = 256)
    0x00008: ADDI   x2, x0, 0x88     (x2 = mstatus bits: MPIE=1, MIE=1)
    0x0000C: CSRRW  x0, mstatus, x2  (mstatus = 0x88)
    0x00010: MRET                    (return to mepc, update mstatus)

    Expected results after MRET:
    - next_pc = 256 (MEPC value)
    - priv = 0 (MPP was 0, User mode)
    - mstatus updated: MIE=1 (was MPIE), MPIE=1, MPP=0
*)
Definition CSR_MEPC_ADDR : definitions.bv 12 := imm12 0x341.
Definition CSR_MSTATUS_ADDR : definitions.bv 12 := imm12 0x300.

Definition test_mret_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv32I (CSRTYPE _ CSR_MEPC_ADDR x1 x0 CSRRW);
  encode_rv32I (ITYPE _ (imm12 0x88) x0 x2 ADDI);
  encode_rv32I (CSRTYPE _ CSR_MSTATUS_ADDR x2 x0 CSRRW);
  encode_rv32I (MRET _)
].

Definition initial_state_mret : state :=
  load_instructions test_mret_instrs 0 base_state.

Definition prog_mret := run_risc_program combined_handler unit (RV32I_step.loop 15) initial_state_mret.

Definition run_mret : option (state * unit) :=
  run_itree 200 prog_mret.

Lemma test_mret_results:
  forall s x, Some (s, x) = run_mret ->
    definitions.bv_unsigned (get_gp x1 s) = 256 /\
    definitions.bv_unsigned (get_gp x2 s) = 136 /\  (* 0x88 *)
    definitions.bv_unsigned (get_next_pc s) = 256 /\  (* MEPC value *)
    get_priv s = 0%N.  (* MPP was 0, User mode *)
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

(** * Test Program 6: CSRRW Comprehensive Test

    Tests multiple CSRRW operations with different values to ensure
    proper read/write semantics.

    Binary instructions:
    0x00000: ADDI   x1, x0, 0x123    (x1 = 0x123)
    0x00004: CSRRW  x2, mscratch, x1 (x2 = 0, mscratch = 0x123)
    0x00008: ADDI   x3, x0, 0x456    (x3 = 0x456)
    0x0000C: CSRRW  x4, mscratch, x3 (x4 = 0x123, mscratch = 0x456)
    0x00010: CSRRW  x5, mscratch, x0 (x5 = 0x456, mscratch = 0)
    0x00014: CSRRW  x6, mscratch, x0 (x6 = 0, verify mscratch is now 0)

    Expected results:
    - x1 = 0x123
    - x2 = 0 (initial mscratch value)
    - x3 = 0x456
    - x4 = 0x123 (mscratch after first write)
    - x5 = 0x456 (mscratch after second write)
    - x6 = 0 (mscratch after writing 0)
*)
Definition test_csrrw_comprehensive_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 0x123) x0 x1 ADDI);
  encode_rv32I (CSRTYPE _ CSR_MSCRATCH x1 x2 CSRRW);
  encode_rv32I (ITYPE _ (imm12 0x456) x0 x3 ADDI);
  encode_rv32I (CSRTYPE _ CSR_MSCRATCH x3 x4 CSRRW);
  encode_rv32I (CSRTYPE _ CSR_MSCRATCH x0 x5 CSRRW);
  encode_rv32I (CSRTYPE _ CSR_MSCRATCH x0 x6 CSRRW)
].

Definition initial_state_csrrw_comprehensive : state :=
  load_instructions test_csrrw_comprehensive_instrs 0 base_state.

Definition prog_csrrw_comprehensive := run_risc_program combined_handler unit (RV32I_step.loop 15) initial_state_csrrw_comprehensive.

Definition run_csrrw_comprehensive : option (state * unit) :=
  run_itree 200 prog_csrrw_comprehensive.

Lemma test_csrrw_comprehensive_results:
  forall s x, Some (s, x) = run_csrrw_comprehensive ->
    definitions.bv_unsigned (get_gp x1 s) = 0x123 /\
    definitions.bv_unsigned (get_gp x2 s) = 0 /\
    definitions.bv_unsigned (get_gp x3 s) = 0x456 /\
    definitions.bv_unsigned (get_gp x4 s) = 0x123 /\
    definitions.bv_unsigned (get_gp x5 s) = 0x456 /\
    definitions.bv_unsigned (get_gp x6 s) = 0.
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

(** * Test Program 7: CSRRWI Comprehensive Test

    Tests CSRRWI with various 5-bit immediate values (0-31).

    Binary instructions:
    0x00000: CSRRWI x1, mscratch, 0   (x1 = 0, mscratch = 0)
    0x00004: CSRRWI x2, mscratch, 15  (x2 = 0, mscratch = 15)
    0x00008: CSRRWI x3, mscratch, 31  (x3 = 15, mscratch = 31)
    0x0000C: CSRRWI x4, mscratch, 1   (x4 = 31, mscratch = 1)
    0x00010: CSRRWI x5, mscratch, 16  (x5 = 1, mscratch = 16)
    0x00014: CSRRS  x6, mscratch, x0  (x6 = 16, read final value)

    Expected results:
    - x1 = 0 (initial mscratch value)
    - x2 = 0 (mscratch after writing 0)
    - x3 = 15 (mscratch after writing 15)
    - x4 = 31 (mscratch after writing 31)
    - x5 = 1 (mscratch after writing 1)
    - x6 = 16 (final mscratch value)
*)
Definition test_csrrwi_comprehensive_instrs : list (definitions.bv 32) := [
  encode_rv32I (CSRITYPE _ CSR_MSCRATCH (imm5 0) x1 CSRRWI);
  encode_rv32I (CSRITYPE _ CSR_MSCRATCH (imm5 15) x2 CSRRWI);
  encode_rv32I (CSRITYPE _ CSR_MSCRATCH (imm5 31) x3 CSRRWI);
  encode_rv32I (CSRITYPE _ CSR_MSCRATCH (imm5 1) x4 CSRRWI);
  encode_rv32I (CSRITYPE _ CSR_MSCRATCH (imm5 16) x5 CSRRWI);
  encode_rv32I (CSRTYPE _ CSR_MSCRATCH x0 x6 CSRRS)
].

Definition initial_state_csrrwi_comprehensive : state :=
  load_instructions test_csrrwi_comprehensive_instrs 0 base_state.

Definition prog_csrrwi_comprehensive := run_risc_program combined_handler unit (RV32I_step.loop 15) initial_state_csrrwi_comprehensive.

Definition run_csrrwi_comprehensive : option (state * unit) :=
  run_itree 200 prog_csrrwi_comprehensive.

Lemma test_csrrwi_comprehensive_results:
  forall s x, Some (s, x) = run_csrrwi_comprehensive ->
    definitions.bv_unsigned (get_gp x1 s) = 0 /\
    definitions.bv_unsigned (get_gp x2 s) = 0 /\
    definitions.bv_unsigned (get_gp x3 s) = 15 /\
    definitions.bv_unsigned (get_gp x4 s) = 31 /\
    definitions.bv_unsigned (get_gp x5 s) = 1 /\
    definitions.bv_unsigned (get_gp x6 s) = 16.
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

(** * Test Program 8: CSRRW with Large Values

    Tests CSRRW with larger values (using LUI + ADDI pattern).

    Binary instructions:
    0x00000: LUI    x1, 0xABCDE       (x1 = 0xABCDE000)
    0x00004: ADDI   x1, x1, 0x123     (x1 = 0xABCDE123)
    0x00008: CSRRW  x2, mscratch, x1  (x2 = 0, mscratch = 0xABCDE123)
    0x0000C: CSRRW  x3, mscratch, x0  (x3 = 0xABCDE123)

    Expected results:
    - x1 = 0xABCDE123
    - x2 = 0 (initial mscratch)
    - x3 = 0xABCDE123 (verify large value was stored correctly)
*)
Definition test_csrrw_large_instrs : list (definitions.bv 32) := [
  encode_rv32I (UTYPE _ (definitions.Z_to_bv 20 0xABCDE) x1 LUI);
  encode_rv32I (ITYPE _ (imm12 0x123) x1 x1 ADDI);
  encode_rv32I (CSRTYPE _ CSR_MSCRATCH x1 x2 CSRRW);
  encode_rv32I (CSRTYPE _ CSR_MSCRATCH x0 x3 CSRRW)
].

Definition initial_state_csrrw_large : state :=
  load_instructions test_csrrw_large_instrs 0 base_state.

Definition prog_csrrw_large := run_risc_program combined_handler unit (RV32I_step.loop 10) initial_state_csrrw_large.

Definition run_csrrw_large : option (state * unit) :=
  run_itree 200 prog_csrrw_large.

Lemma test_csrrw_large_results:
  forall s x, Some (s, x) = run_csrrw_large ->
    definitions.bv_unsigned (get_gp x1 s) = 0xABCDE123 /\
    definitions.bv_unsigned (get_gp x2 s) = 0 /\
    definitions.bv_unsigned (get_gp x3 s) = 0xABCDE123.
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
