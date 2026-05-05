(** RV64M Test Programs

    This module contains test programs for RV64M instructions,
    demonstrating multiplication and division operations.
*)

Require Import RiscVITree.arch.RV64I.
Require Import RiscVITree.instruction.
Require Import RiscVITree.rv_encdec.encoder.
Require Import RiscVITree.extensions.I.base_insts.
Require Import RiscVITree.extensions.M.base_insts.
Require Import RiscVITree.data.stdpp_impl.
Require Import RiscVITree.register.
Require Import RiscVITree.interpreter.
Require Import stdpp.bitvector.definitions.
From Stdlib Require Import Lists.List.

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

(** Helper functions to convert Z to bitvector for immediate values *)
Definition imm12 (z : Z) : definitions.bv 12 := definitions.Z_to_bv 12 z.
Definition imm20 (z : Z) : definitions.bv 20 := definitions.Z_to_bv 20 z.

(** Define common registers *)
Definition x0 : RV64I_reg := ltac:(reg 0%nat).
Definition x1 : RV64I_reg := ltac:(reg 1%nat).
Definition x2 : RV64I_reg := ltac:(reg 2%nat).
Definition x3 : RV64I_reg := ltac:(reg 3%nat).
Definition x4 : RV64I_reg := ltac:(reg 4%nat).
Definition x5 : RV64I_reg := ltac:(reg 5%nat).
Definition x6 : RV64I_reg := ltac:(reg 6%nat).
Definition x7 : RV64I_reg := ltac:(reg 7%nat).
Definition x8 : RV64I_reg := ltac:(reg 8%nat).
Definition x9 : RV64I_reg := ltac:(reg 9%nat).
Definition x10 : RV64I_reg := ltac:(reg 10%nat).
Definition x11 : RV64I_reg := ltac:(reg 11%nat).
Definition x12 : RV64I_reg := ltac:(reg 12%nat).
Definition x13 : RV64I_reg := ltac:(reg 13%nat).
Definition x14 : RV64I_reg := ltac:(reg 14%nat).
Definition x15 : RV64I_reg := ltac:(reg 15%nat).

Definition XLEN := 64%N.

(** Helper values *)
Definition test_val : definitions.bv XLEN := definitions.Z_to_bv XLEN 5.
Definition zero_val : definitions.bv XLEN := definitions.Z_to_bv XLEN 0.

(** Initial processor state with empty memory *)
Definition base_state : state :=
  initial_regs
    zero_val  (* pc initial value *)
    zero_val  (* next_pc initial value *)
    (fun r =>
       if fin_eq r x1 then test_val
       else zero_val)
    zero_val  (* zero register *)
    zero_val  (* satp initial value *)
    zero_val  (* mstatus initial value *)
    0%N.      (* priv initial value - User mode *)

(** * Test Program 1: Basic MUL - Multiplication (lower XLEN bits)

    Tests MUL instruction:
    MUL rd, rs1, rs2  =>  rd = (rs1 * rs2)[XLEN-1:0]

    Binary instructions:
    0x00000: ADDI x1, x0, 7       (x1 = 7)
    0x00004: ADDI x2, x0, 6       (x2 = 6)
    0x00008: MUL  x3, x1, x2      (x3 = 7 * 6 = 42)
    0x0000C: ADDI x4, x0, -5      (x4 = -5)
    0x00010: MUL  x5, x1, x4      (x5 = 7 * (-5) = -35)

    Expected results:
    - x3 = 42
    - x5 = -35 (sign-extended to 64-bit)
*)
Definition test_mul_instrs : list (definitions.bv 32) := [
  encode_rv64I (ITYPE _ (imm12 7) x0 x1 ADDI);     (* ADDI x1, x0, 7 *)
  encode_rv64I (ITYPE _ (imm12 6) x0 x2 ADDI);     (* ADDI x2, x0, 6 *)
  encode_rv64I (MTYPE _ x1 x2 x3 MUL);             (* MUL  x3, x1, x2 *)
  encode_rv64I (ITYPE _ (imm12 (-5)) x0 x4 ADDI);  (* ADDI x4, x0, -5 *)
  encode_rv64I (MTYPE _ x1 x4 x5 MUL)              (* MUL  x5, x1, x4 *)
].

Definition initial_state_mul : state :=
  load_instructions test_mul_instrs 0 base_state.

Definition prog_mul := run_risc_program combined_handler unit (RV64I_step.loop 10) initial_state_mul.

Definition run_mul : option (state * unit) :=
  run_itree 100 prog_mul.

(* Note: bv_signed is slow under vm_compute, use bv_unsigned with two's complement.
   -35 as unsigned 64-bit = 2^64 - 35 = 18446744073709551581 *)
Lemma test_mul_results:
  forall s x, Some (s, x) = run_mul ->
    definitions.bv_unsigned (get_gp x3 s) = 42 /\
    definitions.bv_unsigned (get_gp x5 s) = 18446744073709551581.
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

(** * Test Program 2: DIV and REM - Division and Remainder

    Tests DIV and REM instructions:
    DIV rd, rs1, rs2  =>  rd = rs1 / rs2 (signed, toward zero)
    REM rd, rs1, rs2  =>  rd = rs1 % rs2 (signed)

    Binary instructions:
    0x00000: ADDI x1, x0, 100     (x1 = 100)
    0x00004: ADDI x2, x0, 7       (x2 = 7)
    0x00008: DIV  x3, x1, x2      (x3 = 100 / 7 = 14)
    0x0000C: REM  x4, x1, x2      (x4 = 100 % 7 = 2)
    0x00010: ADDI x5, x0, -100    (x5 = -100)
    0x00014: DIV  x6, x5, x2      (x6 = -100 / 7 = -14, toward zero)
    0x00018: REM  x7, x5, x2      (x7 = -100 % 7 = -2)

    Expected results:
    - x3 = 14
    - x4 = 2
    - x6 = -14
    - x7 = -2
*)
Definition test_div_rem_instrs : list (definitions.bv 32) := [
  encode_rv64I (ITYPE _ (imm12 100) x0 x1 ADDI);  (* ADDI x1, x0, 100 *)
  encode_rv64I (ITYPE _ (imm12 7) x0 x2 ADDI);    (* ADDI x2, x0, 7 *)
  encode_rv64I (MTYPE _ x1 x2 x3 DIV);            (* DIV  x3, x1, x2 *)
  encode_rv64I (MTYPE _ x1 x2 x4 REM);            (* REM  x4, x1, x2 *)
  encode_rv64I (ITYPE _ (imm12 (-100)) x0 x5 ADDI); (* ADDI x5, x0, -100 *)
  encode_rv64I (MTYPE _ x5 x2 x6 DIV);            (* DIV  x6, x5, x2 *)
  encode_rv64I (MTYPE _ x5 x2 x7 REM)             (* REM  x7, x5, x2 *)
].

Definition initial_state_div_rem : state :=
  load_instructions test_div_rem_instrs 0 base_state.

Definition prog_div_rem := run_risc_program combined_handler unit (RV64I_step.loop 12) initial_state_div_rem.

Definition run_div_rem : option (state * unit) :=
  run_itree 150 prog_div_rem.

(* -14 as unsigned 64-bit = 2^64 - 14 = 18446744073709551602
   -2 as unsigned 64-bit = 2^64 - 2 = 18446744073709551614 *)
Lemma test_div_rem_results:
  forall s x, Some (s, x) = run_div_rem ->
    definitions.bv_unsigned (get_gp x3 s) = 14 /\
    definitions.bv_unsigned (get_gp x4 s) = 2 /\
    definitions.bv_unsigned (get_gp x6 s) = 18446744073709551602 /\
    definitions.bv_unsigned (get_gp x7 s) = 18446744073709551614.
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

(** * Test Program 3: DIVU and REMU - Unsigned Division and Remainder

    Tests DIVU and REMU instructions:
    DIVU rd, rs1, rs2  =>  rd = rs1 / rs2 (unsigned)
    REMU rd, rs1, rs2  =>  rd = rs1 % rs2 (unsigned)

    Binary instructions:
    0x00000: ADDI x1, x0, 100     (x1 = 100)
    0x00004: ADDI x2, x0, 7       (x2 = 7)
    0x00008: DIVU x3, x1, x2      (x3 = 100 / 7 = 14)
    0x0000C: REMU x4, x1, x2      (x4 = 100 % 7 = 2)

    Expected results:
    - x3 = 14
    - x4 = 2
*)
Definition test_divu_remu_instrs : list (definitions.bv 32) := [
  encode_rv64I (ITYPE _ (imm12 100) x0 x1 ADDI);  (* ADDI x1, x0, 100 *)
  encode_rv64I (ITYPE _ (imm12 7) x0 x2 ADDI);    (* ADDI x2, x0, 7 *)
  encode_rv64I (MTYPE _ x1 x2 x3 DIVU);           (* DIVU x3, x1, x2 *)
  encode_rv64I (MTYPE _ x1 x2 x4 REMU)            (* REMU x4, x1, x2 *)
].

Definition initial_state_divu_remu : state :=
  load_instructions test_divu_remu_instrs 0 base_state.

Definition prog_divu_remu := run_risc_program combined_handler unit (RV64I_step.loop 8) initial_state_divu_remu.

Definition run_divu_remu : option (state * unit) :=
  run_itree 100 prog_divu_remu.

Lemma test_divu_remu_results:
  forall s x, Some (s, x) = run_divu_remu ->
    definitions.bv_unsigned (get_gp x3 s) = 14 /\
    definitions.bv_unsigned (get_gp x4 s) = 2.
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

(** * Test Program 4: Division by Zero

    Tests division by zero behavior:
    - DIV by zero returns -1 (all ones)
    - DIVU by zero returns MAX_UINT (all ones)
    - REM by zero returns dividend
    - REMU by zero returns dividend

    Binary instructions:
    0x00000: ADDI x1, x0, 42      (x1 = 42, dividend)
    0x00004: ADD  x2, x0, x0      (x2 = 0, divisor)
    0x00008: DIV  x3, x1, x2      (x3 = 42 / 0 = -1)
    0x0000C: DIVU x4, x1, x2      (x4 = 42 / 0 = MAX_UINT)
    0x00010: REM  x5, x1, x2      (x5 = 42 % 0 = 42)
    0x00014: REMU x6, x1, x2      (x6 = 42 % 0 = 42)

    Expected results:
    - x3 = -1 (= 0xFFFFFFFFFFFFFFFF)
    - x4 = MAX_UINT (= 0xFFFFFFFFFFFFFFFF)
    - x5 = 42
    - x6 = 42
*)
Definition test_div_zero_instrs : list (definitions.bv 32) := [
  encode_rv64I (ITYPE _ (imm12 42) x0 x1 ADDI);   (* ADDI x1, x0, 42 *)
  encode_rv64I (RTYPE _ x0 x0 x2 ADD);            (* ADD  x2, x0, x0 *)
  encode_rv64I (MTYPE _ x1 x2 x3 DIV);            (* DIV  x3, x1, x2 *)
  encode_rv64I (MTYPE _ x1 x2 x4 DIVU);           (* DIVU x4, x1, x2 *)
  encode_rv64I (MTYPE _ x1 x2 x5 REM);            (* REM  x5, x1, x2 *)
  encode_rv64I (MTYPE _ x1 x2 x6 REMU)            (* REMU x6, x1, x2 *)
].

Definition initial_state_div_zero : state :=
  load_instructions test_div_zero_instrs 0 base_state.

Definition prog_div_zero := run_risc_program combined_handler unit (RV64I_step.loop 10) initial_state_div_zero.

Definition run_div_zero : option (state * unit) :=
  run_itree 100 prog_div_zero.

(* -1 as unsigned 64-bit = 2^64 - 1 = 18446744073709551615 (MAX_UINT) *)
Lemma test_div_zero_results:
  forall s x, Some (s, x) = run_div_zero ->
    definitions.bv_unsigned (get_gp x3 s) = 18446744073709551615 /\
    definitions.bv_unsigned (get_gp x4 s) = 18446744073709551615 /\
    definitions.bv_unsigned (get_gp x5 s) = 42 /\
    definitions.bv_unsigned (get_gp x6 s) = 42.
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

(** * Test Program 5: MULW, DIVW, REMW - 32-bit Word Operations (RV64M)

    Tests RV64M word operations:
    MULW  rd, rs1, rs2  =>  rd = sign_extend((rs1[31:0] * rs2[31:0])[31:0])
    DIVW  rd, rs1, rs2  =>  rd = sign_extend(rs1[31:0] / rs2[31:0])
    REMW  rd, rs1, rs2  =>  rd = sign_extend(rs1[31:0] % rs2[31:0])

    Binary instructions:
    0x00000: ADDI  x1, x0, 100    (x1 = 100)
    0x00004: ADDI  x2, x0, 7      (x2 = 7)
    0x00008: MULW  x3, x1, x2     (x3 = sign_extend_64((100 * 7)[31:0]) = 700)
    0x0000C: DIVW  x4, x1, x2     (x4 = sign_extend_64(100 / 7) = 14)
    0x00010: REMW  x5, x1, x2     (x5 = sign_extend_64(100 % 7) = 2)
    0x00014: DIVUW x6, x1, x2     (x6 = sign_extend_64(100 / 7 unsigned) = 14)
    0x00018: REMUW x7, x1, x2     (x7 = sign_extend_64(100 % 7 unsigned) = 2)

    Expected results:
    - x3 = 700
    - x4 = 14
    - x5 = 2
    - x6 = 14
    - x7 = 2
*)
Definition test_mtype_w_instrs : list (definitions.bv 32) := [
  encode_rv64I (ITYPE _ (imm12 100) x0 x1 ADDI);  (* ADDI  x1, x0, 100 *)
  encode_rv64I (ITYPE _ (imm12 7) x0 x2 ADDI);    (* ADDI  x2, x0, 7 *)
  encode_rv64I (MTYPEW _ x1 x2 x3 MULW);          (* MULW  x3, x1, x2 *)
  encode_rv64I (MTYPEW _ x1 x2 x4 DIVW);          (* DIVW  x4, x1, x2 *)
  encode_rv64I (MTYPEW _ x1 x2 x5 REMW);          (* REMW  x5, x1, x2 *)
  encode_rv64I (MTYPEW _ x1 x2 x6 DIVUW);         (* DIVUW x6, x1, x2 *)
  encode_rv64I (MTYPEW _ x1 x2 x7 REMUW)          (* REMUW x7, x1, x2 *)
].

Definition initial_state_mtype_w : state :=
  load_instructions test_mtype_w_instrs 0 base_state.

Definition prog_mtype_w := run_risc_program combined_handler unit (RV64I_step.loop 12) initial_state_mtype_w.

Definition run_mtype_w : option (state * unit) :=
  run_itree 150 prog_mtype_w.

Lemma test_mtype_w_results:
  forall s x, Some (s, x) = run_mtype_w ->
    definitions.bv_unsigned (get_gp x3 s) = 700 /\
    definitions.bv_unsigned (get_gp x4 s) = 14 /\
    definitions.bv_unsigned (get_gp x5 s) = 2 /\
    definitions.bv_unsigned (get_gp x6 s) = 14 /\
    definitions.bv_unsigned (get_gp x7 s) = 2.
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
