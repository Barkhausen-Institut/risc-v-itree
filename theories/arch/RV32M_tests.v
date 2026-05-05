(** RV32M Test Programs

    This module contains test programs for the RV32M extension (multiplication
    and division instructions), demonstrating MTYPE operations:
    MUL, MULH, MULHSU, MULHU, DIV, DIVU, REM, REMU

    Note: MTYPEW instructions are RV64M-only and not included here.
*)

Require Import RiscVITree.arch.RV32I.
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

(** Define common registers *)
Definition x0 : RV32I_reg := ltac:(reg 0%nat).
Definition x1 : RV32I_reg := ltac:(reg 1%nat).
Definition x2 : RV32I_reg := ltac:(reg 2%nat).
Definition x3 : RV32I_reg := ltac:(reg 3%nat).
Definition x4 : RV32I_reg := ltac:(reg 4%nat).
Definition x5 : RV32I_reg := ltac:(reg 5%nat).
Definition x6 : RV32I_reg := ltac:(reg 6%nat).
Definition x7 : RV32I_reg := ltac:(reg 7%nat).
Definition x8 : RV32I_reg := ltac:(reg 8%nat).
Definition x9 : RV32I_reg := ltac:(reg 9%nat).
Definition x10 : RV32I_reg := ltac:(reg 10%nat).
Definition x11 : RV32I_reg := ltac:(reg 11%nat).
Definition x12 : RV32I_reg := ltac:(reg 12%nat).
Definition x13 : RV32I_reg := ltac:(reg 13%nat).
Definition x14 : RV32I_reg := ltac:(reg 14%nat).
Definition x15 : RV32I_reg := ltac:(reg 15%nat).

Definition XLEN := 32%N.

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

(** * Test Program 1: MUL - Basic Multiplication

    Tests basic multiplication instruction that returns lower XLEN bits.

    Binary instructions:
    0x00000: ADDI x1, x0, 7       (x1 = 7)
    0x00004: ADDI x2, x0, 6       (x2 = 6)
    0x00008: MUL  x3, x1, x2      (x3 = 7 * 6 = 42)
    0x0000C: ADDI x4, x0, -5      (x4 = -5)
    0x00010: MUL  x5, x1, x4      (x5 = 7 * -5 = -35 = 0xFFFFFFDD)
    0x00014: MUL  x6, x4, x4      (x6 = -5 * -5 = 25)

    Expected results:
    - x1 = 7
    - x2 = 6
    - x3 = 42
    - x4 = 4294967291 (= -5 unsigned)
    - x5 = 4294967261 (= -35 unsigned)
    - x6 = 25
*)
Definition test_mul_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 7) x0 x1 ADDI);
  encode_rv32I (ITYPE _ (imm12 6) x0 x2 ADDI);
  encode_rv32I (MTYPE _ x1 x2 x3 MUL);
  encode_rv32I (ITYPE _ (imm12 (-5)) x0 x4 ADDI);
  encode_rv32I (MTYPE _ x1 x4 x5 MUL);
  encode_rv32I (MTYPE _ x4 x4 x6 MUL)
].

Definition initial_state_mul : state :=
  load_instructions test_mul_instrs 0 base_state.

Definition prog_mul := run_risc_program combined_handler unit (RV32I_step.loop 10) initial_state_mul.

Definition run_mul : option (state * unit) :=
  run_itree 100 prog_mul.

Lemma test_mul_results:
  forall s x, Some (s, x) = run_mul ->
    definitions.bv_unsigned (get_gp x1 s) = 7 /\
    definitions.bv_unsigned (get_gp x2 s) = 6 /\
    definitions.bv_unsigned (get_gp x3 s) = 42 /\
    definitions.bv_unsigned (get_gp x4 s) = 4294967291 /\
    definitions.bv_unsigned (get_gp x5 s) = 4294967261 /\
    definitions.bv_unsigned (get_gp x6 s) = 25.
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

(** * Test Program 2: MULH/MULHU/MULHSU - High Bits Multiplication

    Tests multiplication instructions returning upper XLEN bits:
    - MULH: signed × signed
    - MULHU: unsigned × unsigned
    - MULHSU: signed × unsigned

    Binary instructions:
    0x00000: LUI  x1, 0x10000     (x1 = 0x10000000 = 268435456)
    0x00004: ADDI x2, x0, 16      (x2 = 16)
    0x00008: MULHU x3, x1, x2     (x3 = high(0x10000000 * 16) = high(0x100000000) = 1)
    0x0000C: ADDI x4, x0, -1      (x4 = -1 = 0xFFFFFFFF)
    0x00010: MULH x5, x4, x2      (x5 = high((-1) * 16) = -1 as upper bits)
    0x00014: MULHSU x6, x4, x2    (x6 = high((-1 signed) * (16 unsigned)))

    For MULH with x4=-1, x2=16:
    (-1) * 16 = -16, which in 64-bit is 0xFFFFFFFF_FFFFFFF0
    So high 32 bits = 0xFFFFFFFF = 4294967295

    For MULHSU with x4=-1 (signed), x2=16 (unsigned):
    (-1 signed) * 16 = -16 in 64-bit signed = 0xFFFFFFFF_FFFFFFF0
    So high 32 bits = 0xFFFFFFFF = 4294967295

    Expected results:
    - x1 = 268435456 (0x10000000)
    - x2 = 16
    - x3 = 1
    - x4 = 4294967295 (= -1 unsigned)
    - x5 = 4294967295
    - x6 = 4294967295
*)
Definition test_mulh_instrs : list (definitions.bv 32) := [
  encode_rv32I (UTYPE _ (definitions.Z_to_bv 20 0x10000) x1 LUI);
  encode_rv32I (ITYPE _ (imm12 16) x0 x2 ADDI);
  encode_rv32I (MTYPE _ x1 x2 x3 MULHU);
  encode_rv32I (ITYPE _ (imm12 (-1)) x0 x4 ADDI);
  encode_rv32I (MTYPE _ x4 x2 x5 MULH);
  encode_rv32I (MTYPE _ x4 x2 x6 MULHSU)
].

Definition initial_state_mulh : state :=
  load_instructions test_mulh_instrs 0 base_state.

Definition prog_mulh := run_risc_program combined_handler unit (RV32I_step.loop 10) initial_state_mulh.

Definition run_mulh : option (state * unit) :=
  run_itree 100 prog_mulh.

Lemma test_mulh_results:
  forall s x, Some (s, x) = run_mulh ->
    definitions.bv_unsigned (get_gp x1 s) = 268435456 /\
    definitions.bv_unsigned (get_gp x2 s) = 16 /\
    definitions.bv_unsigned (get_gp x3 s) = 1 /\
    definitions.bv_unsigned (get_gp x4 s) = 4294967295 /\
    definitions.bv_unsigned (get_gp x5 s) = 4294967295 /\
    definitions.bv_unsigned (get_gp x6 s) = 4294967295.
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

(** * Test Program 3: DIV/REM - Signed Division and Remainder

    Tests signed division and remainder instructions.

    Binary instructions:
    0x00000: ADDI x1, x0, 100     (x1 = 100)
    0x00004: ADDI x2, x0, 7       (x2 = 7)
    0x00008: DIV  x3, x1, x2      (x3 = 100 / 7 = 14)
    0x0000C: REM  x4, x1, x2      (x4 = 100 % 7 = 2)
    0x00010: ADDI x5, x0, -100    (x5 = -100)
    0x00014: DIV  x6, x5, x2      (x6 = -100 / 7 = -14)
    0x00018: REM  x7, x5, x2      (x7 = -100 % 7 = -2)

    Expected results:
    - x1 = 100
    - x2 = 7
    - x3 = 14
    - x4 = 2
    - x5 = 4294967196 (= -100 unsigned)
    - x6 = 4294967282 (= -14 unsigned)
    - x7 = 4294967294 (= -2 unsigned)
*)
Definition test_div_rem_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 100) x0 x1 ADDI);
  encode_rv32I (ITYPE _ (imm12 7) x0 x2 ADDI);
  encode_rv32I (MTYPE _ x1 x2 x3 DIV);
  encode_rv32I (MTYPE _ x1 x2 x4 REM);
  encode_rv32I (ITYPE _ (imm12 (-100)) x0 x5 ADDI);
  encode_rv32I (MTYPE _ x5 x2 x6 DIV);
  encode_rv32I (MTYPE _ x5 x2 x7 REM)
].

Definition initial_state_div_rem : state :=
  load_instructions test_div_rem_instrs 0 base_state.

Definition prog_div_rem := run_risc_program combined_handler unit (RV32I_step.loop 10) initial_state_div_rem.

Definition run_div_rem : option (state * unit) :=
  run_itree 100 prog_div_rem.

Lemma test_div_rem_results:
  forall s x, Some (s, x) = run_div_rem ->
    definitions.bv_unsigned (get_gp x1 s) = 100 /\
    definitions.bv_unsigned (get_gp x2 s) = 7 /\
    definitions.bv_unsigned (get_gp x3 s) = 14 /\
    definitions.bv_unsigned (get_gp x4 s) = 2 /\
    definitions.bv_unsigned (get_gp x5 s) = 4294967196 /\
    definitions.bv_unsigned (get_gp x6 s) = 4294967282 /\
    definitions.bv_unsigned (get_gp x7 s) = 4294967294.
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

(** * Test Program 4: DIVU/REMU - Unsigned Division and Remainder

    Tests unsigned division and remainder instructions.

    Binary instructions:
    0x00000: ADDI x1, x0, 100     (x1 = 100)
    0x00004: ADDI x2, x0, 7       (x2 = 7)
    0x00008: DIVU x3, x1, x2      (x3 = 100 / 7 = 14)
    0x0000C: REMU x4, x1, x2      (x4 = 100 % 7 = 2)
    0x00010: ADDI x5, x0, -1      (x5 = 0xFFFFFFFF = 4294967295)
    0x00014: DIVU x6, x5, x2      (x6 = 4294967295 / 7 = 613566756)
    0x00018: REMU x7, x5, x2      (x7 = 4294967295 % 7 = 3)

    Expected results:
    - x1 = 100
    - x2 = 7
    - x3 = 14
    - x4 = 2
    - x5 = 4294967295
    - x6 = 613566756
    - x7 = 3
*)
Definition test_divu_remu_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 100) x0 x1 ADDI);
  encode_rv32I (ITYPE _ (imm12 7) x0 x2 ADDI);
  encode_rv32I (MTYPE _ x1 x2 x3 DIVU);
  encode_rv32I (MTYPE _ x1 x2 x4 REMU);
  encode_rv32I (ITYPE _ (imm12 (-1)) x0 x5 ADDI);
  encode_rv32I (MTYPE _ x5 x2 x6 DIVU);
  encode_rv32I (MTYPE _ x5 x2 x7 REMU)
].

Definition initial_state_divu_remu : state :=
  load_instructions test_divu_remu_instrs 0 base_state.

Definition prog_divu_remu := run_risc_program combined_handler unit (RV32I_step.loop 10) initial_state_divu_remu.

Definition run_divu_remu : option (state * unit) :=
  run_itree 100 prog_divu_remu.

Lemma test_divu_remu_results:
  forall s x, Some (s, x) = run_divu_remu ->
    definitions.bv_unsigned (get_gp x1 s) = 100 /\
    definitions.bv_unsigned (get_gp x2 s) = 7 /\
    definitions.bv_unsigned (get_gp x3 s) = 14 /\
    definitions.bv_unsigned (get_gp x4 s) = 2 /\
    definitions.bv_unsigned (get_gp x5 s) = 4294967295 /\
    definitions.bv_unsigned (get_gp x6 s) = 613566756 /\
    definitions.bv_unsigned (get_gp x7 s) = 3.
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

(** * Test Program 5: Division by Zero

    Tests division by zero behavior:
    - DIVU: returns all ones (0xFFFFFFFF)
    - DIV: returns -1 (0xFFFFFFFF)
    - REMU: returns dividend
    - REM: returns dividend

    Binary instructions:
    0x00000: ADDI x1, x0, 42      (x1 = 42, dividend)
    0x00004: ADDI x2, x0, 0       (x2 = 0, divisor)
    0x00008: DIVU x3, x1, x2      (x3 = 42 / 0 = 0xFFFFFFFF)
    0x0000C: DIV  x4, x1, x2      (x4 = 42 / 0 = -1 = 0xFFFFFFFF)
    0x00010: REMU x5, x1, x2      (x5 = 42 % 0 = 42)
    0x00014: REM  x6, x1, x2      (x6 = 42 % 0 = 42)

    Expected results:
    - x1 = 42
    - x2 = 0
    - x3 = 4294967295 (all ones)
    - x4 = 4294967295 (= -1)
    - x5 = 42
    - x6 = 42
*)
Definition test_div_by_zero_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 42) x0 x1 ADDI);
  encode_rv32I (ITYPE _ (imm12 0) x0 x2 ADDI);
  encode_rv32I (MTYPE _ x1 x2 x3 DIVU);
  encode_rv32I (MTYPE _ x1 x2 x4 DIV);
  encode_rv32I (MTYPE _ x1 x2 x5 REMU);
  encode_rv32I (MTYPE _ x1 x2 x6 REM)
].

Definition initial_state_div_by_zero : state :=
  load_instructions test_div_by_zero_instrs 0 base_state.

Definition prog_div_by_zero := run_risc_program combined_handler unit (RV32I_step.loop 10) initial_state_div_by_zero.

Definition run_div_by_zero : option (state * unit) :=
  run_itree 100 prog_div_by_zero.

Lemma test_div_by_zero_results:
  forall s x, Some (s, x) = run_div_by_zero ->
    definitions.bv_unsigned (get_gp x1 s) = 42 /\
    definitions.bv_unsigned (get_gp x2 s) = 0 /\
    definitions.bv_unsigned (get_gp x3 s) = 4294967295 /\
    definitions.bv_unsigned (get_gp x4 s) = 4294967295 /\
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

(** * Test Program 6: Signed Division Overflow

    Tests signed division overflow:
    MIN_INT / -1 should return MIN_INT for DIV and 0 for REM

    For RV32: MIN_INT = 0x80000000 = -2147483648

    Binary instructions:
    0x00000: LUI  x1, 0x80000     (x1 = 0x80000000 = MIN_INT)
    0x00004: ADDI x2, x0, -1      (x2 = -1)
    0x00008: DIV  x3, x1, x2      (x3 = MIN_INT / -1 = MIN_INT due to overflow)
    0x0000C: REM  x4, x1, x2      (x4 = MIN_INT % -1 = 0 due to overflow)

    Expected results:
    - x1 = 2147483648 (= 0x80000000 = MIN_INT as unsigned)
    - x2 = 4294967295 (= -1 as unsigned)
    - x3 = 2147483648 (= MIN_INT)
    - x4 = 0
*)
Definition test_signed_overflow_instrs : list (definitions.bv 32) := [
  encode_rv32I (UTYPE _ (definitions.Z_to_bv 20 0x80000) x1 LUI);
  encode_rv32I (ITYPE _ (imm12 (-1)) x0 x2 ADDI);
  encode_rv32I (MTYPE _ x1 x2 x3 DIV);
  encode_rv32I (MTYPE _ x1 x2 x4 REM)
].

Definition initial_state_signed_overflow : state :=
  load_instructions test_signed_overflow_instrs 0 base_state.

Definition prog_signed_overflow := run_risc_program combined_handler unit (RV32I_step.loop 10) initial_state_signed_overflow.

Definition run_signed_overflow : option (state * unit) :=
  run_itree 100 prog_signed_overflow.

Lemma test_signed_overflow_results:
  forall s x, Some (s, x) = run_signed_overflow ->
    definitions.bv_unsigned (get_gp x1 s) = 2147483648 /\
    definitions.bv_unsigned (get_gp x2 s) = 4294967295 /\
    definitions.bv_unsigned (get_gp x3 s) = 2147483648 /\
    definitions.bv_unsigned (get_gp x4 s) = 0.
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
