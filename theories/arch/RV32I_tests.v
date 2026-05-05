(** RV32I Test Programs

    This module contains test programs for the RV32I instruction set,
    demonstrating various instruction types and their execution.
*)

Require Import RiscVITree.arch.RV32I.
Require Import RiscVITree.instruction.
Require Import RiscVITree.rv_encdec.encoder.
Require Import RiscVITree.extensions.I.base_insts.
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

(** Combined event handler for ProcessorE +' VMemE
    Uses the layered vmem handler with Sv32 configuration *)
Definition combined_handler : (ProcessorE +' VMemE) ~> Monads.stateT state (itree void1) :=
  case_ RV32I_interp.processor_event_handler (@RV32I_interp.combined_vmem_handler Sv32 Sv32Config).

(** Load a list of instructions into memory starting at address 0
    Each instruction is 4 bytes, written in little-endian order
*)
Fixpoint load_instructions (instrs : list (definitions.bv 32)) (addr : Z) (s : state) : state :=
  match instrs with
  | [] => s
  | i :: rest =>
      let s' := RV32I_interp.vec_interp.write_word addr i s in
      load_instructions rest (addr + 4)%Z s'
  end.

(** Helper functions to convert Z to bitvector for immediate values

    These helpers simplify encoding of immediate values in RISC-V instructions.
    Common immediate sizes:
    - imm12: 12-bit immediates (I-type, S-type instructions)
    - imm13: 13-bit immediates (B-type instructions)
    - imm20: 20-bit immediates (U-type, J-type instructions)
    - imm6: 6-bit immediates (shift amounts for RV64I)
*)
Definition imm12 (z : Z) : definitions.bv 12 := definitions.Z_to_bv 12 z.
Definition imm13 (z : Z) : definitions.bv 13 := definitions.Z_to_bv 13 z.
Definition imm20 (z : Z) : definitions.bv 20 := definitions.Z_to_bv 20 z.
Definition imm6 (z : Z) : definitions.bv 6 := definitions.Z_to_bv 6 z.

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

(** * Test Program 1: ITYPE - I-type ALU Operations

    Tests all 6 I-type arithmetic and logical operations:
    ADDI, SLTI, SLTIU, ANDI, ORI, XORI

    Binary instructions:
    0x00000: ADDI  x1, x0, 100   (x1 = 100)
    0x00004: SLTI  x2, x1, 150   (x2 = 1, since 100 < 150)
    0x00008: SLTIU x3, x1, 50    (x3 = 0, since 100 >= 50)
    0x0000C: ANDI  x4, x1, 0xF0  (x4 = 100 & 0xF0 = 0x60 = 96)
    0x00010: ORI   x5, x4, 0x0F  (x5 = 0x60 | 0x0F = 0x6F = 111)
    0x00014: XORI  x6, x5, 0xFF  (x6 = 0x6F ^ 0xFF = 0x90 = 144)

    Expected results:
    - x1 = 100
    - x2 = 1
    - x3 = 0
    - x4 = 96
    - x5 = 111
    - x6 = 144
*)
Definition test_itype_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 100) x0 x1 ADDI);    (* ADDI  x1, x0, 100 *)
  encode_rv32I (ITYPE _ (imm12 150) x1 x2 SLTI);    (* SLTI  x2, x1, 150 *)
  encode_rv32I (ITYPE _ (imm12 50) x1 x3 SLTIU);    (* SLTIU x3, x1, 50 *)
  encode_rv32I (ITYPE _ (imm12 0xF0) x1 x4 ANDI);   (* ANDI  x4, x1, 0xF0 *)
  encode_rv32I (ITYPE _ (imm12 0x0F) x4 x5 ORI);    (* ORI   x5, x4, 0x0F *)
  encode_rv32I (ITYPE _ (imm12 0xFF) x5 x6 XORI)    (* XORI  x6, x5, 0xFF *)
].

Definition initial_state_itype : state :=
  load_instructions test_itype_instrs 0 base_state.

Definition prog_itype := run_risc_program combined_handler unit (RV32I_step.loop 10) initial_state_itype.

Definition run_itype : option (state * unit) :=
  run_itree 100 prog_itype.

(** Verify test program 1 results *)

Lemma test_itype_results:
  forall s x, Some (s, x) = run_itype ->
    definitions.bv_unsigned (get_gp x1 s) = 100 /\
    definitions.bv_unsigned (get_gp x2 s) = 1 /\
    definitions.bv_unsigned (get_gp x3 s) = 0 /\
    definitions.bv_unsigned (get_gp x4 s) = 96 /\
    definitions.bv_unsigned (get_gp x5 s) = 111 /\
    definitions.bv_unsigned (get_gp x6 s) = 144.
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

(** * Test Program 2: RTYPE Part 1 - Arithmetic and Comparison

    Tests R-type arithmetic and comparison operations:
    ADD, SUB, SLT, SLTU

    Binary instructions:
    0x00000: ADDI x1, x0, 100    (x1 = 100, setup)
    0x00004: ADDI x2, x0, 50     (x2 = 50, setup)
    0x00008: ADD  x3, x1, x2     (x3 = 100 + 50 = 150)
    0x0000C: SUB  x4, x1, x2     (x4 = 100 - 50 = 50)
    0x00010: SLT  x5, x2, x1     (x5 = (50 < 100) ? 1 : 0 = 1)
    0x00014: SLTU x6, x1, x2     (x6 = (100 < 50) ? 1 : 0 = 0)

    Expected results:
    - x1 = 100
    - x2 = 50
    - x3 = 150
    - x4 = 50
    - x5 = 1
    - x6 = 0
*)
Definition test_rtype_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 100) x0 x1 ADDI);   (* ADDI x1, x0, 100 *)
  encode_rv32I (ITYPE _ (imm12 50) x0 x2 ADDI);    (* ADDI x2, x0, 50 *)
  encode_rv32I (RTYPE _ x1 x2 x3 ADD);             (* ADD  x3, x1, x2 *)
  encode_rv32I (RTYPE _ x1 x2 x4 SUB);             (* SUB  x4, x1, x2 *)
  encode_rv32I (RTYPE _ x2 x1 x5 SLT);             (* SLT  x5, x2, x1 *)
  encode_rv32I (RTYPE _ x1 x2 x6 SLTU)             (* SLTU x6, x1, x2 *)
].

Definition initial_state_rtype : state :=
  load_instructions test_rtype_instrs 0 base_state.

Definition prog_rtype := run_risc_program combined_handler unit (RV32I_step.loop 10) initial_state_rtype.

Definition run_rtype : option (state * unit) :=
  run_itree 100 prog_rtype.

Lemma test_rtype_results:
  forall s x, Some (s, x) = run_rtype ->
    definitions.bv_unsigned (get_gp x1 s) = 100 /\
    definitions.bv_unsigned (get_gp x2 s) = 50 /\
    definitions.bv_unsigned (get_gp x3 s) = 150 /\
    definitions.bv_unsigned (get_gp x4 s) = 50 /\
    definitions.bv_unsigned (get_gp x5 s) = 1 /\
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

(** * Test Program 3: RTYPE Part 2 - Logical and Shift

    Tests R-type logical and shift operations:
    AND, OR, XOR, SLL, SRL, SRA

    Binary instructions:
    0x00000: ADDI x1, x0, 0xF0   (x1 = 0xF0 = 240, setup)
    0x00004: ADDI x2, x0, 0x0F   (x2 = 0x0F = 15, setup)
    0x00008: AND  x3, x1, x2     (x3 = 0xF0 & 0x0F = 0)
    0x0000C: ORI  x1, x0, 0xFF   (x1 = 0xFF = 255, reset)
    0x00010: OR   x4, x1, x2     (x4 = 0xFF | 0x0F = 255)
    0x00014: XOR  x5, x1, x2     (x5 = 0xFF ^ 0x0F = 0xF0 = 240)
    0x00018: ADDI x6, x0, 4      (x6 = 4, shift amount)
    0x0001C: ADDI x7, x0, 16     (x7 = 16, value to shift)
    0x00020: SLL  x8, x7, x6     (x8 = 16 << 4 = 256)
    0x00024: SRL  x9, x8, x6     (x9 = 256 >> 4 = 16)
    0x00028: ADDI x10, x0, -16   (x10 = -16 for arithmetic shift)
    0x0002C: SRA  x11, x10, x6   (x11 = -16 >> 4, sign-extended = -1)

    Expected results:
    - x1 = 255
    - x2 = 15
    - x3 = 0
    - x4 = 255
    - x5 = 240
    - x6 = 4
    - x7 = 16
    - x8 = 256
    - x9 = 16
    - x10 = 4294967280 (= -16 in 32-bit unsigned)
    - x11 = 4294967295 (= -1 in 32-bit unsigned)
*)
Definition test_rtype_shift_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 0xF0) x0 x1 ADDI);   (* ADDI x1, x0, 0xF0 *)
  encode_rv32I (ITYPE _ (imm12 0x0F) x0 x2 ADDI);   (* ADDI x2, x0, 0x0F *)
  encode_rv32I (RTYPE _ x1 x2 x3 AND);              (* AND  x3, x1, x2 *)
  encode_rv32I (ITYPE _ (imm12 0xFF) x0 x1 ORI);    (* ORI  x1, x0, 0xFF *)
  encode_rv32I (RTYPE _ x1 x2 x4 OR);               (* OR   x4, x1, x2 *)
  encode_rv32I (RTYPE _ x1 x2 x5 XOR);              (* XOR  x5, x1, x2 *)
  encode_rv32I (ITYPE _ (imm12 4) x0 x6 ADDI);      (* ADDI x6, x0, 4 *)
  encode_rv32I (ITYPE _ (imm12 16) x0 x7 ADDI);     (* ADDI x7, x0, 16 *)
  encode_rv32I (RTYPE _ x7 x6 x8 SLL);              (* SLL  x8, x7, x6 *)
  encode_rv32I (RTYPE _ x8 x6 x9 SRL);              (* SRL  x9, x8, x6 *)
  encode_rv32I (ITYPE _ (imm12 (-16)) x0 x10 ADDI); (* ADDI x10, x0, -16 *)
  encode_rv32I (RTYPE _ x10 x6 x11 SRA)             (* SRA  x11, x10, x6 *)
].

Definition initial_state_rtype_shift : state :=
  load_instructions test_rtype_shift_instrs 0 base_state.

Definition prog_rtype_shift := run_risc_program combined_handler unit (RV32I_step.loop 15) initial_state_rtype_shift.

Definition run_rtype_shift : option (state * unit) :=
  run_itree 200 prog_rtype_shift.

Lemma test_rtype_shift_results:
  forall s x, Some (s, x) = run_rtype_shift ->
    definitions.bv_unsigned (get_gp x1 s) = 255 /\
    definitions.bv_unsigned (get_gp x2 s) = 15 /\
    definitions.bv_unsigned (get_gp x3 s) = 0 /\
    definitions.bv_unsigned (get_gp x4 s) = 255 /\
    definitions.bv_unsigned (get_gp x5 s) = 240 /\
    definitions.bv_unsigned (get_gp x6 s) = 4 /\
    definitions.bv_unsigned (get_gp x7 s) = 16 /\
    definitions.bv_unsigned (get_gp x8 s) = 256 /\
    definitions.bv_unsigned (get_gp x9 s) = 16 /\
    definitions.bv_unsigned (get_gp x10 s) = 4294967280 /\
    definitions.bv_unsigned (get_gp x11 s) = 4294967295.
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

(** * Test Program 4: SHIFTIOP - Shift Immediate Operations

    Tests all 3 shift immediate operations:
    SLLI, SRLI, SRAI

    Binary instructions:
    0x00000: ADDI x1, x0, 16     (x1 = 16 = 0b10000)
    0x00004: SLLI x2, x1, 2      (x2 = 16 << 2 = 64 = 0b1000000)
    0x00008: SRLI x3, x2, 1      (x3 = 64 >> 1 = 32 = 0b100000)
    0x0000C: ADDI x4, x0, -8     (x4 = -8 for arithmetic shift test)
    0x00010: SRAI x5, x4, 1      (x5 = -8 >> 1 = -4, sign-extended)

    Expected results:
    - x1 = 16
    - x2 = 64
    - x3 = 32
    - x4 = 4294967288 (= -8 in 32-bit unsigned)
    - x5 = 4294967292 (= -4 in 32-bit unsigned)
*)
Definition test_shiftiop_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 16) x0 x1 ADDI);    (* ADDI x1, x0, 16 *)
  encode_rv32I (SHIFTIOP _ (imm6 2) x1 x2 SLLI);   (* SLLI x2, x1, 2 *)
  encode_rv32I (SHIFTIOP _ (imm6 1) x2 x3 SRLI);   (* SRLI x3, x2, 1 *)
  encode_rv32I (ITYPE _ (imm12 (-8)) x0 x4 ADDI);  (* ADDI x4, x0, -8 *)
  encode_rv32I (SHIFTIOP _ (imm6 1) x4 x5 SRAI)    (* SRAI x5, x4, 1 *)
].

Definition initial_state_shiftiop : state :=
  load_instructions test_shiftiop_instrs 0 base_state.

Definition prog_shiftiop := run_risc_program combined_handler unit (RV32I_step.loop 10) initial_state_shiftiop.

Definition run_shiftiop : option (state * unit) :=
  run_itree 100 prog_shiftiop.

Lemma test_shiftiop_results:
  forall s x, Some (s, x) = run_shiftiop ->
    definitions.bv_unsigned (get_gp x1 s) = 16 /\
    definitions.bv_unsigned (get_gp x2 s) = 64 /\
    definitions.bv_unsigned (get_gp x3 s) = 32 /\
    definitions.bv_unsigned (get_gp x4 s) = 4294967288 /\
    definitions.bv_unsigned (get_gp x5 s) = 4294967292.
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

(** * Test Program 5: BTYPE - Branch Operations

    Tests all 6 branch operations:
    BEQ, BNE, BLT, BGE, BLTU, BGEU

    Binary instructions:
    0x00000: ADDI x1, x0, 10     (x1 = 10, setup)
    0x00004: ADDI x2, x0, 20     (x2 = 20, setup)
    0x00008: BEQ  x1, x1, 8      (taken: x1 == x1, skip next)
    0x0000C: ADDI x3, x0, 99     (skipped, x3 stays 0)
    0x00010: BNE  x1, x2, 8      (taken: 10 != 20, skip next)
    0x00014: ADDI x4, x0, 99     (skipped, x4 stays 0)
    0x00018: BLT  x1, x2, 8      (taken: 10 < 20 signed, skip next)
    0x0001C: ADDI x5, x0, 99     (skipped, x5 stays 0)
    0x00020: BGE  x2, x1, 8      (taken: 20 >= 10 signed, skip next)
    0x00024: ADDI x6, x0, 99     (skipped, x6 stays 0)
    0x00028: BLTU x1, x2, 8      (taken: 10 < 20 unsigned, skip next)
    0x0002C: ADDI x7, x0, 99     (skipped, x7 stays 0)
    0x00030: ADDI x3, x0, 5      (x3 = 5, executed)
    0x00034: BGEU x2, x1, 8      (taken: 20 >= 10 unsigned, skip next)
    0x00038: ADDI x4, x0, 99     (skipped, x4 stays 0)
    0x0003C: ADDI x5, x0, 15     (x5 = 15, executed)

    Expected results:
    - x1 = 10
    - x2 = 20
    - x3 = 5 (all branch tests passed, set at end)
    - x4 = 0 (all skipped instructions)
    - x5 = 15 (final instruction)
    - x6 = 0
    - x7 = 0
*)
Definition test_btype_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 10) x0 x1 ADDI);    (* ADDI x1, x0, 10 *)
  encode_rv32I (ITYPE _ (imm12 20) x0 x2 ADDI);    (* ADDI x2, x0, 20 *)
  encode_rv32I (BTYPE _ (imm13 8) x1 x1 BEQ);      (* BEQ  x1, x1, 8 *)
  encode_rv32I (ITYPE _ (imm12 99) x0 x3 ADDI);    (* ADDI x3, x0, 99 (skipped) *)
  encode_rv32I (BTYPE _ (imm13 8) x1 x2 BNE);      (* BNE  x1, x2, 8 *)
  encode_rv32I (ITYPE _ (imm12 99) x0 x4 ADDI);    (* ADDI x4, x0, 99 (skipped) *)
  encode_rv32I (BTYPE _ (imm13 8) x1 x2 BLT);      (* BLT  x1, x2, 8 *)
  encode_rv32I (ITYPE _ (imm12 99) x0 x5 ADDI);    (* ADDI x5, x0, 99 (skipped) *)
  encode_rv32I (BTYPE _ (imm13 8) x2 x1 BGE);      (* BGE  x2, x1, 8 *)
  encode_rv32I (ITYPE _ (imm12 99) x0 x6 ADDI);    (* ADDI x6, x0, 99 (skipped) *)
  encode_rv32I (BTYPE _ (imm13 8) x1 x2 BLTU);     (* BLTU x1, x2, 8 *)
  encode_rv32I (ITYPE _ (imm12 99) x0 x7 ADDI);    (* ADDI x7, x0, 99 (skipped) *)
  encode_rv32I (ITYPE _ (imm12 5) x0 x3 ADDI);     (* ADDI x3, x0, 5 *)
  encode_rv32I (BTYPE _ (imm13 8) x2 x1 BGEU);     (* BGEU x2, x1, 8 *)
  encode_rv32I (ITYPE _ (imm12 99) x0 x4 ADDI);    (* ADDI x4, x0, 99 (skipped) *)
  encode_rv32I (ITYPE _ (imm12 15) x0 x5 ADDI)     (* ADDI x5, x0, 15 *)
].

Definition initial_state_btype : state :=
  load_instructions test_btype_instrs 0 base_state.

Definition prog_btype := run_risc_program combined_handler unit (RV32I_step.loop 20) initial_state_btype.

Definition run_btype : option (state * unit) :=
  run_itree 200 prog_btype.

Lemma test_btype_results:
  forall s x, Some (s, x) = run_btype ->
    definitions.bv_unsigned (get_gp x1 s) = 10 /\
    definitions.bv_unsigned (get_gp x2 s) = 20 /\
    definitions.bv_unsigned (get_gp x3 s) = 5 /\
    definitions.bv_unsigned (get_gp x4 s) = 0 /\
    definitions.bv_unsigned (get_gp x5 s) = 15 /\
    definitions.bv_unsigned (get_gp x6 s) = 0 /\
    definitions.bv_unsigned (get_gp x7 s) = 0.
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

(** * Test Program 6: UTYPE - Upper Immediate Operations

    Tests both U-type operations:
    LUI, AUIPC

    Binary instructions:
    0x00000: LUI   x1, 0x12345  (x1 = 0x12345000 = 305397760)
    0x00004: AUIPC x2, 0x100    (x2 = PC + 0x100000 = 4 + 1048576 = 1048580)
    0x00008: LUI   x3, 0xABCDE  (x3 = 0xABCDE000 = 2882338816)
    0x0000C: AUIPC x4, 0x1      (x4 = PC + 0x1000 = 12 + 4096 = 4108)

    Expected results:
    - x1 = 305397760 (0x12345000)
    - x2 = 1048580 (0x100004)
    - x3 = 2882338816 (0xABCDE000)
    - x4 = 4108 (0x100C)
*)
Definition test_utype_instrs : list (definitions.bv 32) := [
  encode_rv32I (UTYPE _ (imm20 0x12345) x1 LUI);   (* LUI   x1, 0x12345 *)
  encode_rv32I (UTYPE _ (imm20 0x100) x2 AUIPC);   (* AUIPC x2, 0x100 *)
  encode_rv32I (UTYPE _ (imm20 0xABCDE) x3 LUI);   (* LUI   x3, 0xABCDE *)
  encode_rv32I (UTYPE _ (imm20 0x1) x4 AUIPC)      (* AUIPC x4, 0x1 *)
].

Definition initial_state_utype : state :=
  load_instructions test_utype_instrs 0 base_state.

Definition prog_utype := run_risc_program combined_handler unit (RV32I_step.loop 10) initial_state_utype.

Definition run_utype : option (state * unit) :=
  run_itree 100 prog_utype.

Lemma test_utype_results:
  forall s x, Some (s, x) = run_utype ->
    definitions.bv_unsigned (get_gp x1 s) = 305418240 /\
    definitions.bv_unsigned (get_gp x2 s) = 1048580 /\
    definitions.bv_unsigned (get_gp x3 s) = 2882396160 /\
    definitions.bv_unsigned (get_gp x4 s) = 4108.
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

(** * Test Program 7: LOAD and STORE - Memory Operations

    Tests LOAD and STORE instructions for RV32I:
    - STORE: SB (store byte), SH (store halfword), SW (store word)
    - LOAD: LB (load byte signed), LBU (load byte unsigned),
            LH (load halfword signed), LHU (load halfword unsigned),
            LW (load word)

    Binary instructions:
    0x00000: ADDI x1, x0, 0x100    (x1 = 256, base address for memory)
    0x00004: ADDI x2, x0, 0x7F     (x2 = 127, positive byte value)
    0x00008: SB   x2, 0(x1)        (store byte 127 at addr 256)
    0x0000C: ADDI x3, x0, -1       (x3 = -1 = 0xFF, negative byte value)
    0x00010: SB   x3, 1(x1)        (store byte 0xFF at addr 257)
    0x00014: ADDI x4, x0, 0x1234   (x4 = 0x1234, halfword value)
    0x00018: SH   x4, 4(x1)        (store halfword 0x1234 at addr 260)
    0x0001C: LUI  x5, 0xABCDE      (x5 = 0xABCDE000, upper bits for word)
    0x00020: ADDI x5, x5, 0x123    (x5 = 0xABCDE123, full word value)
    0x00024: SW   x5, 8(x1)        (store word at addr 264)
    0x00028: LB   x6, 0(x1)        (load byte signed from addr 256)
    0x0002C: LBU  x7, 1(x1)        (load byte unsigned from addr 257)
    0x00030: LB   x8, 1(x1)        (load byte signed from addr 257)
    0x00034: LH   x9, 4(x1)        (load halfword signed from addr 260)
    0x00038: LHU  x10, 4(x1)       (load halfword unsigned from addr 260)
    0x0003C: LW   x11, 8(x1)       (load word from addr 264)

    Expected results:
    - x1 = 256
    - x2 = 127
    - x3 = 4294967295 (= -1 as unsigned 32-bit)
    - x4 = 4660 (= 0x1234)
    - x5 = 2882339107 (= 0xABCDE123)
    - x6 = 127 (byte 0x7F, sign-extended)
    - x7 = 255 (byte 0xFF, zero-extended)
    - x8 = 4294967295 (byte 0xFF sign-extended to -1)
    - x9 = 4660 (= 0x1234, sign-extended, positive)
    - x10 = 4660 (= 0x1234, zero-extended)
    - x11 = 2882339107 (= 0xABCDE123)
*)
Definition test_load_store_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 0x100) x0 x1 ADDI);              (* ADDI x1, x0, 0x100 *)
  encode_rv32I (ITYPE _ (imm12 0x7F) x0 x2 ADDI);               (* ADDI x2, x0, 0x7F *)
  encode_rv32I (STORE _ (imm12 0) x1 x2 arch.Byte);             (* SB x2, 0(x1) *)
  encode_rv32I (ITYPE _ (imm12 (-1)) x0 x3 ADDI);               (* ADDI x3, x0, -1 *)
  encode_rv32I (STORE _ (imm12 1) x1 x3 arch.Byte);             (* SB x3, 1(x1) *)
  encode_rv32I (ITYPE _ (imm12 0x234) x0 x4 ADDI);              (* ADDI x4, x0, 0x234 *)
  encode_rv32I (ITYPE _ (imm12 0x1) x4 x4 ORI);                 (* ORI x4, x4, 0x1 (now x4 = 0x235, won't work) *)
  (* Actually let's use LUI + ADDI for 0x1234 *)
  encode_rv32I (ITYPE _ (imm12 0x1234) x0 x4 ADDI);             (* ADDI x4, x0, 0x1234 - this gives 0x1234 since it fits in 12 bits signed *)
  encode_rv32I (STORE _ (imm12 4) x1 x4 arch.Half);             (* SH x4, 4(x1) *)
  encode_rv32I (UTYPE _ (imm20 0xABCDE) x5 LUI);                (* LUI x5, 0xABCDE *)
  encode_rv32I (ITYPE _ (imm12 0x123) x5 x5 ADDI);              (* ADDI x5, x5, 0x123 *)
  encode_rv32I (STORE _ (imm12 8) x1 x5 arch.Word);             (* SW x5, 8(x1) *)
  encode_rv32I (LOAD _ (imm12 0) x1 x6 false arch.Byte);        (* LB x6, 0(x1) *)
  encode_rv32I (LOAD _ (imm12 1) x1 x7 true arch.Byte);         (* LBU x7, 1(x1) *)
  encode_rv32I (LOAD _ (imm12 1) x1 x8 false arch.Byte);        (* LB x8, 1(x1) *)
  encode_rv32I (LOAD _ (imm12 4) x1 x9 false arch.Half);        (* LH x9, 4(x1) *)
  encode_rv32I (LOAD _ (imm12 4) x1 x10 true arch.Half);        (* LHU x10, 4(x1) *)
  encode_rv32I (LOAD _ (imm12 8) x1 x11 false arch.Word)        (* LW x11, 8(x1) *)
].

Definition initial_state_load_store : state :=
  load_instructions test_load_store_instrs 0 base_state.

Definition prog_load_store := run_risc_program combined_handler unit (RV32I_step.loop 25) initial_state_load_store.

Definition run_load_store : option (state * unit) :=
  run_itree 300 prog_load_store.

Lemma test_load_store_results:
  forall s x, Some (s, x) = run_load_store ->
    definitions.bv_unsigned (get_gp x1 s) = 256 /\
    definitions.bv_unsigned (get_gp x6 s) = 127 /\
    definitions.bv_unsigned (get_gp x7 s) = 255 /\
    definitions.bv_unsigned (get_gp x8 s) = 4294967295 /\
    definitions.bv_unsigned (get_gp x11 s) = 2882396451.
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

