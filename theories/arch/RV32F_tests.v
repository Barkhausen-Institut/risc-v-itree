(** RV32F Test Programs

    This module contains test programs for the RV32F instruction set
    (single-precision floating-point extension), demonstrating various
    F extension instruction types and their execution.

    IEEE 754 single-precision values used:
    - 0x00000000 = +0.0
    - 0x3F800000 = 1.0
    - 0x40000000 = 2.0
    - 0x40400000 = 3.0
    - 0x40800000 = 4.0
    - 0xBF800000 = -1.0
    - 0x3F000000 = 0.5
*)

Require Import RiscVITree.arch.RV32I.
Require Import RiscVITree.instruction.
Require Import RiscVITree.rv_encdec.encoder.
Require Import RiscVITree.extensions.I.base_insts.
Require Import RiscVITree.extensions.F.base_insts.
Require Import RiscVITree.extensions.Zicsr.base_insts.
Require Import RiscVITree.data.stdpp_impl.
Require Import RiscVITree.register.
Require Import RiscVITree.interpreter.
Require Import stdpp.bitvector.definitions.
From Stdlib Require Import Lists.List.
From Stdlib Require Import NArith.NArith.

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

(** Helper functions for immediate values *)
Definition imm12 (z : Z) : definitions.bv 12 := definitions.Z_to_bv 12 z.
Definition imm3 (z : Z) : definitions.bv 3 := definitions.Z_to_bv 3 z.
Definition imm5 (z : Z) : definitions.bv 5 := definitions.Z_to_bv 5 z.

(** Define common registers (used for both GP and FP) *)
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

(** FP register aliases for clarity *)
Definition f0 : RV32I_reg := x0.
Definition f1 : RV32I_reg := x1.
Definition f2 : RV32I_reg := x2.
Definition f3 : RV32I_reg := x3.
Definition f4 : RV32I_reg := x4.
Definition f5 : RV32I_reg := x5.
Definition f6 : RV32I_reg := x6.
Definition f7 : RV32I_reg := x7.
Definition f8 : RV32I_reg := x8.
Definition f9 : RV32I_reg := x9.
Definition f10 : RV32I_reg := x10.

Definition XLEN := 32%N.

(** Helper values *)
Definition zero_val : definitions.bv XLEN := definitions.Z_to_bv XLEN 0.

(** IEEE 754 single-precision float constants as 32-bit hex values *)
Definition fp_zero : Z := 0x00000000.      (** +0.0 *)
Definition fp_one : Z := 0x3F800000.       (** 1.0 *)
Definition fp_two : Z := 0x40000000.       (** 2.0 *)
Definition fp_three : Z := 0x40400000.     (** 3.0 *)
Definition fp_four : Z := 0x40800000.      (** 4.0 *)
Definition fp_neg_one : Z := 0xBF800000.   (** -1.0 *)
Definition fp_half : Z := 0x3F000000.      (** 0.5 *)

(** Rounding mode: Round to Nearest, ties to Even *)
Definition rm_rne : definitions.bv 3 := imm3 0.

(** Initial processor state with empty memory *)
Definition base_state : state :=
  initial_regs
    zero_val  (* pc initial value *)
    zero_val  (* next_pc initial value *)
    (fun _ => zero_val)
    zero_val  (* zero register *)
    zero_val  (* satp initial value *)
    zero_val  (* mstatus initial value *)
    0%N.      (* priv initial value - User mode *)

(** * Test Program 1: FLW/FSW - Load/Store Floating-Point Word

    Tests FLW and FSW instructions:
    - Store float values to memory using integer store
    - Load them back using FLW
    - Store them again using FSW
    - Load using integer load to verify

    0x00000: ADDI  x1, x0, 0x100     (x1 = 256, base address)
    0x00004: LUI   x2, 0x3F800       (x2 = 0x3F800000 = 1.0)
    0x00008: SW    x2, 0(x1)         (store 1.0 at addr 256)
    0x0000C: FLW   f1, 0(x1)         (f1 = 1.0)
    0x00010: FSW   f1, 4(x1)         (store f1 at addr 260)
    0x00014: LW    x3, 4(x1)         (x3 = value at addr 260)

    Expected results:
    - f1 = 0x3F800000 (1.0)
    - x3 = 0x3F800000 (1.0)
*)
Definition test_flw_fsw_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 0x100) x0 x1 ADDI);            (* ADDI x1, x0, 0x100 *)
  encode_rv32I (UTYPE _ (definitions.Z_to_bv 20 0x3F800) x2 LUI); (* LUI x2, 0x3F800 *)
  encode_rv32I (STORE _ (imm12 0) x1 x2 arch.Word);           (* SW x2, 0(x1) *)
  encode_rv32I (FLOAD _ (imm12 0) x1 f1);                     (* FLW f1, 0(x1) *)
  encode_rv32I (FSTORE _ (imm12 4) x1 f1);                    (* FSW f1, 4(x1) *)
  encode_rv32I (LOAD _ (imm12 4) x1 x3 false arch.Word)       (* LW x3, 4(x1) *)
].

Definition initial_state_flw_fsw : state :=
  load_instructions test_flw_fsw_instrs 0 base_state.

Definition prog_flw_fsw := run_risc_program combined_handler unit (RV32I_step.loop 10) initial_state_flw_fsw.

Definition run_flw_fsw : option (state * unit) :=
  run_itree 100 prog_flw_fsw.

Lemma test_flw_fsw_results:
  forall s x, Some (s, x) = run_flw_fsw ->
    definitions.bv_unsigned (get_fp f1 s) = 0x3F800000 /\
    definitions.bv_unsigned (get_gp x3 s) = 0x3F800000.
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

(** * Test Program 2: FADD.S - Floating-Point Addition

    Tests FADD.S instruction: 1.0 + 2.0 = 3.0

    0x00000: ADDI  x1, x0, 0x100     (x1 = 256, base address)
    0x00004: LUI   x2, 0x3F800       (x2 = 0x3F800000 = 1.0)
    0x00008: SW    x2, 0(x1)         (store 1.0)
    0x0000C: LUI   x3, 0x40000       (x3 = 0x40000000 = 2.0)
    0x00010: SW    x3, 4(x1)         (store 2.0)
    0x00014: FLW   f1, 0(x1)         (f1 = 1.0)
    0x00018: FLW   f2, 4(x1)         (f2 = 2.0)
    0x0001C: FADD.S f3, f1, f2       (f3 = 1.0 + 2.0 = 3.0)

    Expected results:
    - f3 = 0x40400000 (3.0)
*)
Definition test_fadd_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv32I (UTYPE _ (definitions.Z_to_bv 20 0x3F800) x2 LUI);
  encode_rv32I (STORE _ (imm12 0) x1 x2 arch.Word);
  encode_rv32I (UTYPE _ (definitions.Z_to_bv 20 0x40000) x3 LUI);
  encode_rv32I (STORE _ (imm12 4) x1 x3 arch.Word);
  encode_rv32I (FLOAD _ (imm12 0) x1 f1);
  encode_rv32I (FLOAD _ (imm12 4) x1 f2);
  encode_rv32I (FARITH _ f1 f2 f3 rm_rne FADD_S)
].

Definition initial_state_fadd : state :=
  load_instructions test_fadd_instrs 0 base_state.

Definition prog_fadd := run_risc_program combined_handler unit (RV32I_step.loop 12) initial_state_fadd.

Definition run_fadd : option (state * unit) :=
  run_itree 150 prog_fadd.

Lemma test_fadd_results:
  forall s x, Some (s, x) = run_fadd ->
    definitions.bv_unsigned (get_fp f3 s) = 0x40400000.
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

(** * Test Program 3: FSUB.S - Floating-Point Subtraction

    Tests FSUB.S instruction: 3.0 - 1.0 = 2.0

    Expected results:
    - f3 = 0x40000000 (2.0)
*)
Definition test_fsub_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv32I (UTYPE _ (definitions.Z_to_bv 20 0x40400) x2 LUI);  (* 3.0 *)
  encode_rv32I (STORE _ (imm12 0) x1 x2 arch.Word);
  encode_rv32I (UTYPE _ (definitions.Z_to_bv 20 0x3F800) x3 LUI);  (* 1.0 *)
  encode_rv32I (STORE _ (imm12 4) x1 x3 arch.Word);
  encode_rv32I (FLOAD _ (imm12 0) x1 f1);
  encode_rv32I (FLOAD _ (imm12 4) x1 f2);
  encode_rv32I (FARITH _ f1 f2 f3 rm_rne FSUB_S)
].

Definition initial_state_fsub : state :=
  load_instructions test_fsub_instrs 0 base_state.

Definition prog_fsub := run_risc_program combined_handler unit (RV32I_step.loop 12) initial_state_fsub.

Definition run_fsub : option (state * unit) :=
  run_itree 150 prog_fsub.

Lemma test_fsub_results:
  forall s x, Some (s, x) = run_fsub ->
    definitions.bv_unsigned (get_fp f3 s) = 0x40000000.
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

(** * Test Program 4: FMUL.S - Floating-Point Multiplication

    Tests FMUL.S instruction: 2.0 * 2.0 = 4.0

    Expected results:
    - f3 = 0x40800000 (4.0)
*)
Definition test_fmul_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv32I (UTYPE _ (definitions.Z_to_bv 20 0x40000) x2 LUI);  (* 2.0 *)
  encode_rv32I (STORE _ (imm12 0) x1 x2 arch.Word);
  encode_rv32I (FLOAD _ (imm12 0) x1 f1);
  encode_rv32I (FLOAD _ (imm12 0) x1 f2);
  encode_rv32I (FARITH _ f1 f2 f3 rm_rne FMUL_S)
].

Definition initial_state_fmul : state :=
  load_instructions test_fmul_instrs 0 base_state.

Definition prog_fmul := run_risc_program combined_handler unit (RV32I_step.loop 10) initial_state_fmul.

Definition run_fmul : option (state * unit) :=
  run_itree 150 prog_fmul.

Lemma test_fmul_results:
  forall s x, Some (s, x) = run_fmul ->
    definitions.bv_unsigned (get_fp f3 s) = 0x40800000.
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

(** * Test Program 5: FDIV.S - Floating-Point Division

    Tests FDIV.S instruction: 4.0 / 2.0 = 2.0

    Expected results:
    - f3 = 0x40000000 (2.0)
*)
Definition test_fdiv_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv32I (UTYPE _ (definitions.Z_to_bv 20 0x40800) x2 LUI);  (* 4.0 *)
  encode_rv32I (STORE _ (imm12 0) x1 x2 arch.Word);
  encode_rv32I (UTYPE _ (definitions.Z_to_bv 20 0x40000) x3 LUI);  (* 2.0 *)
  encode_rv32I (STORE _ (imm12 4) x1 x3 arch.Word);
  encode_rv32I (FLOAD _ (imm12 0) x1 f1);
  encode_rv32I (FLOAD _ (imm12 4) x1 f2);
  encode_rv32I (FARITH _ f1 f2 f3 rm_rne FDIV_S)
].

Definition initial_state_fdiv : state :=
  load_instructions test_fdiv_instrs 0 base_state.

Definition prog_fdiv := run_risc_program combined_handler unit (RV32I_step.loop 12) initial_state_fdiv.

Definition run_fdiv : option (state * unit) :=
  run_itree 150 prog_fdiv.

Lemma test_fdiv_results:
  forall s x, Some (s, x) = run_fdiv ->
    definitions.bv_unsigned (get_fp f3 s) = 0x40000000.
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

(** * Test Program 6: FSQRT.S - Floating-Point Square Root

    Tests FSQRT.S instruction: sqrt(4.0) = 2.0

    Expected results:
    - f2 = 0x40000000 (2.0)
*)
Definition test_fsqrt_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv32I (UTYPE _ (definitions.Z_to_bv 20 0x40800) x2 LUI);  (* 4.0 *)
  encode_rv32I (STORE _ (imm12 0) x1 x2 arch.Word);
  encode_rv32I (FLOAD _ (imm12 0) x1 f1);
  encode_rv32I (FSQRT _ f1 f2 rm_rne)
].

Definition initial_state_fsqrt : state :=
  load_instructions test_fsqrt_instrs 0 base_state.

Definition prog_fsqrt := run_risc_program combined_handler unit (RV32I_step.loop 10) initial_state_fsqrt.

Definition run_fsqrt : option (state * unit) :=
  run_itree 150 prog_fsqrt.

Lemma test_fsqrt_results:
  forall s x, Some (s, x) = run_fsqrt ->
    definitions.bv_unsigned (get_fp f2 s) = 0x40000000.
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

(** * Test Program 7: FMV.X.W / FMV.W.X - Move between FP and Integer Registers

    Tests FMV.X.W and FMV.W.X instructions

    0x00000: ADDI  x1, x0, 0x100     (x1 = 256, base address)
    0x00004: LUI   x2, 0x3F800       (x2 = 0x3F800000 = 1.0)
    0x00008: SW    x2, 0(x1)         (store 1.0)
    0x0000C: FLW   f1, 0(x1)         (f1 = 1.0)
    0x00010: FMV.X.W x3, f1          (x3 = bits of f1)
    0x00014: ADDI  x4, x0, 0         (x4 = 0)
    0x00018: LUI   x4, 0x40000       (x4 = 0x40000000 = 2.0)
    0x0001C: FMV.W.X f2, x4          (f2 = 2.0 from x4 bits)
    0x00020: FMV.X.W x5, f2          (x5 = bits of f2)

    Expected results:
    - x3 = 0x3F800000 (1.0 bits)
    - x5 = 0x40000000 (2.0 bits)
*)
Definition test_fmv_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv32I (UTYPE _ (definitions.Z_to_bv 20 0x3F800) x2 LUI);
  encode_rv32I (STORE _ (imm12 0) x1 x2 arch.Word);
  encode_rv32I (FLOAD _ (imm12 0) x1 f1);
  encode_rv32I (FMV_X_W _ f1 x3);
  encode_rv32I (UTYPE _ (definitions.Z_to_bv 20 0x40000) x4 LUI);
  encode_rv32I (FMV_W_X _ x4 f2);
  encode_rv32I (FMV_X_W _ f2 x5)
].

Definition initial_state_fmv : state :=
  load_instructions test_fmv_instrs 0 base_state.

Definition prog_fmv := run_risc_program combined_handler unit (RV32I_step.loop 12) initial_state_fmv.

Definition run_fmv : option (state * unit) :=
  run_itree 150 prog_fmv.

Lemma test_fmv_results:
  forall s x, Some (s, x) = run_fmv ->
    definitions.bv_unsigned (get_gp x3 s) = 0x3F800000 /\
    definitions.bv_unsigned (get_gp x5 s) = 0x40000000.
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

(** * Test Program 8: FSGNJ.S - Sign Injection Operations

    Tests FSGNJ, FSGNJN, FSGNJX instructions

    FSGNJ.S: copy sign from fs2
    FSGNJN.S: copy negated sign from fs2
    FSGNJX.S: XOR signs (used for abs when same register)

    Using 1.0 (0x3F800000) and -1.0 (0xBF800000)
*)
Definition test_fsgnj_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv32I (UTYPE _ (definitions.Z_to_bv 20 0x3F800) x2 LUI);   (* 1.0 *)
  encode_rv32I (STORE _ (imm12 0) x1 x2 arch.Word);
  encode_rv32I (UTYPE _ (definitions.Z_to_bv 20 0xBF800) x3 LUI);   (* -1.0 *)
  encode_rv32I (STORE _ (imm12 4) x1 x3 arch.Word);
  encode_rv32I (FLOAD _ (imm12 0) x1 f1);                           (* f1 = 1.0 *)
  encode_rv32I (FLOAD _ (imm12 4) x1 f2);                           (* f2 = -1.0 *)
  encode_rv32I (FSGNJ _ f1 f2 f3 FSGNJ_S);                          (* f3 = -1.0 (sign from f2) *)
  encode_rv32I (FSGNJ _ f2 f1 f4 FSGNJN_S);                         (* f4 = -1.0 (negated sign from f1 = neg) *)
  encode_rv32I (FSGNJ _ f2 f2 f5 FSGNJX_S)                          (* f5 = 1.0 (XOR neg*neg = pos) *)
].

Definition initial_state_fsgnj : state :=
  load_instructions test_fsgnj_instrs 0 base_state.

Definition prog_fsgnj := run_risc_program combined_handler unit (RV32I_step.loop 15) initial_state_fsgnj.

Definition run_fsgnj : option (state * unit) :=
  run_itree 200 prog_fsgnj.

Lemma test_fsgnj_results:
  forall s x, Some (s, x) = run_fsgnj ->
    definitions.bv_unsigned (get_fp f3 s) = 0xBF800000 /\  (* -1.0 *)
    definitions.bv_unsigned (get_fp f4 s) = 0xBF800000 /\  (* -1.0, negated sign of +1.0 *)
    definitions.bv_unsigned (get_fp f5 s) = 0x3F800000.    (* 1.0, abs(-1.0) *)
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

(** * Test Program 9: FMIN.S / FMAX.S - Min/Max Operations

    Tests FMIN.S and FMAX.S with 1.0 and 2.0

    Expected results:
    - f3 = 0x3F800000 (min(1.0, 2.0) = 1.0)
    - f4 = 0x40000000 (max(1.0, 2.0) = 2.0)
*)
Definition test_fminmax_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv32I (UTYPE _ (definitions.Z_to_bv 20 0x3F800) x2 LUI);  (* 1.0 *)
  encode_rv32I (STORE _ (imm12 0) x1 x2 arch.Word);
  encode_rv32I (UTYPE _ (definitions.Z_to_bv 20 0x40000) x3 LUI);  (* 2.0 *)
  encode_rv32I (STORE _ (imm12 4) x1 x3 arch.Word);
  encode_rv32I (FLOAD _ (imm12 0) x1 f1);
  encode_rv32I (FLOAD _ (imm12 4) x1 f2);
  encode_rv32I (FMINMAX _ f1 f2 f3 FMIN_S);
  encode_rv32I (FMINMAX _ f1 f2 f4 FMAX_S)
].

Definition initial_state_fminmax : state :=
  load_instructions test_fminmax_instrs 0 base_state.

Definition prog_fminmax := run_risc_program combined_handler unit (RV32I_step.loop 15) initial_state_fminmax.

Definition run_fminmax : option (state * unit) :=
  run_itree 200 prog_fminmax.

Lemma test_fminmax_results:
  forall s x, Some (s, x) = run_fminmax ->
    definitions.bv_unsigned (get_fp f3 s) = 0x3F800000 /\
    definitions.bv_unsigned (get_fp f4 s) = 0x40000000.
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

(** * Test Program 10: FEQ.S / FLT.S / FLE.S - Comparison Operations

    Tests floating-point comparison instructions

    Using 1.0 and 2.0:
    - FEQ.S: 1.0 == 1.0 -> 1, 1.0 == 2.0 -> 0
    - FLT.S: 1.0 < 2.0 -> 1
    - FLE.S: 2.0 <= 2.0 -> 1

    Expected results:
    - x3 = 1 (1.0 == 1.0)
    - x4 = 0 (1.0 == 2.0)
    - x5 = 1 (1.0 < 2.0)
    - x6 = 1 (2.0 <= 2.0)
*)
Definition test_fcmp_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv32I (UTYPE _ (definitions.Z_to_bv 20 0x3F800) x2 LUI);  (* 1.0 *)
  encode_rv32I (STORE _ (imm12 0) x1 x2 arch.Word);
  encode_rv32I (UTYPE _ (definitions.Z_to_bv 20 0x40000) x2 LUI);  (* 2.0 *)
  encode_rv32I (STORE _ (imm12 4) x1 x2 arch.Word);
  encode_rv32I (FLOAD _ (imm12 0) x1 f1);                          (* f1 = 1.0 *)
  encode_rv32I (FLOAD _ (imm12 4) x1 f2);                          (* f2 = 2.0 *)
  encode_rv32I (FCMP _ f1 f1 x3 FEQ_S);                            (* x3 = (1.0 == 1.0) *)
  encode_rv32I (FCMP _ f1 f2 x4 FEQ_S);                            (* x4 = (1.0 == 2.0) *)
  encode_rv32I (FCMP _ f1 f2 x5 FLT_S);                            (* x5 = (1.0 < 2.0) *)
  encode_rv32I (FCMP _ f2 f2 x6 FLE_S)                             (* x6 = (2.0 <= 2.0) *)
].

Definition initial_state_fcmp : state :=
  load_instructions test_fcmp_instrs 0 base_state.

Definition prog_fcmp := run_risc_program combined_handler unit (RV32I_step.loop 15) initial_state_fcmp.

Definition run_fcmp : option (state * unit) :=
  run_itree 200 prog_fcmp.

Lemma test_fcmp_results:
  forall s x, Some (s, x) = run_fcmp ->
    definitions.bv_unsigned (get_gp x3 s) = 1 /\
    definitions.bv_unsigned (get_gp x4 s) = 0 /\
    definitions.bv_unsigned (get_gp x5 s) = 1 /\
    definitions.bv_unsigned (get_gp x6 s) = 1.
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

(** * Test Program 11: FMADD.S - Fused Multiply-Add

    Tests FMADD.S instruction: (1.0 * 2.0) + 1.0 = 3.0

    Expected results:
    - f4 = 0x40400000 (3.0)
*)
Definition test_fmadd_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv32I (UTYPE _ (definitions.Z_to_bv 20 0x3F800) x2 LUI);  (* 1.0 *)
  encode_rv32I (STORE _ (imm12 0) x1 x2 arch.Word);
  encode_rv32I (UTYPE _ (definitions.Z_to_bv 20 0x40000) x3 LUI);  (* 2.0 *)
  encode_rv32I (STORE _ (imm12 4) x1 x3 arch.Word);
  encode_rv32I (FLOAD _ (imm12 0) x1 f1);                          (* f1 = 1.0 *)
  encode_rv32I (FLOAD _ (imm12 4) x1 f2);                          (* f2 = 2.0 *)
  encode_rv32I (FFMA _ f1 f2 f1 f4 rm_rne FMADD_S)                 (* f4 = f1*f2 + f1 = 1*2+1 = 3 *)
].

Definition initial_state_fmadd : state :=
  load_instructions test_fmadd_instrs 0 base_state.

Definition prog_fmadd := run_risc_program combined_handler unit (RV32I_step.loop 12) initial_state_fmadd.

Definition run_fmadd : option (state * unit) :=
  run_itree 150 prog_fmadd.

Lemma test_fmadd_results:
  forall s x, Some (s, x) = run_fmadd ->
    definitions.bv_unsigned (get_fp f4 s) = 0x40400000.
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

(** * Test Program 12: Simple FADD.S + FMV.X.W (exact computation)

    Tests the exact computation 2.5 + 1.0 = 3.5 and verifies the result
    is correctly transferred to an integer register via FMV.X.W.

    Float values:
    - 0x40200000 = 2.5
    - 0x3f800000 = 1.0
    - 0x40600000 = 3.5 (expected result, exact)

    Since this is an exact computation, fflags should remain 0.
*)
Definition test_fadd_fmv_instrs : list (definitions.bv 32) := [
  (* Set up base address *)
  encode_rv32I (ITYPE _ (imm12 0x100) x0 x1 ADDI);              (* x1 = 256 base addr *)
  (* Store 2.5 (0x40200000) - upper 20 bits = 0x40200, lower 12 = 0x000 *)
  encode_rv32I (UTYPE _ (definitions.Z_to_bv 20 0x40200) x2 LUI); (* x2 = 0x40200000 *)
  encode_rv32I (STORE _ (imm12 0) x1 x2 arch.Word);            (* store at 256 *)
  (* Store 1.0 (0x3f800000) - upper 20 bits = 0x3f800, lower 12 = 0x000 *)
  encode_rv32I (UTYPE _ (definitions.Z_to_bv 20 0x3f800) x3 LUI); (* x3 = 0x3f800000 *)
  encode_rv32I (STORE _ (imm12 4) x1 x3 arch.Word);            (* store at 260 *)
  (* Load floats *)
  encode_rv32I (FLOAD _ (imm12 0) x1 f1);                      (* f1 = 2.5 *)
  encode_rv32I (FLOAD _ (imm12 4) x1 f2);                      (* f2 = 1.0 *)
  (* Compute FADD.S: 2.5 + 1.0 = 3.5 *)
  encode_rv32I (FARITH _ f1 f2 f3 rm_rne FADD_S);              (* f3 = 3.5 *)
  (* Move FP result to integer register *)
  encode_rv32I (FMV_X_W _ f3 x4)                               (* x4 = bits of f3 *)
].

Definition initial_state_fadd_fmv : state :=
  load_instructions test_fadd_fmv_instrs 0 base_state.

Definition prog_fadd_fmv := run_risc_program combined_handler unit (RV32I_step.loop 15) initial_state_fadd_fmv.

Definition run_fadd_fmv : option (state * unit) :=
  run_itree 200 prog_fadd_fmv.

Lemma test_fadd_fmv_results:
  forall s x, Some (s, x) = run_fadd_fmv ->
    (* f3 should be 3.5 = 0x40600000 *)
    definitions.bv_unsigned (get_fp f3 s) = 0x40600000 /\
    (* x4 should also be 0x40600000 (FMV.X.W copies bits) *)
    definitions.bv_unsigned (get_gp x4 s) = 0x40600000.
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

(** * Test Program 13: FP Exception Flags (fflags) with inexact result

    Tests that floating-point operations correctly set exception flags in fflags CSR.

    The test performs -1234.8 + 1.1 which produces an inexact result (-1233.0),
    and then reads fflags to verify the NX (inexact) bit is set.

    fflags bits:
    - bit 0: NX (inexact)
    - bit 1: UF (underflow)
    - bit 2: OF (overflow)
    - bit 3: DZ (divide by zero)
    - bit 4: NV (invalid)

    Expected: fflags = 1 (NX bit set)
*)
Definition CSR_FFLAGS_12 : definitions.bv 12 := definitions.Z_to_bv 12 0x001.

Definition test_fflags_instrs : list (definitions.bv 32) := [
  (* Set up base address and load float values *)
  encode_rv32I (ITYPE _ (imm12 0x100) x0 x1 ADDI);              (* x1 = 256 base addr *)
  (* Store -1234.8 (0xc49a6333) using LUI + ADDI
     0xc49a6333: upper 20 = 0xc49a6, lower 12 = 0x333
     Since 0x333 has bit 11 = 0, no adjustment needed for sign extension *)
  encode_rv32I (UTYPE _ (definitions.Z_to_bv 20 0xc49a6) x2 LUI); (* x2 = 0xc49a6000 *)
  encode_rv32I (ITYPE _ (imm12 0x333) x2 x2 ADDI);             (* x2 = 0xc49a6333 *)
  encode_rv32I (STORE _ (imm12 0) x1 x2 arch.Word);            (* store at 256 *)
  (* Store 1.1 (0x3f8ccccd) using LUI + ADDI
     0x3f8ccccd: upper 20 = 0x3f8cc, lower 12 = 0xccd
     Since 0xccd has bit 11 = 1, need to add 1 to upper: 0x3f8cd
     ADDI with 0xccd will sign-extend, giving: 0x3f8cd000 + sign_ext(0xccd) = 0x3f8ccccd *)
  encode_rv32I (UTYPE _ (definitions.Z_to_bv 20 0x3f8cd) x3 LUI); (* x3 = 0x3f8cd000 *)
  encode_rv32I (ITYPE _ (imm12 0xccd) x3 x3 ADDI);             (* x3 = 0x3f8ccccd *)
  encode_rv32I (STORE _ (imm12 4) x1 x3 arch.Word);            (* store at 260 *)
  (* Clear fflags first *)
  encode_rv32I (CSRTYPE _ CSR_FFLAGS_12 x0 x0 CSRRW);          (* fflags = 0 *)
  (* Load floats and perform addition *)
  encode_rv32I (FLOAD _ (imm12 0) x1 f1);                      (* f1 = -1234.8 *)
  encode_rv32I (FLOAD _ (imm12 4) x1 f2);                      (* f2 = 1.1 *)
  encode_rv32I (FARITH _ f1 f2 f3 rm_rne FADD_S);              (* f3 = f1 + f2 = -1233.0 (inexact) *)
  (* Read fflags to verify NX bit is set *)
  encode_rv32I (CSRTYPE _ CSR_FFLAGS_12 x0 x4 CSRRS);          (* x4 = fflags *)
  (* Also move FP result to integer register for verification *)
  encode_rv32I (FMV_X_W _ f3 x5)                               (* x5 = bits of f3 *)
].

Definition initial_state_fflags : state :=
  load_instructions test_fflags_instrs 0 base_state.

Definition prog_fflags := run_risc_program combined_handler unit (RV32I_step.loop 20) initial_state_fflags.

Definition run_fflags : option (state * unit) :=
  run_itree 300 prog_fflags.

Lemma test_fflags_results:
  forall s x, Some (s, x) = run_fflags ->
    (* fflags should have NX bit (bit 0) set = 1 *)
    definitions.bv_unsigned (get_gp x4 s) = 1 /\
    (* Result should be -1233.0 = 0xc49a4000 *)
    definitions.bv_unsigned (get_gp x5 s) = 0xc49a4000.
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
