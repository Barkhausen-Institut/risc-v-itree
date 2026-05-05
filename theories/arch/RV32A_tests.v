(** RV32A Test Programs

    This module contains test programs for the RV32A extension (atomic memory
    operations), demonstrating ATYPE operations:
    LR.W, SC.W, AMOSWAP.W, AMOADD.W, AMOXOR.W, AMOAND.W, AMOOR.W,
    AMOMIN.W, AMOMAX.W, AMOMINU.W, AMOMAXU.W
*)

Require Import RiscVITree.arch.RV32I.
Require Import RiscVITree.instruction.
Require Import RiscVITree.rv_encdec.encoder.
Require Import RiscVITree.extensions.I.base_insts.
Require Import RiscVITree.extensions.A.base_insts. 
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

(** Write a 32-bit word to memory at given address *)
Definition write_mem_word (addr : Z) (val : Z) (s : state) : state :=
  RV32I_interp.vec_interp.write_word addr (definitions.Z_to_bv 32 val) s.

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

(** * Test Program 1: LR.W/SC.W Success - Load Reserved and Store Conditional

    Tests the basic LR.W/SC.W pair for successful atomic operation.

    Memory setup:
    - Address 0x100: initial value 42

    Binary instructions:
    0x00000: ADDI  x1, x0, 0x100     (x1 = 0x100, address for LR/SC)
    0x00004: LR.W  x2, (x1)          (x2 = mem[0x100] = 42, set reservation)
    0x00008: ADDI  x3, x2, 10        (x3 = 42 + 10 = 52)
    0x0000C: SC.W  x4, x3, (x1)      (mem[0x100] = 52, x4 = 0 on success)
    0x00010: LW    x5, 0(x1)         (x5 = mem[0x100] = 52, verify write)

    Expected results:
    - x1 = 256 (0x100)
    - x2 = 42 (old value from LR)
    - x3 = 52 (new value to store)
    - x4 = 0 (SC success)
    - x5 = 52 (verify memory was written)
*)
Definition test_lr_sc_success_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv32I (ATYPE _ x1 x0 x2 arch.Word false false LR);
  encode_rv32I (ITYPE _ (imm12 10) x2 x3 ADDI);
  encode_rv32I (ATYPE _ x1 x3 x4 arch.Word false false SC);
  encode_rv32I (LOAD _ (imm12 0) x1 x5 false arch.Word)
].

Definition initial_state_lr_sc_success : state :=
  let s := load_instructions test_lr_sc_success_instrs 0 base_state in
  write_mem_word 0x100 42 s.

Definition prog_lr_sc_success := run_risc_program combined_handler unit (RV32I_step.loop 10) initial_state_lr_sc_success.

Definition run_lr_sc_success : option (state * unit) :=
  run_itree 100 prog_lr_sc_success.

Lemma test_lr_sc_success_results:
  forall s x, Some (s, x) = run_lr_sc_success ->
    definitions.bv_unsigned (get_gp x1 s) = 256 /\
    definitions.bv_unsigned (get_gp x2 s) = 42 /\
    definitions.bv_unsigned (get_gp x3 s) = 52 /\
    definitions.bv_unsigned (get_gp x4 s) = 0 /\
    definitions.bv_unsigned (get_gp x5 s) = 52.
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

(** * Test Program 2: SC.W Failure - Store Conditional without LR

    Tests SC.W failure when there's no prior reservation.

    Memory setup:
    - Address 0x100: initial value 42

    Binary instructions:
    0x00000: ADDI  x1, x0, 0x100     (x1 = 0x100, address)
    0x00004: ADDI  x2, x0, 99        (x2 = 99, value to store)
    0x00008: SC.W  x3, x2, (x1)      (x3 = 1 on failure, no prior LR)
    0x0000C: LW    x4, 0(x1)         (x4 = mem[0x100] = 42, unchanged)

    Expected results:
    - x1 = 256
    - x2 = 99
    - x3 = 1 (SC failure)
    - x4 = 42 (memory unchanged)
*)
Definition test_sc_failure_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv32I (ITYPE _ (imm12 99) x0 x2 ADDI);
  encode_rv32I (ATYPE _ x1 x2 x3 arch.Word false false SC);
  encode_rv32I (LOAD _ (imm12 0) x1 x4 false arch.Word)
].

Definition initial_state_sc_failure : state :=
  let s := load_instructions test_sc_failure_instrs 0 base_state in
  write_mem_word 0x100 42 s.

Definition prog_sc_failure := run_risc_program combined_handler unit (RV32I_step.loop 10) initial_state_sc_failure.

Definition run_sc_failure : option (state * unit) :=
  run_itree 100 prog_sc_failure.

Lemma test_sc_failure_results:
  forall s x, Some (s, x) = run_sc_failure ->
    definitions.bv_unsigned (get_gp x1 s) = 256 /\
    definitions.bv_unsigned (get_gp x2 s) = 99 /\
    definitions.bv_unsigned (get_gp x3 s) = 1 /\
    definitions.bv_unsigned (get_gp x4 s) = 42.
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

(** * Test Program 3: AMOSWAP.W - Atomic Swap

    Tests atomic swap operation: atomically swap memory with register value.

    Memory setup:
    - Address 0x100: initial value 100

    Binary instructions:
    0x00000: ADDI     x1, x0, 0x100   (x1 = 0x100, address)
    0x00004: ADDI     x2, x0, 200      (x2 = 200, new value)
    0x00008: AMOSWAP.W x3, x2, (x1)    (x3 = mem[0x100] = 100, mem[0x100] = 200)
    0x0000C: LW       x4, 0(x1)        (x4 = mem[0x100] = 200, verify)

    Expected results:
    - x1 = 256
    - x2 = 200
    - x3 = 100 (old value returned)
    - x4 = 200 (new value in memory)
*)
Definition test_amoswap_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv32I (ITYPE _ (imm12 200) x0 x2 ADDI);
  encode_rv32I (ATYPE _ x1 x2 x3 arch.Word false false AMOSWAP);
  encode_rv32I (LOAD _ (imm12 0) x1 x4 false arch.Word)
].

Definition initial_state_amoswap : state :=
  let s := load_instructions test_amoswap_instrs 0 base_state in
  write_mem_word 0x100 100 s.

Definition prog_amoswap := run_risc_program combined_handler unit (RV32I_step.loop 10) initial_state_amoswap.

Definition run_amoswap : option (state * unit) :=
  run_itree 100 prog_amoswap.

Lemma test_amoswap_results:
  forall s x, Some (s, x) = run_amoswap ->
    definitions.bv_unsigned (get_gp x1 s) = 256 /\
    definitions.bv_unsigned (get_gp x2 s) = 200 /\
    definitions.bv_unsigned (get_gp x3 s) = 100 /\
    definitions.bv_unsigned (get_gp x4 s) = 200.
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

(** * Test Program 4: AMOADD.W - Atomic Add

    Tests atomic add operation: atomically add register to memory.

    Memory setup:
    - Address 0x100: initial value 50

    Binary instructions:
    0x00000: ADDI    x1, x0, 0x100   (x1 = 0x100, address)
    0x00004: ADDI    x2, x0, 25       (x2 = 25, value to add)
    0x00008: AMOADD.W x3, x2, (x1)    (x3 = 50, mem[0x100] = 50 + 25 = 75)
    0x0000C: LW      x4, 0(x1)        (x4 = mem[0x100] = 75, verify)

    Expected results:
    - x1 = 256
    - x2 = 25
    - x3 = 50 (old value returned)
    - x4 = 75 (new value in memory)
*)
Definition test_amoadd_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv32I (ITYPE _ (imm12 25) x0 x2 ADDI);
  encode_rv32I (ATYPE _ x1 x2 x3 arch.Word false false AMOADD);
  encode_rv32I (LOAD _ (imm12 0) x1 x4 false arch.Word)
].

Definition initial_state_amoadd : state :=
  let s := load_instructions test_amoadd_instrs 0 base_state in
  write_mem_word 0x100 50 s.

Definition prog_amoadd := run_risc_program combined_handler unit (RV32I_step.loop 10) initial_state_amoadd.

Definition run_amoadd : option (state * unit) :=
  run_itree 100 prog_amoadd.

Lemma test_amoadd_results:
  forall s x, Some (s, x) = run_amoadd ->
    definitions.bv_unsigned (get_gp x1 s) = 256 /\
    definitions.bv_unsigned (get_gp x2 s) = 25 /\
    definitions.bv_unsigned (get_gp x3 s) = 50 /\
    definitions.bv_unsigned (get_gp x4 s) = 75.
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

(** * Test Program 5: AMOAND.W/AMOOR.W/AMOXOR.W - Atomic Bitwise Operations

    Tests atomic bitwise operations.

    Memory setup:
    - Address 0x100: initial value 0xFF (255)

    Binary instructions:
    0x00000: ADDI    x1, x0, 0x100   (x1 = 0x100, address)
    0x00004: ADDI    x2, x0, 0x0F     (x2 = 0x0F, mask for AND)
    0x00008: AMOAND.W x3, x2, (x1)    (x3 = 0xFF, mem[0x100] = 0xFF & 0x0F = 0x0F)
    0x0000C: ADDI    x4, x0, 0x30     (x4 = 0x30, value for OR)
    0x00010: AMOOR.W x5, x4, (x1)     (x5 = 0x0F, mem[0x100] = 0x0F | 0x30 = 0x3F)
    0x00014: ADDI    x6, x0, 0x36     (x6 = 0x36, value for XOR)
    0x00018: AMOXOR.W x7, x6, (x1)    (x7 = 0x3F, mem[0x100] = 0x3F ^ 0x36 = 0x09)
    0x0001C: LW      x8, 0(x1)        (x8 = mem[0x100] = 0x09, verify)

    Expected results:
    - x3 = 255 (0xFF, old value)
    - x5 = 15 (0x0F, after AND)
    - x7 = 63 (0x3F, after OR)
    - x8 = 9 (0x09, after XOR)
*)
Definition test_amo_bitwise_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv32I (ITYPE _ (imm12 0x0F) x0 x2 ADDI);
  encode_rv32I (ATYPE _ x1 x2 x3 arch.Word false false AMOAND);
  encode_rv32I (ITYPE _ (imm12 0x30) x0 x4 ADDI);
  encode_rv32I (ATYPE _ x1 x4 x5 arch.Word false false AMOOR);
  encode_rv32I (ITYPE _ (imm12 0x36) x0 x6 ADDI);
  encode_rv32I (ATYPE _ x1 x6 x7 arch.Word false false AMOXOR);
  encode_rv32I (LOAD _ (imm12 0) x1 x8 false arch.Word)
].

Definition initial_state_amo_bitwise : state :=
  let s := load_instructions test_amo_bitwise_instrs 0 base_state in
  write_mem_word 0x100 255 s.

Definition prog_amo_bitwise := run_risc_program combined_handler unit (RV32I_step.loop 15) initial_state_amo_bitwise.

Definition run_amo_bitwise : option (state * unit) :=
  run_itree 150 prog_amo_bitwise.

Lemma test_amo_bitwise_results:
  forall s x, Some (s, x) = run_amo_bitwise ->
    definitions.bv_unsigned (get_gp x3 s) = 255 /\
    definitions.bv_unsigned (get_gp x5 s) = 15 /\
    definitions.bv_unsigned (get_gp x7 s) = 63 /\
    definitions.bv_unsigned (get_gp x8 s) = 9.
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

(** * Test Program 6: AMOMIN.W/AMOMAX.W - Atomic Signed Min/Max

    Tests atomic signed minimum and maximum operations.

    Memory setup:
    - Address 0x100: initial value -10 (signed) = 4294967286 (unsigned)

    Binary instructions:
    0x00000: ADDI    x1, x0, 0x100   (x1 = 0x100, address)
    0x00004: ADDI    x2, x0, 5        (x2 = 5)
    0x00008: AMOMIN.W x3, x2, (x1)    (x3 = -10, mem[0x100] = min(-10, 5) = -10)
    0x0000C: ADDI    x4, x0, -20      (x4 = -20)
    0x00010: AMOMIN.W x5, x4, (x1)    (x5 = -10, mem[0x100] = min(-10, -20) = -20)
    0x00014: ADDI    x6, x0, -15      (x6 = -15)
    0x00018: AMOMAX.W x7, x6, (x1)    (x7 = -20, mem[0x100] = max(-20, -15) = -15)
    0x0001C: LW      x8, 0(x1)        (x8 = mem[0x100] = -15, verify)

    Expected results:
    - x3 = 4294967286 (= -10 unsigned)
    - x5 = 4294967286 (= -10 unsigned)
    - x7 = 4294967276 (= -20 unsigned)
    - x8 = 4294967281 (= -15 unsigned)
*)
Definition test_amo_minmax_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv32I (ITYPE _ (imm12 5) x0 x2 ADDI);
  encode_rv32I (ATYPE _ x1 x2 x3 arch.Word false false AMOMIN);
  encode_rv32I (ITYPE _ (imm12 (-20)) x0 x4 ADDI);
  encode_rv32I (ATYPE _ x1 x4 x5 arch.Word false false AMOMIN);
  encode_rv32I (ITYPE _ (imm12 (-15)) x0 x6 ADDI);
  encode_rv32I (ATYPE _ x1 x6 x7 arch.Word false false AMOMAX);
  encode_rv32I (LOAD _ (imm12 0) x1 x8 false arch.Word)
].

Definition initial_state_amo_minmax : state :=
  let s := load_instructions test_amo_minmax_instrs 0 base_state in
  (* -10 as 32-bit unsigned = 4294967286 *)
  write_mem_word 0x100 (-10) s.

Definition prog_amo_minmax := run_risc_program combined_handler unit (RV32I_step.loop 15) initial_state_amo_minmax.

Definition run_amo_minmax : option (state * unit) :=
  run_itree 150 prog_amo_minmax.

Lemma test_amo_minmax_results:
  forall s x, Some (s, x) = run_amo_minmax ->
    definitions.bv_unsigned (get_gp x3 s) = 4294967286 /\
    definitions.bv_unsigned (get_gp x5 s) = 4294967286 /\
    definitions.bv_unsigned (get_gp x7 s) = 4294967276 /\
    definitions.bv_unsigned (get_gp x8 s) = 4294967281.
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

(** * Test Program 7: AMOMINU.W/AMOMAXU.W - Atomic Unsigned Min/Max

    Tests atomic unsigned minimum and maximum operations.

    Memory setup:
    - Address 0x100: initial value 100

    Binary instructions:
    0x00000: ADDI     x1, x0, 0x100  (x1 = 0x100, address)
    0x00004: ADDI     x2, x0, 50      (x2 = 50)
    0x00008: AMOMINU.W x3, x2, (x1)   (x3 = 100, mem[0x100] = minu(100, 50) = 50)
    0x0000C: ADDI     x4, x0, 75      (x4 = 75)
    0x00010: AMOMAXU.W x5, x4, (x1)   (x5 = 50, mem[0x100] = maxu(50, 75) = 75)
    0x00014: LW       x6, 0(x1)       (x6 = mem[0x100] = 75, verify)

    Expected results:
    - x3 = 100 (old value)
    - x5 = 50 (after minu)
    - x6 = 75 (after maxu)
*)
Definition test_amo_minmaxu_instrs : list (definitions.bv 32) := [
  encode_rv32I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv32I (ITYPE _ (imm12 50) x0 x2 ADDI);
  encode_rv32I (ATYPE _ x1 x2 x3 arch.Word false false AMOMINU);
  encode_rv32I (ITYPE _ (imm12 75) x0 x4 ADDI);
  encode_rv32I (ATYPE _ x1 x4 x5 arch.Word false false AMOMAXU);
  encode_rv32I (LOAD _ (imm12 0) x1 x6 false arch.Word)
].

Definition initial_state_amo_minmaxu : state :=
  let s := load_instructions test_amo_minmaxu_instrs 0 base_state in
  write_mem_word 0x100 100 s.

Definition prog_amo_minmaxu := run_risc_program combined_handler unit (RV32I_step.loop 12) initial_state_amo_minmaxu.

Definition run_amo_minmaxu : option (state * unit) :=
  run_itree 120 prog_amo_minmaxu.

Lemma test_amo_minmaxu_results:
  forall s x, Some (s, x) = run_amo_minmaxu ->
    definitions.bv_unsigned (get_gp x3 s) = 100 /\
    definitions.bv_unsigned (get_gp x5 s) = 50 /\
    definitions.bv_unsigned (get_gp x6 s) = 75.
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
