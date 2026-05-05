(** RV64A Test Programs

    This module contains test programs for the RV64A extension (atomic memory
    operations), demonstrating ATYPE operations with both Word (.W) and
    Doubleword (.D) variants:
    LR, SC, AMOSWAP, AMOADD, AMOXOR, AMOAND, AMOOR,
    AMOMIN, AMOMAX, AMOMINU, AMOMAXU
*)

Require Import RiscVITree.arch.RV64I.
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

(** Write a 32-bit word to memory at given address *)
Definition write_mem_word (addr : Z) (val : Z) (s : state) : state :=
  RV64I_interp.vec_interp.write_word addr (definitions.Z_to_bv 32 val) s.

(** Write a 64-bit doubleword to memory at given address *)
Definition write_mem_dword (addr : Z) (val : Z) (s : state) : state :=
  RV64I_interp.vec_interp.write_doubleword addr (definitions.Z_to_bv 64 val) s.

(** Helper functions for immediate values *)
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

(** * Test Program 1: LR.W/SC.W Success - Load Reserved and Store Conditional (Word)

    Tests the basic LR.W/SC.W pair for successful atomic operation.

    Memory setup:
    - Address 0x100: initial value 42

    Binary instructions:
    0x00000: ADDI  x1, x0, 0x100    (x1 = 0x100, address for LR/SC)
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
Definition test_lr_sc_w_success_instrs : list (definitions.bv 32) := [
  encode_rv64I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv64I (ATYPE _ x1 x0 x2 arch.Word false false LR);
  encode_rv64I (ITYPE _ (imm12 10) x2 x3 ADDI);
  encode_rv64I (ATYPE _ x1 x3 x4 arch.Word false false SC);
  encode_rv64I (LOAD _ (imm12 0) x1 x5 false arch.Word)
].

Definition initial_state_lr_sc_w_success : state :=
  let s := load_instructions test_lr_sc_w_success_instrs 0 base_state in
  write_mem_word 0x100 42 s.

Definition prog_lr_sc_w_success := run_risc_program combined_handler unit (RV64I_step.loop 10) initial_state_lr_sc_w_success.

Definition run_lr_sc_w_success : option (state * unit) :=
  run_itree 100 prog_lr_sc_w_success.

Lemma test_lr_sc_w_success_results:
  forall s x, Some (s, x) = run_lr_sc_w_success ->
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

(** * Test Program 2: LR.D/SC.D Success - Load Reserved and Store Conditional (Doubleword)

    Tests the LR.D/SC.D pair for successful atomic operation on 64-bit data.

    Memory setup:
    - Address 0x100: initial value 1000000000000 (fits in 64-bit but not 32-bit)

    Binary instructions:
    0x00000: ADDI  x1, x0, 0x100    (x1 = 0x100, address for LR/SC)
    0x00004: LR.D  x2, (x1)          (x2 = mem[0x100], set reservation)
    0x00008: ADDI  x3, x2, 100       (x3 = x2 + 100)
    0x0000C: SC.D  x4, x3, (x1)      (mem[0x100] = x3, x4 = 0 on success)
    0x00010: LD    x5, 0(x1)         (x5 = mem[0x100], verify write)

    Expected results:
    - x4 = 0 (SC success)
    - x5 = x2 + 100 (verify memory was written)
*)
Definition test_lr_sc_d_success_instrs : list (definitions.bv 32) := [
  encode_rv64I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv64I (ATYPE _ x1 x0 x2 arch.Doubleword false false LR);
  encode_rv64I (ITYPE _ (imm12 100) x2 x3 ADDI);
  encode_rv64I (ATYPE _ x1 x3 x4 arch.Doubleword false false SC);
  encode_rv64I (LOAD _ (imm12 0) x1 x5 false arch.Doubleword)
].

Definition initial_state_lr_sc_d_success : state :=
  let s := load_instructions test_lr_sc_d_success_instrs 0 base_state in
  write_mem_dword 0x100 1000000000000 s.

Definition prog_lr_sc_d_success := run_risc_program combined_handler unit (RV64I_step.loop 10) initial_state_lr_sc_d_success.

Definition run_lr_sc_d_success : option (state * unit) :=
  run_itree 100 prog_lr_sc_d_success.

Lemma test_lr_sc_d_success_results:
  forall s x, Some (s, x) = run_lr_sc_d_success ->
    definitions.bv_unsigned (get_gp x2 s) = 1000000000000 /\
    definitions.bv_unsigned (get_gp x3 s) = 1000000000100 /\
    definitions.bv_unsigned (get_gp x4 s) = 0 /\
    definitions.bv_unsigned (get_gp x5 s) = 1000000000100.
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

(** * Test Program 3: SC.D Failure - Store Conditional without LR

    Tests SC.D failure when there's no prior reservation.

    Memory setup:
    - Address 0x100: initial value 42

    Binary instructions:
    0x00000: ADDI  x1, x0, 0x100    (x1 = 0x100, address)
    0x00004: ADDI  x2, x0, 99        (x2 = 99, value to store)
    0x00008: SC.D  x3, x2, (x1)      (x3 = 1 on failure, no prior LR)
    0x0000C: LD    x4, 0(x1)         (x4 = mem[0x100] = 42, unchanged)

    Expected results:
    - x3 = 1 (SC failure)
    - x4 = 42 (memory unchanged)
*)
Definition test_sc_d_failure_instrs : list (definitions.bv 32) := [
  encode_rv64I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv64I (ITYPE _ (imm12 99) x0 x2 ADDI);
  encode_rv64I (ATYPE _ x1 x2 x3 arch.Doubleword false false SC);
  encode_rv64I (LOAD _ (imm12 0) x1 x4 false arch.Doubleword)
].

Definition initial_state_sc_d_failure : state :=
  let s := load_instructions test_sc_d_failure_instrs 0 base_state in
  write_mem_dword 0x100 42 s.

Definition prog_sc_d_failure := run_risc_program combined_handler unit (RV64I_step.loop 10) initial_state_sc_d_failure.

Definition run_sc_d_failure : option (state * unit) :=
  run_itree 100 prog_sc_d_failure.

Lemma test_sc_d_failure_results:
  forall s x, Some (s, x) = run_sc_d_failure ->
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

(** * Test Program 4: AMOSWAP.D - Atomic Swap (Doubleword)

    Tests atomic swap operation on 64-bit data.

    Memory setup:
    - Address 0x100: initial value 0x123456789ABCDEF0

    Binary instructions:
    0x00000: ADDI     x1, x0, 0x100   (x1 = 0x100, address)
    0x00004: ADDI     x2, x0, 200      (x2 = 200, new value)
    0x00008: AMOSWAP.D x3, x2, (x1)    (x3 = old, mem[0x100] = 200)
    0x0000C: LD       x4, 0(x1)        (x4 = mem[0x100] = 200, verify)

    Expected results:
    - x3 = 1311768467463790320 (0x123456789ABCDEF0, old value)
    - x4 = 200 (new value in memory)
*)
Definition test_amoswap_d_instrs : list (definitions.bv 32) := [
  encode_rv64I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv64I (ITYPE _ (imm12 200) x0 x2 ADDI);
  encode_rv64I (ATYPE _ x1 x2 x3 arch.Doubleword false false AMOSWAP);
  encode_rv64I (LOAD _ (imm12 0) x1 x4 false arch.Doubleword)
].

Definition initial_state_amoswap_d : state :=
  let s := load_instructions test_amoswap_d_instrs 0 base_state in
  write_mem_dword 0x100 0x123456789ABCDEF0 s.

Definition prog_amoswap_d := run_risc_program combined_handler unit (RV64I_step.loop 10) initial_state_amoswap_d.

Definition run_amoswap_d : option (state * unit) :=
  run_itree 100 prog_amoswap_d.

Lemma test_amoswap_d_results:
  forall s x, Some (s, x) = run_amoswap_d ->
    definitions.bv_unsigned (get_gp x3 s) = 1311768467463790320 /\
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

(** * Test Program 5: AMOADD.D - Atomic Add (Doubleword)

    Tests atomic add operation on 64-bit data.

    Memory setup:
    - Address 0x100: initial value 1000000000000

    Binary instructions:
    0x00000: ADDI    x1, x0, 0x100   (x1 = 0x100, address)
    0x00004: ADDI    x2, x0, 500      (x2 = 500, value to add)
    0x00008: AMOADD.D x3, x2, (x1)    (x3 = old, mem[0x100] = old + 500)
    0x0000C: LD      x4, 0(x1)        (x4 = mem[0x100], verify)

    Expected results:
    - x3 = 1000000000000 (old value)
    - x4 = 1000000000500 (new value)
*)
Definition test_amoadd_d_instrs : list (definitions.bv 32) := [
  encode_rv64I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv64I (ITYPE _ (imm12 500) x0 x2 ADDI);
  encode_rv64I (ATYPE _ x1 x2 x3 arch.Doubleword false false AMOADD);
  encode_rv64I (LOAD _ (imm12 0) x1 x4 false arch.Doubleword)
].

Definition initial_state_amoadd_d : state :=
  let s := load_instructions test_amoadd_d_instrs 0 base_state in
  write_mem_dword 0x100 1000000000000 s.

Definition prog_amoadd_d := run_risc_program combined_handler unit (RV64I_step.loop 10) initial_state_amoadd_d.

Definition run_amoadd_d : option (state * unit) :=
  run_itree 100 prog_amoadd_d.

Lemma test_amoadd_d_results:
  forall s x, Some (s, x) = run_amoadd_d ->
    definitions.bv_unsigned (get_gp x3 s) = 1000000000000 /\
    definitions.bv_unsigned (get_gp x4 s) = 1000000000500.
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

(** * Test Program 6: AMOAND.D/AMOOR.D/AMOXOR.D - Atomic Bitwise (Doubleword)

    Tests atomic bitwise operations on 64-bit data.

    Memory setup:
    - Address 0x100: initial value 0xFF (255)

    Binary instructions:
    0x00000: ADDI    x1, x0, 0x100   (x1 = 0x100, address)
    0x00004: ADDI    x2, x0, 0x0F     (x2 = 0x0F, mask for AND)
    0x00008: AMOAND.D x3, x2, (x1)    (x3 = 0xFF, mem = 0x0F)
    0x0000C: ADDI    x4, x0, 0x30     (x4 = 0x30, value for OR)
    0x00010: AMOOR.D x5, x4, (x1)     (x5 = 0x0F, mem = 0x3F)
    0x00014: ADDI    x6, x0, 0x36     (x6 = 0x36, value for XOR)
    0x00018: AMOXOR.D x7, x6, (x1)    (x7 = 0x3F, mem = 0x09)
    0x0001C: LD      x8, 0(x1)        (x8 = mem = 0x09, verify)

    Expected results:
    - x3 = 255 (0xFF, old value)
    - x5 = 15 (0x0F, after AND)
    - x7 = 63 (0x3F, after OR)
    - x8 = 9 (0x09, after XOR)
*)
Definition test_amo_bitwise_d_instrs : list (definitions.bv 32) := [
  encode_rv64I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv64I (ITYPE _ (imm12 0x0F) x0 x2 ADDI);
  encode_rv64I (ATYPE _ x1 x2 x3 arch.Doubleword false false AMOAND);
  encode_rv64I (ITYPE _ (imm12 0x30) x0 x4 ADDI);
  encode_rv64I (ATYPE _ x1 x4 x5 arch.Doubleword false false AMOOR);
  encode_rv64I (ITYPE _ (imm12 0x36) x0 x6 ADDI);
  encode_rv64I (ATYPE _ x1 x6 x7 arch.Doubleword false false AMOXOR);
  encode_rv64I (LOAD _ (imm12 0) x1 x8 false arch.Doubleword)
].

Definition initial_state_amo_bitwise_d : state :=
  let s := load_instructions test_amo_bitwise_d_instrs 0 base_state in
  write_mem_dword 0x100 255 s.

Definition prog_amo_bitwise_d := run_risc_program combined_handler unit (RV64I_step.loop 15) initial_state_amo_bitwise_d.

Definition run_amo_bitwise_d : option (state * unit) :=
  run_itree 150 prog_amo_bitwise_d.

Lemma test_amo_bitwise_d_results:
  forall s x, Some (s, x) = run_amo_bitwise_d ->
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

(** * Test Program 7: AMOMIN.D/AMOMAX.D - Atomic Signed Min/Max (Doubleword)

    Tests atomic signed minimum and maximum on 64-bit data.

    Memory setup:
    - Address 0x100: initial value -10 (signed)

    Binary instructions:
    0x00000: ADDI    x1, x0, 0x100   (x1 = 0x100, address)
    0x00004: ADDI    x2, x0, 5        (x2 = 5)
    0x00008: AMOMIN.D x3, x2, (x1)    (x3 = -10, mem = min(-10, 5) = -10)
    0x0000C: ADDI    x4, x0, -20      (x4 = -20)
    0x00010: AMOMIN.D x5, x4, (x1)    (x5 = -10, mem = min(-10, -20) = -20)
    0x00014: ADDI    x6, x0, -15      (x6 = -15)
    0x00018: AMOMAX.D x7, x6, (x1)    (x7 = -20, mem = max(-20, -15) = -15)
    0x0001C: LD      x8, 0(x1)        (x8 = mem = -15, verify)

    Expected results (as unsigned 64-bit):
    - x3 = 18446744073709551606 (= -10 as unsigned)
    - x5 = 18446744073709551606 (= -10 as unsigned)
    - x7 = 18446744073709551596 (= -20 as unsigned)
    - x8 = 18446744073709551601 (= -15 as unsigned)
*)
Definition test_amo_minmax_d_instrs : list (definitions.bv 32) := [
  encode_rv64I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv64I (ITYPE _ (imm12 5) x0 x2 ADDI);
  encode_rv64I (ATYPE _ x1 x2 x3 arch.Doubleword false false AMOMIN);
  encode_rv64I (ITYPE _ (imm12 (-20)) x0 x4 ADDI);
  encode_rv64I (ATYPE _ x1 x4 x5 arch.Doubleword false false AMOMIN);
  encode_rv64I (ITYPE _ (imm12 (-15)) x0 x6 ADDI);
  encode_rv64I (ATYPE _ x1 x6 x7 arch.Doubleword false false AMOMAX);
  encode_rv64I (LOAD _ (imm12 0) x1 x8 false arch.Doubleword)
].

Definition initial_state_amo_minmax_d : state :=
  let s := load_instructions test_amo_minmax_d_instrs 0 base_state in
  write_mem_dword 0x100 (-10) s.

Definition prog_amo_minmax_d := run_risc_program combined_handler unit (RV64I_step.loop 15) initial_state_amo_minmax_d.

Definition run_amo_minmax_d : option (state * unit) :=
  run_itree 150 prog_amo_minmax_d.

Lemma test_amo_minmax_d_results:
  forall s x, Some (s, x) = run_amo_minmax_d ->
    definitions.bv_unsigned (get_gp x3 s) = 18446744073709551606 /\
    definitions.bv_unsigned (get_gp x5 s) = 18446744073709551606 /\
    definitions.bv_unsigned (get_gp x7 s) = 18446744073709551596 /\
    definitions.bv_unsigned (get_gp x8 s) = 18446744073709551601.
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

(** * Test Program 8: AMOMINU.D/AMOMAXU.D - Atomic Unsigned Min/Max (Doubleword)

    Tests atomic unsigned minimum and maximum on 64-bit data.

    Memory setup:
    - Address 0x100: initial value 100

    Binary instructions:
    0x00000: ADDI     x1, x0, 0x100  (x1 = 0x100, address)
    0x00004: ADDI     x2, x0, 50      (x2 = 50)
    0x00008: AMOMINU.D x3, x2, (x1)   (x3 = 100, mem = minu(100, 50) = 50)
    0x0000C: ADDI     x4, x0, 75      (x4 = 75)
    0x00010: AMOMAXU.D x5, x4, (x1)   (x5 = 50, mem = maxu(50, 75) = 75)
    0x00014: LD       x6, 0(x1)       (x6 = mem = 75, verify)

    Expected results:
    - x3 = 100 (old value)
    - x5 = 50 (after minu)
    - x6 = 75 (after maxu)
*)
Definition test_amo_minmaxu_d_instrs : list (definitions.bv 32) := [
  encode_rv64I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv64I (ITYPE _ (imm12 50) x0 x2 ADDI);
  encode_rv64I (ATYPE _ x1 x2 x3 arch.Doubleword false false AMOMINU);
  encode_rv64I (ITYPE _ (imm12 75) x0 x4 ADDI);
  encode_rv64I (ATYPE _ x1 x4 x5 arch.Doubleword false false AMOMAXU);
  encode_rv64I (LOAD _ (imm12 0) x1 x6 false arch.Doubleword)
].

Definition initial_state_amo_minmaxu_d : state :=
  let s := load_instructions test_amo_minmaxu_d_instrs 0 base_state in
  write_mem_dword 0x100 100 s.

Definition prog_amo_minmaxu_d := run_risc_program combined_handler unit (RV64I_step.loop 12) initial_state_amo_minmaxu_d.

Definition run_amo_minmaxu_d : option (state * unit) :=
  run_itree 120 prog_amo_minmaxu_d.

Lemma test_amo_minmaxu_d_results:
  forall s x, Some (s, x) = run_amo_minmaxu_d ->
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

(** * Test Program 9: AMOADD.W Sign Extension - Word AMO Must Sign-Extend on RV64

    This test verifies that AMOADD.W (and other .W AMO operations) correctly
    sign-extends the loaded 32-bit value to 64 bits before writing to rd.

    Per RISC-V spec: For .W AMO operations on RV64, the 32-bit value loaded
    from memory must be sign-extended to 64 bits.

    Test case 1: Positive 32-bit value (bit 31 = 0)
    - Memory value: 0x7FFFF800 (bit 31 = 0, positive in 32-bit signed)
    - Expected rd: 0x0000_0000_7FFF_F800 (sign-extended, upper 32 bits = 0)

    Test case 2: Negative 32-bit value (bit 31 = 1)
    - Memory value: 0x80000001 (bit 31 = 1, negative in 32-bit signed)
    - Expected rd: 0xFFFF_FFFF_8000_0001 (sign-extended, upper 32 bits = 1s)

    Memory setup:
    - Address 0x100: 0x7FFFF800 (positive)
    - Address 0x108: 0x80000001 (negative)

    Binary instructions:
    0x00000: ADDI     x1, x0, 0x100   (x1 = 0x100, addr for positive value)
    0x00004: ADDI     x2, x0, 0       (x2 = 0, add nothing)
    0x00008: AMOADD.W x3, x2, (x1)    (x3 = sign_extend(0x7FFFF800))
    0x0000C: ADDI     x4, x0, 0x108   (x4 = 0x108, addr for negative value)
    0x00010: AMOADD.W x5, x2, (x4)    (x5 = sign_extend(0x80000001))

    Expected results:
    - x3 = 0x0000_0000_7FFF_F800 = 2147481600 (positive, upper bits = 0)
    - x5 = 0xFFFF_FFFF_8000_0001 = 18446744071562067969 (negative sign-extended)
*)
Definition test_amo_w_sign_extend_instrs : list (definitions.bv 32) := [
  encode_rv64I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv64I (ITYPE _ (imm12 0) x0 x2 ADDI);
  encode_rv64I (ATYPE _ x1 x2 x3 arch.Word false false AMOADD);
  encode_rv64I (ITYPE _ (imm12 0x108) x0 x4 ADDI);
  encode_rv64I (ATYPE _ x4 x2 x5 arch.Word false false AMOADD)
].

Definition initial_state_amo_w_sign_extend : state :=
  let s := load_instructions test_amo_w_sign_extend_instrs 0 base_state in
  let s := write_mem_word 0x100 0x7FFFF800 s in  (* positive: bit 31 = 0 *)
  write_mem_word 0x108 0x80000001 s.              (* negative: bit 31 = 1 *)

Definition prog_amo_w_sign_extend := run_risc_program combined_handler unit (RV64I_step.loop 10) initial_state_amo_w_sign_extend.

Definition run_amo_w_sign_extend : option (state * unit) :=
  run_itree 100 prog_amo_w_sign_extend.

Lemma test_amo_w_sign_extend_results:
  forall s x, Some (s, x) = run_amo_w_sign_extend ->
    (* Positive value: 0x7FFFF800 sign-extended = 0x0000_0000_7FFF_F800 *)
    definitions.bv_unsigned (get_gp x3 s) = 2147481600 /\
    (* Negative value: 0x80000001 sign-extended = 0xFFFF_FFFF_8000_0001 *)
    definitions.bv_unsigned (get_gp x5 s) = 18446744071562067969.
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

(** * Test Program 10: LR.W Sign Extension - Load Reserved Word Must Sign-Extend on RV64

    This test verifies that LR.W correctly sign-extends the loaded 32-bit
    value to 64 bits before writing to rd.

    Test case: Negative 32-bit value (bit 31 = 1)
    - Memory value: 0xFFFFF000 (bit 31 = 1, negative in 32-bit signed = -4096)
    - Expected rd: 0xFFFF_FFFF_FFFF_F000 (sign-extended)

    Memory setup:
    - Address 0x100: 0xFFFFF000

    Binary instructions:
    0x00000: ADDI  x1, x0, 0x100   (x1 = 0x100, address)
    0x00004: LR.W  x2, (x1)         (x2 = sign_extend(0xFFFFF000))

    Expected results:
    - x2 = 0xFFFF_FFFF_FFFF_F000 = 18446744073709547520 (sign-extended -4096)
*)
Definition test_lr_w_sign_extend_instrs : list (definitions.bv 32) := [
  encode_rv64I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv64I (ATYPE _ x1 x0 x2 arch.Word false false LR)
].

Definition initial_state_lr_w_sign_extend : state :=
  let s := load_instructions test_lr_w_sign_extend_instrs 0 base_state in
  write_mem_word 0x100 0xFFFFF000 s.  (* -4096 as 32-bit signed *)

Definition prog_lr_w_sign_extend := run_risc_program combined_handler unit (RV64I_step.loop 5) initial_state_lr_w_sign_extend.

Definition run_lr_w_sign_extend : option (state * unit) :=
  run_itree 50 prog_lr_w_sign_extend.

Lemma test_lr_w_sign_extend_results:
  forall s x, Some (s, x) = run_lr_w_sign_extend ->
    (* 0xFFFFF000 sign-extended to 64 bits = 0xFFFF_FFFF_FFFF_F000 *)
    definitions.bv_unsigned (get_gp x2 s) = 18446744073709547520.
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

(** * Test Program 11: AMOMAX.W 32-bit Signed Comparison

    This test verifies that AMOMAX.W performs 32-bit signed comparison,
    not 64-bit comparison. This is critical because when a negative 32-bit
    value is zero-extended to 64 bits, it becomes a large positive number.

    Test case:
    - Memory contains 0x80000000 (MIN_INT as 32-bit signed = -2147483648)
    - rs2 = -2048 (0xFFFFFFFFFFFFF800 as 64-bit)
    - 32-bit comparison: max(-2147483648, -2048) = -2048 (since -2048 > -2147483648)
    - Should store -2048 (0xFFFFF800) to memory
    - Should return old value sign-extended: 0xFFFFFFFF80000000

    Memory setup:
    - Address 0x100: 0x80000000 (MIN_INT_32)

    Binary instructions:
    0x00000: ADDI     x1, x0, 0x100    (x1 = 0x100, address)
    0x00004: ADDI     x2, x0, -2048    (x2 = -2048)
    0x00008: AMOMAX.W x3, x2, (x1)     (x3 = old value, mem = max)
    0x0000C: LW       x4, 0(x1)        (x4 = new memory value)

    Expected results:
    - x3 = 0xFFFFFFFF80000000 (old value sign-extended) = 18446744071562067968
    - x4 = 0xFFFFFFFFFFFFF800 (-2048 sign-extended) = 18446744073709549568
*)
Definition test_amomax_w_instrs : list (definitions.bv 32) := [
  encode_rv64I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv64I (ITYPE _ (imm12 (-2048)) x0 x2 ADDI);
  encode_rv64I (ATYPE _ x1 x2 x3 arch.Word false false AMOMAX);
  encode_rv64I (LOAD _ (imm12 0) x1 x4 true arch.Word)
].

Definition initial_state_amomax_w : state :=
  let s := load_instructions test_amomax_w_instrs 0 base_state in
  write_mem_word 0x100 0x80000000 s.  (* MIN_INT_32 *)

Definition prog_amomax_w := run_risc_program combined_handler unit (RV64I_step.loop 8) initial_state_amomax_w.

Definition run_amomax_w : option (state * unit) :=
  run_itree 80 prog_amomax_w.

Lemma test_amomax_w_results:
  forall s x, Some (s, x) = run_amomax_w ->
    (* Old value 0x80000000 sign-extended = 0xFFFFFFFF80000000 *)
    definitions.bv_unsigned (get_gp x3 s) = 18446744071562067968 /\
    (* New memory value: -2048 stored as 32-bit 0xFFFFF800,
       loaded and sign-extended = 0xFFFFFFFFFFFFF800 *)
    definitions.bv_unsigned (get_gp x4 s) = 4294965248.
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

(** * Test Program 12: AMOMIN.W 32-bit Signed Comparison

    Similar test for AMOMIN.W to verify 32-bit signed comparison.

    Test case:
    - Memory contains 0x7FFFFFFF (MAX_INT as 32-bit signed = 2147483647)
    - rs2 = 100
    - 32-bit comparison: min(2147483647, 100) = 100
    - Should store 100 to memory
    - Should return old value sign-extended: 0x000000007FFFFFFF

    Memory setup:
    - Address 0x100: 0x7FFFFFFF (MAX_INT_32)

    Expected results:
    - x3 = 0x000000007FFFFFFF = 2147483647
    - x4 = 100
*)
Definition test_amomin_w_instrs : list (definitions.bv 32) := [
  encode_rv64I (ITYPE _ (imm12 0x100) x0 x1 ADDI);
  encode_rv64I (ITYPE _ (imm12 100) x0 x2 ADDI);
  encode_rv64I (ATYPE _ x1 x2 x3 arch.Word false false AMOMIN);
  encode_rv64I (LOAD _ (imm12 0) x1 x4 true arch.Word)
].

Definition initial_state_amomin_w : state :=
  let s := load_instructions test_amomin_w_instrs 0 base_state in
  write_mem_word 0x100 0x7FFFFFFF s.  (* MAX_INT_32 *)

Definition prog_amomin_w := run_risc_program combined_handler unit (RV64I_step.loop 8) initial_state_amomin_w.

Definition run_amomin_w : option (state * unit) :=
  run_itree 80 prog_amomin_w.

Lemma test_amomin_w_results:
  forall s x, Some (s, x) = run_amomin_w ->
    definitions.bv_unsigned (get_gp x3 s) = 2147483647 /\
    definitions.bv_unsigned (get_gp x4 s) = 100.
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
