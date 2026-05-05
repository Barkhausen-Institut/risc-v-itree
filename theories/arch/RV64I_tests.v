(** RV64I Test Programs

    This module contains test programs for RV64I-specific instructions,
    demonstrating 64-bit word operations (W-suffix instructions).
*)

Require Import RiscVITree.arch.RV64I.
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

(* Import VMConfig for Sv39 mode *)
From RiscVITree.vmem Require Import VMConfig.

Import ListNotations.
Import CatNotations.
Local Open Scope N_scope.
Local Open Scope Z_scope.

Import RV64I_interp.state_mod.
Import RV64I_interp.events.

(** Combined event handler for ProcessorE +' VMemE
    Uses the layered vmem handler with Sv39 configuration *)
Definition combined_handler : (ProcessorE +' VMemE) ~> Monads.stateT state (itree void1) :=
  case_ RV64I_interp.processor_event_handler (@RV64I_interp.combined_vmem_handler Sv39 Sv39Config).

(** Load a list of instructions into memory starting at address 0
    Each instruction is 4 bytes, written in little-endian order
*)
Fixpoint load_instructions (instrs : list (definitions.bv 32)) (addr : Z) (s : state) : state :=
  match instrs with
  | [] => s
  | i :: rest =>
      let s' := RV64I_interp.vec_interp.write_word addr i s in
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

(** * Test Program 8: ADDIWOP - RV64I 32-bit Immediate Add

    Tests ADDIW instruction (RV64I only):
    ADDIW

    Binary instructions:
    0x00000: ADDIW x1, x0, 100   (x1 = sign_extend_64(100[31:0]))
    0x00004: ADDIW x2, x1, -50   (x2 = sign_extend_64((x1[31:0] + (-50))[31:0]))
    0x00008: ADDIW x3, x2, 75    (x3 = sign_extend_64((x2[31:0] + 75)[31:0]))

    Expected results:
    - x1 = 100
    - x2 = 50
    - x3 = 125
*)

(** Build instructions using the structured instr type *)
Definition test_addiw_instrs : list (definitions.bv 32) := [
  encode_rv64I (ADDIWOP _ (imm12 100) x0 x1);      (* ADDIW x1, x0, 100 *)
  encode_rv64I (ADDIWOP _ (imm12 (-50)) x1 x2);    (* ADDIW x2, x1, -50 *)
  encode_rv64I (ADDIWOP _ (imm12 75) x2 x3)        (* ADDIW x3, x2, 75 *)
].

Definition initial_state_addiw : state :=
  load_instructions test_addiw_instrs 0 base_state.

Definition prog_addiw := run_risc_program combined_handler unit (RV64I_step.loop 10) initial_state_addiw.

Definition run_addiw : option (state * unit) :=
  run_itree 100 prog_addiw.

Lemma test_addiw_results:
  forall s x, Some (s, x) = run_addiw ->
    definitions.bv_unsigned (get_gp x1 s) = 100 /\
    definitions.bv_unsigned (get_gp x2 s) = 50 /\
    definitions.bv_unsigned (get_gp x3 s) = 125.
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

(** * Test Program 9: RTYPEW - RV64I 32-bit Register Operations

    Tests all 5 RTYPEW operations (RV64I only):
    ADDW, SUBW, SLLW, SRLW, SRAW

    Binary instructions:
    0x00000: ADDI  x1, x0, 100   (x1 = 100, setup)
    0x00004: ADDI  x2, x0, 50    (x2 = 50, setup)
    0x00008: ADDW  x3, x1, x2    (x3 = sign_extend_64((x1[31:0] + x2[31:0])[31:0]))
    0x0000C: SUBW  x4, x1, x2    (x4 = sign_extend_64((x1[31:0] - x2[31:0])[31:0]))
    0x00010: ADDI  x5, x0, 2     (x5 = 2, shift amount)
    0x00014: SLLW  x6, x1, x5    (x6 = sign_extend_64((x1[31:0] << 2)[31:0]))
    0x00018: SRLW  x7, x1, x5    (x7 = sign_extend_64((x1[31:0] >> 2)[31:0]))
    0x0001C: ADDI  x8, x0, -100  (x8 = -100, for arithmetic shift)
    0x00020: SRAW  x9, x8, x5    (x9 = sign_extend_64((x8[31:0] >>> 2)[31:0]))

    Expected results:
    - x1 = 100
    - x2 = 50
    - x3 = 150
    - x4 = 50
    - x5 = 2
    - x6 = 400
    - x7 = 25
    - x8 = 18446744073709551516 (unsigned representation of -100 in 64-bit)
    - x9 = 18446744073709551591 (unsigned representation of -25 in 64-bit)

    Note: For RV64I, negative values are sign-extended to 64 bits.
    -100 in 64-bit = 0xFFFFFFFFFFFFFF9C = 18446744073709551516
    -25 in 64-bit  = 0xFFFFFFFFFFFFFFE7 = 18446744073709551591
*)
Definition test_rtypew_instrs : list (definitions.bv 32) := [
  encode_rv64I (ITYPE _ (imm12 100) x0 x1 ADDI);   (* ADDI  x1, x0, 100 *)
  encode_rv64I (ITYPE _ (imm12 50) x0 x2 ADDI);    (* ADDI  x2, x0, 50 *)
  encode_rv64I (RTYPEW _ x1 x2 x3 ADDW);           (* ADDW  x3, x1, x2 *)
  encode_rv64I (RTYPEW _ x1 x2 x4 SUBW);           (* SUBW  x4, x1, x2 *)
  encode_rv64I (ITYPE _ (imm12 2) x0 x5 ADDI);     (* ADDI  x5, x0, 2 *)
  encode_rv64I (RTYPEW _ x1 x5 x6 SLLW);           (* SLLW  x6, x1, x5 *)
  encode_rv64I (RTYPEW _ x1 x5 x7 SRLW);           (* SRLW  x7, x1, x5 *)
  encode_rv64I (ITYPE _ (imm12 (-100)) x0 x8 ADDI);(* ADDI  x8, x0, -100 *)
  encode_rv64I (RTYPEW _ x8 x5 x9 SRAW)            (* SRAW  x9, x8, x5 *)
].

Definition initial_state_rtypew : state :=
  load_instructions test_rtypew_instrs 0 base_state.

Definition prog_rtypew := run_risc_program combined_handler unit (RV64I_step.loop 15) initial_state_rtypew.

Definition run_rtypew : option (state * unit) :=
  run_itree 200 prog_rtypew.

Lemma test_rtypew_results:
  forall s x, Some (s, x) = run_rtypew ->
    definitions.bv_unsigned (get_gp x1 s) = 100 /\
    definitions.bv_unsigned (get_gp x2 s) = 50 /\
    definitions.bv_unsigned (get_gp x3 s) = 150 /\
    definitions.bv_unsigned (get_gp x4 s) = 50 /\
    definitions.bv_unsigned (get_gp x5 s) = 2 /\
    definitions.bv_unsigned (get_gp x6 s) = 400 /\
    definitions.bv_unsigned (get_gp x7 s) = 25 /\
    definitions.bv_unsigned (get_gp x8 s) = 18446744073709551516 /\
    definitions.bv_unsigned (get_gp x9 s) = 18446744073709551591.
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

(** * Test Program 10: LOAD and STORE - Memory Operations for RV64I

    Tests LOAD and STORE instructions for RV64I:
    - STORE: SB (store byte), SH (store halfword), SW (store word), SD (store doubleword)
    - LOAD: LB (load byte signed), LBU (load byte unsigned),
            LH (load halfword signed), LHU (load halfword unsigned),
            LW (load word signed), LWU (load word unsigned),
            LD (load doubleword)

    Binary instructions:
    0x00000: ADDI x1, x0, 0x100    (x1 = 256, base address for memory)
    0x00004: ADDI x2, x0, 0x7F     (x2 = 127, positive byte value)
    0x00008: SB   x2, 0(x1)        (store byte 127 at addr 256)
    0x0000C: ADDI x3, x0, -1       (x3 = -1 = 0xFF, negative byte value)
    0x00010: SB   x3, 1(x1)        (store byte 0xFF at addr 257)
    0x00014: ADDI x4, x0, 0x234    (x4 = 0x234 = 564, halfword value)
    0x00018: SH   x4, 4(x1)        (store halfword 0x234 at addr 260)
    0x0001C: LUI  x5, 0xABCDE      (x5 = 0xABCDE000, upper bits for word)
    0x00020: ADDI x5, x5, 0x123    (x5 = 0xABCDE123, full word value - negative in 32-bit)
    0x00024: SW   x5, 8(x1)        (store word at addr 264)
    0x00028: LUI  x6, 0x12345      (x6 = 0x12345000)
    0x0002C: ADDI x6, x6, 0x678    (x6 = 0x12345678)
    0x00030: SD   x6, 16(x1)       (store doubleword at addr 272)
    0x00034: LB   x7, 0(x1)        (load byte signed from addr 256)
    0x00038: LBU  x8, 1(x1)        (load byte unsigned from addr 257)
    0x0003C: LB   x9, 1(x1)        (load byte signed from addr 257)
    0x00040: LH   x10, 4(x1)       (load halfword signed from addr 260)
    0x00044: LHU  x11, 4(x1)       (load halfword unsigned from addr 260)
    0x00048: LW   x12, 8(x1)       (load word signed from addr 264)
    0x0004C: LWU  x13, 8(x1)       (load word unsigned from addr 264)
    0x00050: LD   x14, 16(x1)      (load doubleword from addr 272)

    Expected results:
    - x1 = 256
    - x7 = 127 (byte 0x7F, sign-extended)
    - x8 = 255 (byte 0xFF, zero-extended)
    - x9 = -1 (byte 0xFF sign-extended to 64-bit)
    - x10 = 564 (= 0x234, sign-extended, positive)
    - x11 = 564 (= 0x234, zero-extended)
    - x12 = sign-extended 0xABCDE123 (negative in 32-bit, sign-extended to 64-bit)
    - x13 = 0xABCDE123 (zero-extended to 64-bit)
    - x14 = 0x12345678
*)
Definition test_load_store_instrs : list (definitions.bv 32) := [
  encode_rv64I (ITYPE _ (imm12 0x100) x0 x1 ADDI);              (* ADDI x1, x0, 0x100 *)
  encode_rv64I (ITYPE _ (imm12 0x7F) x0 x2 ADDI);               (* ADDI x2, x0, 0x7F *)
  encode_rv64I (STORE _ (imm12 0) x1 x2 arch.Byte);             (* SB x2, 0(x1) *)
  encode_rv64I (ITYPE _ (imm12 (-1)) x0 x3 ADDI);               (* ADDI x3, x0, -1 *)
  encode_rv64I (STORE _ (imm12 1) x1 x3 arch.Byte);             (* SB x3, 1(x1) *)
  encode_rv64I (ITYPE _ (imm12 0x234) x0 x4 ADDI);              (* ADDI x4, x0, 0x234 *)
  encode_rv64I (STORE _ (imm12 4) x1 x4 arch.Half);             (* SH x4, 4(x1) *)
  encode_rv64I (UTYPE _ (imm20 0xABCDE) x5 LUI);                (* LUI x5, 0xABCDE *)
  encode_rv64I (ITYPE _ (imm12 0x123) x5 x5 ADDI);              (* ADDI x5, x5, 0x123 *)
  encode_rv64I (STORE _ (imm12 8) x1 x5 arch.Word);             (* SW x5, 8(x1) *)
  encode_rv64I (UTYPE _ (imm20 0x12345) x6 LUI);                (* LUI x6, 0x12345 *)
  encode_rv64I (ITYPE _ (imm12 0x678) x6 x6 ADDI);              (* ADDI x6, x6, 0x678 *)
  encode_rv64I (STORE _ (imm12 16) x1 x6 arch.Doubleword);      (* SD x6, 16(x1) *)
  encode_rv64I (LOAD _ (imm12 0) x1 x7 false arch.Byte);        (* LB x7, 0(x1) *)
  encode_rv64I (LOAD _ (imm12 1) x1 x8 true arch.Byte);         (* LBU x8, 1(x1) *)
  encode_rv64I (LOAD _ (imm12 1) x1 x9 false arch.Byte);        (* LB x9, 1(x1) *)
  encode_rv64I (LOAD _ (imm12 4) x1 x10 false arch.Half);       (* LH x10, 4(x1) *)
  encode_rv64I (LOAD _ (imm12 4) x1 x11 true arch.Half);        (* LHU x11, 4(x1) *)
  encode_rv64I (LOAD _ (imm12 8) x1 x12 false arch.Word);       (* LW x12, 8(x1) *)
  encode_rv64I (LOAD _ (imm12 8) x1 x13 true arch.Word);        (* LWU x13, 8(x1) *)
  encode_rv64I (LOAD _ (imm12 16) x1 x14 false arch.Doubleword) (* LD x14, 16(x1) *)
].

Definition initial_state_load_store : state :=
  load_instructions test_load_store_instrs 0 base_state.

Definition prog_load_store := run_risc_program combined_handler unit (RV64I_step.loop 30) initial_state_load_store.

Definition run_load_store : option (state * unit) :=
  run_itree 400 prog_load_store.

Lemma test_load_store_results:
  forall s x, Some (s, x) = run_load_store ->
    definitions.bv_unsigned (get_gp x1 s) = 256 /\
    definitions.bv_unsigned (get_gp x7 s) = 127 /\
    definitions.bv_unsigned (get_gp x8 s) = 255 /\
    definitions.bv_unsigned (get_gp x9 s) = 18446744073709551615 /\
    definitions.bv_unsigned (get_gp x10 s) = 564 /\
    definitions.bv_unsigned (get_gp x11 s) = 564 /\
    definitions.bv_unsigned (get_gp x13 s) = 2882396451 /\
    definitions.bv_unsigned (get_gp x14 s) = 305419896.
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
