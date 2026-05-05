(** This file defines the M extension instructions for RISC-V.
    M extension provides integer multiplication and division operations.

    Following sail-riscv: https://github.com/riscv/sail-riscv/blob/master/model/extensions/M/mext_insts.sail
*)

From ITree Require Import
  ITree
  Events.State
  Basics.Monad
  Core.ITreeDefinition.

From RiscVITree Require Import arch.
From RiscVITree Require Import data.
From RiscVITree Require Import events.
From RiscVITree Require Import interpreter.
From RiscVITree Require Import data.stdpp_impl.

From Stdlib Require Import NArith.NArith.
From Stdlib Require Import ZArith.

Import ITreeNotations.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Local Open Scope itree_scope.

Require stdpp.fin.

(** Operation types for RISC-V M-extension instructions. *)

(** M-type operations (RV32M/RV64M) *)
Inductive mtype_op_type : Type :=
| MUL      (* Multiply, lower XLEN bits *)
| MULH     (* Multiply high, signed × signed *)
| MULHSU   (* Multiply high, signed × unsigned *)
| MULHU    (* Multiply high, unsigned × unsigned *)
| DIV      (* Signed division *)
| DIVU     (* Unsigned division *)
| REM      (* Signed remainder *)
| REMU.    (* Unsigned remainder *)

(** M-type word operations (RV64M only) *)
Inductive mtypew_op_type : Type :=
| MULW     (* Multiply word, lower 32 bits, sign-extended *)
| DIVW     (* Signed division word *)
| DIVUW    (* Unsigned division word *)
| REMW     (* Signed remainder word *)
| REMUW.   (* Unsigned remainder word *)

Module MInst (Import config : RiscVITree.arch.config)
             (Import interpreter : Interpreter config).

Definition regidx : Type := stdpp.fin.fin num_regs.

Module Import events := interpreter.events.

Section instructions.
  Context `{BitVec}.

  (** Double width for MULH operations *)
  Definition DOUBLE_XLEN : N := (2 * XLEN)%N.

  (** Helper: Check if value is zero *)
  Definition is_zero (v : bv XLEN) : bool :=
    bv_equal v (Z_to_bv XLEN 0).

  (** Helper: Check for signed division overflow (MIN_INT / -1) *)
  Definition is_signed_div_overflow (dividend divisor : bv XLEN) : bool :=
    (* MIN_INT is the value with only the sign bit set: -2^(XLEN-1) *)
    let min_int := Z_to_bv XLEN (- Z.pow 2 (Z.of_N XLEN - 1)) in
    let minus_one := Z_to_bv XLEN (-1) in
    andb (bv_equal dividend min_int) (bv_equal divisor minus_one).

  (** MULH: Upper XLEN bits of signed × signed multiplication.
      Extend both operands with sign extension, multiply at double width,
      extract upper XLEN bits. *)
  Definition mulh_signed (rs1_val rs2_val : bv XLEN) : bv XLEN :=
    let rs1_ext := sign_extend DOUBLE_XLEN rs1_val in
    let rs2_ext := sign_extend DOUBLE_XLEN rs2_val in
    let product := bv_mul rs1_ext rs2_ext in
    bv_extract XLEN XLEN product.

  (** MULHSU: Upper XLEN bits of signed × unsigned multiplication.
      Sign-extend rs1, zero-extend rs2, multiply at double width,
      extract upper XLEN bits. *)
  Definition mulhsu_signed_unsigned (rs1_val rs2_val : bv XLEN) : bv XLEN :=
    let rs1_ext := sign_extend DOUBLE_XLEN rs1_val in
    let rs2_ext := zero_extend DOUBLE_XLEN rs2_val in
    let product := bv_mul rs1_ext rs2_ext in
    bv_extract XLEN XLEN product.

  (** MULHU: Upper XLEN bits of unsigned × unsigned multiplication.
      Zero-extend both operands, multiply at double width,
      extract upper XLEN bits. *)
  Definition mulhu_unsigned (rs1_val rs2_val : bv XLEN) : bv XLEN :=
    let rs1_ext := zero_extend DOUBLE_XLEN rs1_val in
    let rs2_ext := zero_extend DOUBLE_XLEN rs2_val in
    let product := bv_mul rs1_ext rs2_ext in
    bv_extract XLEN XLEN product.

  (** Execute M-type instruction.
      All operations use R-type format: opcode=OP (0x33), funct7=1 *)
  Definition exec_MTYPE (rs1 rs2 rd : regidx) (op : mtype_op_type)
    : itree (ProcessorE +' VMemE) ExecResult :=
    x_rs1 <- trigger (RegRead rs1);;
    x_rs2 <- trigger (RegRead rs2);;
    let result := match op with
      | MUL => bv_mul x_rs1 x_rs2

      | MULH => mulh_signed x_rs1 x_rs2

      | MULHSU => mulhsu_signed_unsigned x_rs1 x_rs2

      | MULHU => mulhu_unsigned x_rs1 x_rs2

      | DIV =>
          if is_zero x_rs2 then
            (* Division by zero: return -1 (all ones) *)
            Z_to_bv XLEN (-1)
          else if is_signed_div_overflow x_rs1 x_rs2 then
            (* Overflow: MIN_INT / -1 returns MIN_INT *)
            x_rs1
          else
            bv_quots x_rs1 x_rs2

      | DIVU =>
          if is_zero x_rs2 then
            (* Division by zero: return MAX_UINT (all ones) *)
            Z_to_bv XLEN (-1)
          else
            bv_divu x_rs1 x_rs2

      | REM =>
          if is_zero x_rs2 then
            (* Division by zero: return dividend *)
            x_rs1
          else if is_signed_div_overflow x_rs1 x_rs2 then
            (* Overflow: MIN_INT % -1 returns 0 *)
            Z_to_bv XLEN 0
          else
            bv_rems x_rs1 x_rs2

      | REMU =>
          if is_zero x_rs2 then
            (* Division by zero: return dividend *)
            x_rs1
          else
            bv_modu x_rs1 x_rs2
      end in
    trigger (RegWrite rd result);;
    ret Retire_Success.

  (** Helper for 32-bit division overflow check *)
  Definition is_signed_div_overflow_32 (dividend divisor : bv 32) : bool :=
    let min_int_32 := Z_to_bv 32 (- Z.pow 2 31) in
    let minus_one_32 := Z_to_bv 32 (-1) in
    andb (bv_equal dividend min_int_32) (bv_equal divisor minus_one_32).

  (** Helper for checking if 32-bit value is zero *)
  Definition is_zero_32 (v : bv 32) : bool :=
    bv_equal v (Z_to_bv 32 0).

  (** Execute M-type word instruction (RV64M only).
      Operations on lower 32 bits, result sign-extended to 64 bits.
      opcode=OP_32 (0x3B), funct7=1 *)
  Definition exec_MTYPEW (rs1 rs2 rd : regidx) (op : mtypew_op_type)
    : itree (ProcessorE +' VMemE) ExecResult :=
    x_rs1 <- trigger (RegRead rs1);;
    x_rs2 <- trigger (RegRead rs2);;
    let x_rs1_32 := bv_extract 0 32 x_rs1 in
    let x_rs2_32 := bv_extract 0 32 x_rs2 in
    let result_32 := match op with
      | MULW => bv_mul x_rs1_32 x_rs2_32

      | DIVW =>
          if is_zero_32 x_rs2_32 then
            Z_to_bv 32 (-1)
          else if is_signed_div_overflow_32 x_rs1_32 x_rs2_32 then
            x_rs1_32
          else
            bv_quots x_rs1_32 x_rs2_32

      | DIVUW =>
          if is_zero_32 x_rs2_32 then
            Z_to_bv 32 (-1)
          else
            bv_divu x_rs1_32 x_rs2_32

      | REMW =>
          if is_zero_32 x_rs2_32 then
            x_rs1_32
          else if is_signed_div_overflow_32 x_rs1_32 x_rs2_32 then
            Z_to_bv 32 0
          else
            bv_rems x_rs1_32 x_rs2_32

      | REMUW =>
          if is_zero_32 x_rs2_32 then
            x_rs1_32
          else
            bv_modu x_rs1_32 x_rs2_32
      end in
    (* Sign-extend 32-bit result to XLEN *)
    trigger (RegWrite rd (sign_extend XLEN result_32));;
    ret Retire_Success.

End instructions.

End MInst.
