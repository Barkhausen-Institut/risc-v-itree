(** RV32I Configuration and Modules

    This module provides the RV32I configuration and instantiates
    the interpreter and step modules for 32-bit RISC-V.
*)

Require Import RiscVITree.arch.
Require Import RiscVITree.data.
Require Import RiscVITree.instruction.
Require Import RiscVITree.interpreter.
Require Import RiscVITree.interpreters.vmem_interpreter.
Require Import RiscVITree.step.
Require Import RiscVITree.rv_encdec.decoder.
Require Import RiscVITree.rv_encdec.encoder.
Require Import stdpp.fin.
From Stdlib Require Import NArith.NArith.

Local Open Scope N_scope.

(** RISC-V 32-bit configuration *)
Module RISCV32 <: config.
  Definition num_regs : nat := 32.
  Definition XLEN := 32%N.
  Definition ILEN := 32%N.
End RISCV32.

(** Instantiate the vmem interpreter for RV32I *)
Module Import RV32I_interp := VMem_Interpreter RISCV32.

(** Instantiate the step module for RV32I *)
Module Import RV32I_step := Step RISCV32 RV32I_interp.

(** Register ID type for RV32I (32 registers) *)
Definition RV32I_reg := reg_id RISCV32.num_regs.

Section RV32I_Operations.
  Context `{BitVec}.

  (** RV32I-specific decoder with 32 registers fixed *)
  Definition decode_rv32I (inst : bv 32) : option (instr (reg_id 32)) :=
    decode false RISCV32.num_regs inst.

  (** RV32I-specific encoder with 32 registers fixed *)
  Definition encode_rv32I (i : instr (reg_id 32)) : bv 32 :=
    encode false i.

End RV32I_Operations.
