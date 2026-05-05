(** RV64I Configuration and Modules

    This module provides the RV64I configuration and instantiates
    the interpreter and step modules for 64-bit RISC-V.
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

(** RISC-V 64-bit configuration *)
Module RISCV64 <: config.
  Definition num_regs : nat := 32.
  Definition XLEN := 64%N.
  Definition ILEN := 32%N.
End RISCV64.

(** Instantiate the vmem interpreter for RV64I *)
Module Import RV64I_interp := VMem_Interpreter RISCV64.

(** Instantiate the step module for RV64I *)
Module Import RV64I_step := Step RISCV64 RV64I_interp.

(** Register ID type for RV64I (32 registers) *)
Definition RV64I_reg := reg_id RISCV64.num_regs.

Section RV64I_Operations.
  Context `{BitVec}.

  (** RV64I-specific decoder with 32 registers fixed *)
  Definition decode_rv64I (inst : bv 32) : option (instr (reg_id 32)) :=
    decode true RISCV64.num_regs inst.

  (** RV64I-specific encoder with 32 registers fixed *)
  Definition encode_rv64I (i : instr (reg_id 32)) : bv 32 :=
    encode true i.

End RV64I_Operations.
