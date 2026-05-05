(** This file defines the Zicsr extension instructions for RISC-V.
    Zicsr extension provides Control and Status Register (CSR) operations.

    Following sail-riscv: https://github.com/riscv/sail-riscv/blob/master/model/csr/insts.sail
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
From RiscVITree.extensions.Zicsr Require Import csr_addrs.

From Stdlib Require Import NArith.NArith.
From Stdlib Require Import ZArith.

Import ITreeNotations.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Local Open Scope itree_scope.

Require stdpp.fin.

(** Operation types for RISC-V Zicsr extension instructions. *)

(** CSR-type operations (register source) *)
Inductive csrtype_op_type : Type :=
| CSRRW    (* Atomic Read/Write CSR *)
| CSRRS    (* Atomic Read and Set Bits in CSR *)
| CSRRC.   (* Atomic Read and Clear Bits in CSR *)

(** CSR-type immediate operations (5-bit unsigned immediate source) *)
Inductive csritype_op_type : Type :=
| CSRRWI   (* Atomic Read/Write CSR Immediate *)
| CSRRSI   (* Atomic Read and Set Bits Immediate *)
| CSRRCI.  (* Atomic Read and Clear Bits Immediate *)

Module ZicsrInst (Import config : RiscVITree.arch.config)
                 (Import interpreter : Interpreter config).

Definition regidx : Type := stdpp.fin.fin num_regs.

Module Import events := interpreter.events.

Section instructions.
  Context `{BitVec}.

  (** Execute CSRRW: Atomic Read/Write CSR
      t = CSRs[csr]; CSRs[csr] = x[rs1]; x[rd] = t
      If rd = x0, then the instruction shall not read the CSR and shall not
      cause any read side effects. *)
  Definition exec_CSRRW (csr : bv 12) (rs1 rd : regidx)
    : itree (ProcessorE +' VMemE) ExecResult :=
    src <- trigger (RegRead rs1);;
    (* If rd = x0, skip the CSR read (write-only access) *)
    if Nat.eqb (stdpp.fin.fin_to_nat rd) 0 then
      result <- trigger (CSRWrite csr src);;
      match result with
      | Ok _ => ret Retire_Success
      | Err e => ret e
      end
    else
      old_val <- trigger (CSRRead csr);;
      match old_val with
      | Ok val =>
          result <- trigger (CSRWrite csr src);;
          match result with
          | Ok _ =>
              trigger (RegWrite rd val);;
              ret Retire_Success
          | Err e => ret e
          end
      | Err e => ret e
      end.

  (** Execute CSRRS: Atomic Read and Set Bits in CSR
      t = CSRs[csr]; CSRs[csr] = t | x[rs1]; x[rd] = t
      If rs1 = x0, then the instruction will not write to the CSR at all,
      and so shall not cause any write side effects. *)
  Definition exec_CSRRS (csr : bv 12) (rs1 rd : regidx)
    : itree (ProcessorE +' VMemE) ExecResult :=
    old_val <- trigger (CSRRead csr);;
    match old_val with
    | Ok val =>
        (* If rs1 = x0, skip the write (read-only access) *)
        if Nat.eqb (stdpp.fin.fin_to_nat rs1) 0 then
          trigger (RegWrite rd val);;
          ret Retire_Success
        else
          src <- trigger (RegRead rs1);;
          let new_val := bv_or val src in
          result <- trigger (CSRWrite csr new_val);;
          match result with
          | Ok _ =>
              trigger (RegWrite rd val);;
              ret Retire_Success
          | Err e => ret e
          end
    | Err e => ret e
    end.

  (** Execute CSRRC: Atomic Read and Clear Bits in CSR
      t = CSRs[csr]; CSRs[csr] = t & ~x[rs1]; x[rd] = t
      If rs1 = x0, then the instruction will not write to the CSR at all,
      and so shall not cause any write side effects. *)
  Definition exec_CSRRC (csr : bv 12) (rs1 rd : regidx)
    : itree (ProcessorE +' VMemE) ExecResult :=
    old_val <- trigger (CSRRead csr);;
    match old_val with
    | Ok val =>
        (* If rs1 = x0, skip the write (read-only access) *)
        if Nat.eqb (stdpp.fin.fin_to_nat rs1) 0 then
          trigger (RegWrite rd val);;
          ret Retire_Success
        else
          src <- trigger (RegRead rs1);;
          let new_val := bv_and val (bv_not src) in
          result <- trigger (CSRWrite csr new_val);;
          match result with
          | Ok _ =>
              trigger (RegWrite rd val);;
              ret Retire_Success
          | Err e => ret e
          end
    | Err e => ret e
    end.

  (** Execute CSRRWI: Atomic Read/Write CSR Immediate
      t = CSRs[csr]; CSRs[csr] = zero_extend(uimm); x[rd] = t
      If rd = x0, then the instruction shall not read the CSR and shall not
      cause any read side effects. *)
  Definition exec_CSRRWI (csr : bv 12) (uimm : bv 5) (rd : regidx)
    : itree (ProcessorE +' VMemE) ExecResult :=
    let src := zero_extend XLEN uimm in
    (* If rd = x0, skip the CSR read (write-only access) *)
    if Nat.eqb (stdpp.fin.fin_to_nat rd) 0 then
      result <- trigger (CSRWrite csr src);;
      match result with
      | Ok _ => ret Retire_Success
      | Err e => ret e
      end
    else
      old_val <- trigger (CSRRead csr);;
      match old_val with
      | Ok val =>
          result <- trigger (CSRWrite csr src);;
          match result with
          | Ok _ =>
              trigger (RegWrite rd val);;
              ret Retire_Success
          | Err e => ret e
          end
      | Err e => ret e
      end.

  (** Execute CSRRSI: Atomic Read and Set Bits Immediate
      t = CSRs[csr]; CSRs[csr] = t | zero_extend(uimm); x[rd] = t
      If uimm = 0, then the instruction will not write to the CSR at all,
      and so shall not cause any write side effects. *)
  Definition exec_CSRRSI (csr : bv 12) (uimm : bv 5) (rd : regidx)
    : itree (ProcessorE +' VMemE) ExecResult :=
    old_val <- trigger (CSRRead csr);;
    match old_val with
    | Ok val =>
        let src := zero_extend XLEN uimm in
        let new_val := bv_or val src in
        result <- trigger (CSRWrite csr new_val);;
        match result with
        | Ok _ =>
            trigger (RegWrite rd val);;
            ret Retire_Success
        | Err e => ret e
        end
    | Err e => ret e
    end.

  (** Execute CSRRCI: Atomic Read and Clear Bits Immediate
      t = CSRs[csr]; CSRs[csr] = t & ~zero_extend(uimm); x[rd] = t
      If uimm = 0, then the instruction will not write to the CSR at all,
      and so shall not cause any write side effects. *)
  Definition exec_CSRRCI (csr : bv 12) (uimm : bv 5) (rd : regidx)
    : itree (ProcessorE +' VMemE) ExecResult :=
    old_val <- trigger (CSRRead csr);;
    match old_val with
    | Ok val =>
        let src := zero_extend XLEN uimm in
        let new_val := bv_and val (bv_not src) in
        result <- trigger (CSRWrite csr new_val);;
        match result with
        | Ok _ =>
            trigger (RegWrite rd val);;
            ret Retire_Success
        | Err e => ret e
        end
    | Err e => ret e
    end.

  (** Main dispatch function for CSR-type instructions (register source) *)
  Definition exec_CSRTYPE (csr : bv 12) (rs1 rd : regidx) (op : csrtype_op_type)
    : itree (ProcessorE +' VMemE) ExecResult :=
    match op with
    | CSRRW => exec_CSRRW csr rs1 rd
    | CSRRS => exec_CSRRS csr rs1 rd
    | CSRRC => exec_CSRRC csr rs1 rd
    end.

  (** Main dispatch function for CSR-type immediate instructions *)
  Definition exec_CSRITYPE (csr : bv 12) (uimm : bv 5) (rd : regidx) (op : csritype_op_type)
    : itree (ProcessorE +' VMemE) ExecResult :=
    match op with
    | CSRRWI => exec_CSRRWI csr uimm rd
    | CSRRSI => exec_CSRRSI csr uimm rd
    | CSRRCI => exec_CSRRCI csr uimm rd
    end.

End instructions.

End ZicsrInst.
