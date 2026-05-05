(** This file defines the A extension instructions for RISC-V.
    A extension provides atomic memory operations including:
    - LR/SC (Load-Reserved/Store-Conditional) pairs
    - AMO (Atomic Memory Operations)

    Following sail-riscv: https://github.com/riscv/sail-riscv/blob/master/model/extensions/A/aext_insts.sail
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

(** Operation types for RISC-V A-extension instructions. *)

(** AMO operation types *)
Inductive amo_op_type : Type :=
| LR        (* Load-Reserved *)
| SC        (* Store-Conditional *)
| AMOSWAP   (* Atomic swap *)
| AMOADD    (* Atomic add *)
| AMOXOR    (* Atomic XOR *)
| AMOAND    (* Atomic AND *)
| AMOOR     (* Atomic OR *)
| AMOMIN    (* Atomic signed minimum *)
| AMOMAX    (* Atomic signed maximum *)
| AMOMINU   (* Atomic unsigned minimum *)
| AMOMAXU.  (* Atomic unsigned maximum *)

Module AInst (Import config : RiscVITree.arch.config)
             (Import interpreter : Interpreter config).

Definition regidx : Type := stdpp.fin.fin num_regs.

Module Import events := interpreter.events.

Section instructions.
  Context `{BitVec}.

  (** Helper: zero offset for atomic operations *)
  Definition zero_offset : bv XLEN := Z_to_bv XLEN 0.

  (** Helper: Compare signed values, return minimum (XLEN width) *)
  Definition bv_mins (a b : bv XLEN) : bv XLEN :=
    if bv_lt a b then a else b.

  (** Helper: Compare signed values, return maximum (XLEN width) *)
  Definition bv_maxs (a b : bv XLEN) : bv XLEN :=
    if bv_lt a b then b else a.

  (** Helper: Compare unsigned values, return minimum (XLEN width) *)
  Definition bv_minu (a b : bv XLEN) : bv XLEN :=
    if bv_ltu a b then a else b.

  (** Helper: Compare unsigned values, return maximum (XLEN width) *)
  Definition bv_maxu (a b : bv XLEN) : bv XLEN :=
    if bv_ltu a b then b else a.

  (** 32-bit versions of comparison helpers for .W AMO operations *)
  Definition bv_mins_32 (a b : bv 32) : bv 32 :=
    if bv_lt a b then a else b.

  Definition bv_maxs_32 (a b : bv 32) : bv 32 :=
    if bv_lt a b then b else a.

  Definition bv_minu_32 (a b : bv 32) : bv 32 :=
    if bv_ltu a b then a else b.

  Definition bv_maxu_32 (a b : bv 32) : bv 32 :=
    if bv_ltu a b then b else a.

  (** Helper: Sign-extend loaded value for word-width operations on RV64.
      For .W operations, the 32-bit value must be sign-extended to XLEN. *)
  Definition sign_extend_load (width : WIDTH) (data : bv XLEN) : bv XLEN :=
    match width with
    | Word => sign_extend XLEN (bv_extract 0 32 data)
    | _ => data
    end.

  (** Helper: Perform AMO operation at Word width (32-bit).
      For .W operations on RV64, we must operate on 32-bit values. *)
  Definition amo_op_word (op : amo_op_type) (old_val src_val : bv XLEN) : bv XLEN :=
    let old_32 := bv_extract 0 32 old_val in
    let src_32 := bv_extract 0 32 src_val in
    let result_32 := match op with
      | AMOSWAP => src_32
      | AMOADD => bv_add old_32 src_32
      | AMOXOR => bv_xor old_32 src_32
      | AMOAND => bv_and old_32 src_32
      | AMOOR => bv_or old_32 src_32
      | AMOMIN => bv_mins_32 old_32 src_32
      | AMOMAX => bv_maxs_32 old_32 src_32
      | AMOMINU => bv_minu_32 old_32 src_32
      | AMOMAXU => bv_maxu_32 old_32 src_32
      | _ => old_32
      end in
    (* Zero-extend 32-bit result to XLEN for VMemWrite *)
    zero_extend XLEN result_32.

  (** Helper: Perform AMO operation at Doubleword width (64-bit). *)
  Definition amo_op_dword (op : amo_op_type) (old_val src_val : bv XLEN) : bv XLEN :=
    match op with
    | AMOSWAP => src_val
    | AMOADD => bv_add old_val src_val
    | AMOXOR => bv_xor old_val src_val
    | AMOAND => bv_and old_val src_val
    | AMOOR => bv_or old_val src_val
    | AMOMIN => bv_mins old_val src_val
    | AMOMAX => bv_maxs old_val src_val
    | AMOMINU => bv_minu old_val src_val
    | AMOMAXU => bv_maxu old_val src_val
    | _ => old_val
    end.

  (** Execute LR (Load-Reserved) instruction.
      LR.W/LR.D: Load value from memory and set reservation.

      Semantics:
      - addr = x[rs1]
      - x[rd] = mem[addr] (sign-extended for .W on RV64)
      - Set reservation on addr

      The reservation is handled by the memory event handler via res=true.
  *)
  Definition exec_LR (rs1 rd : regidx) (width : WIDTH) (aq rl : bool)
    : itree (ProcessorE +' VMemE) ExecResult :=
    addr <- trigger (RegRead rs1);;
    (* res=true triggers reservation in the event handler *)
    mem_result <- trigger (VMemRead addr zero_offset width true);;
    match mem_result with
    | Ok data =>
        (* Sign-extend for word-width on RV64 *)
        trigger (RegWrite rd (sign_extend_load width data));;
        ret Retire_Success
    | Err e => ret e
    end.

  (** Execute SC (Store-Conditional) instruction.
      SC.W/SC.D: Conditionally store if reservation is valid.

      Semantics:
      - addr = x[rs1]
      - data = x[rs2]
      - If reservation matches addr:
          mem[addr] = data
          x[rd] = 0 (success)
        Else:
          x[rd] = 1 (failure)

      The reservation check is handled by the memory event handler via res=true.
      Handler returns Ok on success, Err on failure.
  *)
  Definition exec_SC (rs1 rs2 rd : regidx) (width : WIDTH) (aq rl : bool)
    : itree (ProcessorE +' VMemE) ExecResult :=
    addr <- trigger (RegRead rs1);;
    data <- trigger (RegRead rs2);;
    (* res=true triggers reservation check in the event handler *)
    mem_result <- trigger (VMemWrite addr zero_offset width data true);;
    match mem_result with
    | Ok _ =>
        (* SC succeeded: write 0 to rd *)
        trigger (RegWrite rd (Z_to_bv XLEN 0));;
        ret Retire_Success
    | Err _ =>
        (* SC failed: write 1 to rd *)
        trigger (RegWrite rd (Z_to_bv XLEN 1));;
        ret Retire_Success
    end.

  (** Execute AMO (Atomic Memory Operation) instruction.
      AMO*.W/AMO*.D: Atomically read-modify-write memory.

      Semantics:
      - addr = x[rs1]
      - old_val = mem[addr]
      - new_val = op(old_val, x[rs2])
      - mem[addr] = new_val
      - x[rd] = old_val (sign-extended for .W on RV64)

      Note: For a true atomic implementation, this should be a single
      atomic operation. Here we model it as separate read and write
      operations, which is sufficient for sequential execution.
  *)
  Definition exec_AMO (rs1 rs2 rd : regidx) (width : WIDTH) (aq rl : bool)
                      (op : amo_op_type)
    : itree (ProcessorE +' VMemE) ExecResult :=
    addr <- trigger (RegRead rs1);;
    src_val <- trigger (RegRead rs2);;
    (* Read old value from memory (res=false, not a reservation load) *)
    read_result <- trigger (VMemRead addr zero_offset width false);;
    match read_result with
    | Ok old_val =>
        (* Compute new value based on operation and width.
           For .W operations on RV64, we must operate on 32-bit values
           to get correct signed comparisons. *)
        let new_val := match width with
          | Word => amo_op_word op old_val src_val
          | _ => amo_op_dword op old_val src_val
          end in
        (* Write new value to memory (res=false, normal store) *)
        write_result <- trigger (VMemWrite addr zero_offset width new_val false);;
        match write_result with
        | Ok _ =>
            (* Write old value to rd, sign-extended for word-width on RV64 *)
            trigger (RegWrite rd (sign_extend_load width old_val));;
            ret Retire_Success
        | Err e => ret e
        end
    | Err e => ret e
    end.

  (** Main dispatch function for A-type instructions.

      Dispatches to appropriate execution function based on operation type.
      Width determines .W (Word) or .D (Doubleword) variant.
      aq/rl are memory ordering bits (acquire/release).
  *)
  Definition exec_ATYPE (rs1 rs2 rd : regidx) (width : WIDTH) (aq rl : bool)
                        (op : amo_op_type)
    : itree (ProcessorE +' VMemE) ExecResult :=
    match op with
    | LR => exec_LR rs1 rd width aq rl
    | SC => exec_SC rs1 rs2 rd width aq rl
    | _ => exec_AMO rs1 rs2 rd width aq rl op
    end.

End instructions.

End AInst.
