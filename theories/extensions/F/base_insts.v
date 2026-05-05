(** This file defines the F extension instructions for RISC-V.
    F extension provides single-precision floating-point operations.

    Following sail-riscv: https://github.com/riscv/sail-riscv/blob/master/model/extensions/F/fext_insts.sail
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
From RiscVITree.extensions.F Require Import fp_ops.
From RiscVITree.extensions.Zicsr Require Import csr_addrs.

From Stdlib Require Import NArith.NArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import Bool.

Import ITreeNotations.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Local Open Scope itree_scope.
Local Open Scope bool_scope.

Require stdpp.fin.

(** * Operation types for RISC-V F-extension instructions *)

(** Arithmetic operations (FADD, FSUB, FMUL, FDIV) *)
Inductive ftype_arith_op : Type :=
| FADD_S
| FSUB_S
| FMUL_S
| FDIV_S.

(** FMA operations *)
Inductive ftype_fma_op : Type :=
| FMADD_S
| FMSUB_S
| FNMADD_S
| FNMSUB_S.

(** Sign injection operations *)
Inductive ftype_sgnj_op : Type :=
| FSGNJ_S
| FSGNJN_S
| FSGNJX_S.

(** Min/Max operations *)
Inductive ftype_minmax_op : Type :=
| FMIN_S
| FMAX_S.

(** Comparison operations *)
Inductive ftype_cmp_op : Type :=
| FEQ_S
| FLT_S
| FLE_S.

(** Float-to-int conversion operations (32-bit result) *)
Inductive ftype_cvt_f2i_op : Type :=
| FCVT_W_S
| FCVT_WU_S.

(** Float-to-int conversion operations (64-bit result, RV64F only) *)
Inductive ftype_cvt_f2i64_op : Type :=
| FCVT_L_S
| FCVT_LU_S.

(** Int-to-float conversion operations (32-bit source) *)
Inductive ftype_cvt_i2f_op : Type :=
| FCVT_S_W
| FCVT_S_WU.

(** Int-to-float conversion operations (64-bit source, RV64F only) *)
Inductive ftype_cvt_i642f_op : Type :=
| FCVT_S_L
| FCVT_S_LU.

Module FInst (Import config : RiscVITree.arch.config)
             (Import interpreter : Interpreter config).

Definition regidx : Type := stdpp.fin.fin num_regs.

Module Import events := interpreter.events.

Section instructions.
  Context `{BitVec}.

  (** FP CSR addresses - converted to bv 12 for CSRRead/CSRWrite *)
  Definition CSR_FFLAGS_ADDR : bv 12 := Z_to_bv 12 CSR_FFLAGS.
  Definition CSR_FRM_ADDR : bv 12 := Z_to_bv 12 CSR_FRM.

  (** Helper: Convert rounding mode bits to rounding_mode type *)
  Definition rm_from_bits (rm_bits : bv 3) : rounding_mode :=
    let rm_z := bv_to_Z rm_bits in
    if Z.eqb rm_z 0 then RNE
    else if Z.eqb rm_z 1 then RTZ
    else if Z.eqb rm_z 2 then RDN
    else if Z.eqb rm_z 3 then RUP
    else if Z.eqb rm_z 4 then RMM
    else DYN.

  (** Helper: Get effective rounding mode (handles DYN by reading frm CSR) *)
  Definition get_rounding_mode (rm_bits : bv 3) : itree (ProcessorE +' VMemE) rounding_mode :=
    let rm := rm_from_bits rm_bits in
    match rm with
    | DYN =>
        frm_result <- trigger (CSRRead CSR_FRM_ADDR);;
        match frm_result with
        | Ok frm_val => Ret (rm_from_bits (bv_extract 0 3 frm_val))
        | Err _ => Ret RNE  (* Default to RNE on error *)
        end
    | _ => Ret rm
    end.

  (** Helper: Update fflags CSR with exception flags *)
  Definition update_fflags (flags : fp_flags) : itree (ProcessorE +' VMemE) unit :=
    if flags.(nv) || flags.(dz) || flags.(of) || flags.(uf) || flags.(nx) then
      fflags_result <- trigger (CSRRead CSR_FFLAGS_ADDR);;
      match fflags_result with
      | Ok old_fflags =>
          let new_bits := Z_to_bv XLEN
            (Z.lor (bv_to_Z old_fflags)
              (Z.lor (if flags.(nv) then 16 else 0)
               (Z.lor (if flags.(dz) then 8 else 0)
                (Z.lor (if flags.(of) then 4 else 0)
                 (Z.lor (if flags.(uf) then 2 else 0)
                        (if flags.(nx) then 1 else 0)))))) in
          _ <- trigger (CSRWrite CSR_FFLAGS_ADDR new_bits);;
          Ret tt
      | Err _ => Ret tt
      end
    else
      Ret tt.

  (** Execute FLW: Load floating-point word *)
  Definition exec_FLOAD (imm : bv 12) (rs1 fd : regidx)
    : itree (ProcessorE +' VMemE) ExecResult :=
    vaddr <- trigger (RegRead rs1);;
    let offset := sign_extend XLEN imm in
    mem_result <- trigger (VMemRead vaddr offset arch.Word false);;
    match mem_result with
    | Ok data =>
        trigger (FPRegWrite fd (bv_extract 0 32 data));;
        Ret Retire_Success
    | Err e => Ret e
    end.

  (** Execute FSW: Store floating-point word *)
  Definition exec_FSTORE (imm : bv 12) (rs1 fs2 : regidx)
    : itree (ProcessorE +' VMemE) ExecResult :=
    vaddr <- trigger (RegRead rs1);;
    data <- trigger (FPRegRead fs2);;
    let offset := sign_extend XLEN imm in
    let data_xlen := zero_extend XLEN data in
    mem_result <- trigger (VMemWrite vaddr offset arch.Word data_xlen false);;
    match mem_result with
    | Ok _ => Ret Retire_Success
    | Err e => Ret e
    end.

  (** Execute arithmetic operations (FADD, FSUB, FMUL, FDIV) *)
  Definition exec_FARITH (fs1 fs2 fd : regidx) (rm_bits : bv 3)
                         (op : ftype_arith_op)
    : itree (ProcessorE +' VMemE) ExecResult :=
    rm <- get_rounding_mode rm_bits;;
    a <- trigger (FPRegRead fs1);;
    b <- trigger (FPRegRead fs2);;
    let '(result, flags) := match op with
      | FADD_S => fadd_s a b rm
      | FSUB_S => fsub_s a b rm
      | FMUL_S => fmul_s a b rm
      | FDIV_S => fdiv_s a b rm
      end in
    trigger (FPRegWrite fd result);;
    update_fflags flags;;
    Ret Retire_Success.

  (** Execute FSQRT *)
  Definition exec_FSQRT (fs1 fd : regidx) (rm_bits : bv 3)
    : itree (ProcessorE +' VMemE) ExecResult :=
    rm <- get_rounding_mode rm_bits;;
    a <- trigger (FPRegRead fs1);;
    let '(result, flags) := fsqrt_s a rm in
    trigger (FPRegWrite fd result);;
    update_fflags flags;;
    Ret Retire_Success.

  (** Execute FMA operations *)
  Definition exec_FFMA (fs1 fs2 fs3 fd : regidx) (rm_bits : bv 3)
                       (op : ftype_fma_op)
    : itree (ProcessorE +' VMemE) ExecResult :=
    rm <- get_rounding_mode rm_bits;;
    a <- trigger (FPRegRead fs1);;
    b <- trigger (FPRegRead fs2);;
    c <- trigger (FPRegRead fs3);;
    let '(result, flags) := match op with
      | FMADD_S => fmadd_s a b c rm
      | FMSUB_S => fmsub_s a b c rm
      | FNMADD_S => fnmadd_s a b c rm
      | FNMSUB_S => fnmsub_s a b c rm
      end in
    trigger (FPRegWrite fd result);;
    update_fflags flags;;
    Ret Retire_Success.

  (** Execute sign injection operations *)
  Definition exec_FSGNJ (fs1 fs2 fd : regidx) (op : ftype_sgnj_op)
    : itree (ProcessorE +' VMemE) ExecResult :=
    a <- trigger (FPRegRead fs1);;
    b <- trigger (FPRegRead fs2);;
    let result := match op with
      | FSGNJ_S => fsgnj_s a b
      | FSGNJN_S => fsgnjn_s a b
      | FSGNJX_S => fsgnjx_s a b
      end in
    trigger (FPRegWrite fd result);;
    Ret Retire_Success.

  (** Execute min/max operations *)
  Definition exec_FMINMAX (fs1 fs2 fd : regidx) (op : ftype_minmax_op)
    : itree (ProcessorE +' VMemE) ExecResult :=
    a <- trigger (FPRegRead fs1);;
    b <- trigger (FPRegRead fs2);;
    let '(result, flags) := match op with
      | FMIN_S => fmin_s a b
      | FMAX_S => fmax_s a b
      end in
    trigger (FPRegWrite fd result);;
    update_fflags flags;;
    Ret Retire_Success.

  (** Execute comparison operations (result to integer register) *)
  Definition exec_FCMP (fs1 fs2 : regidx) (rd : regidx) (op : ftype_cmp_op)
    : itree (ProcessorE +' VMemE) ExecResult :=
    a <- trigger (FPRegRead fs1);;
    b <- trigger (FPRegRead fs2);;
    let '(result, flags) := match op with
      | FEQ_S => feq_s a b
      | FLT_S => flt_s a b
      | FLE_S => fle_s a b
      end in
    trigger (RegWrite rd (zero_extend XLEN result));;
    update_fflags flags;;
    Ret Retire_Success.

  (** Execute float-to-int conversion: FCVT.W.S, FCVT.WU.S
      Note: Per RISC-V spec, on RV64 ALL 32-bit integer results are sign-extended
      to 64 bits, even for unsigned operations like FCVT.WU.S. The "unsigned" in
      FCVT.WU.S refers to the conversion semantics (clamping to 0..2^32-1), not
      the register write behavior. *)
  Definition exec_FCVT_F2I (fs1 : regidx) (rd : regidx) (rm_bits : bv 3)
                           (op : ftype_cvt_f2i_op)
    : itree (ProcessorE +' VMemE) ExecResult :=
    rm <- get_rounding_mode rm_bits;;
    a <- trigger (FPRegRead fs1);;
    let '(result, flags) := match op with
      | FCVT_W_S => fcvt_w_s a rm
      | FCVT_WU_S => fcvt_wu_s a rm
      end in
    (* Always sign-extend 32-bit result to XLEN on RV64 per RISC-V spec *)
    trigger (RegWrite rd (sign_extend XLEN result));;
    update_fflags flags;;
    Ret Retire_Success.

  (** Helper for int-to-float conversion: extracts lower 32 bits and converts *)
  Definition fcvt_i2f_compute (a : bv XLEN) (rm : rounding_mode) (op : ftype_cvt_i2f_op)
    : (bv 32 * fp_flags) :=
    let a_32 := bv_extract 0 32 a in
    match op with
    | FCVT_S_W => fcvt_s_w a_32 rm
    | FCVT_S_WU => fcvt_s_wu a_32 rm
    end.

  (** Execute int-to-float conversion *)
  Definition exec_FCVT_I2F (rs1 : regidx) (fd : regidx) (rm_bits : bv 3)
                           (op : ftype_cvt_i2f_op)
    : itree (ProcessorE +' VMemE) ExecResult :=
    rm <- get_rounding_mode rm_bits;;
    a <- trigger (RegRead rs1);;
    let '(result, flags) := fcvt_i2f_compute a rm op in
    trigger (FPRegWrite fd result);;
    update_fflags flags;;
    Ret Retire_Success.

  (** Execute float-to-64bit-int conversion (RV64F only): FCVT.L.S, FCVT.LU.S
      Note: These instructions are only valid on RV64. On RV32, XLEN<64 and the
      result will be truncated (though this shouldn't happen in correct usage). *)
  Definition exec_FCVT_F2I64 (fs1 : regidx) (rd : regidx) (rm_bits : bv 3)
                              (op : ftype_cvt_f2i64_op)
    : itree (ProcessorE +' VMemE) ExecResult :=
    rm <- get_rounding_mode rm_bits;;
    a <- trigger (FPRegRead fs1);;
    let '(result, flags) := match op with
      | FCVT_L_S => fcvt_l_s a rm
      | FCVT_LU_S => fcvt_lu_s a rm
      end in
    (* Extract lower XLEN bits from 64-bit result *)
    trigger (RegWrite rd (bv_extract 0 XLEN result));;
    update_fflags flags;;
    Ret Retire_Success.

  (** Helper for 64bit-int-to-float conversion: extends to 64 bits and converts *)
  Definition fcvt_i642f_compute (a : bv XLEN) (rm : rounding_mode) (op : ftype_cvt_i642f_op)
    : (bv 32 * fp_flags) :=
    let a_64 : bv 64 := match op with
      | FCVT_S_L => sign_extend 64 a
      | FCVT_S_LU => zero_extend 64 a
      end in
    match op with
    | FCVT_S_L => fcvt_s_l a_64 rm
    | FCVT_S_LU => fcvt_s_lu a_64 rm
    end.

  (** Execute 64bit-int-to-float conversion (RV64F only): FCVT.S.L, FCVT.S.LU
      Note: These instructions are only valid on RV64. The input is sign/zero
      extended to 64 bits for the conversion. *)
  Definition exec_FCVT_I642F (rs1 : regidx) (fd : regidx) (rm_bits : bv 3)
                              (op : ftype_cvt_i642f_op)
    : itree (ProcessorE +' VMemE) ExecResult :=
    rm <- get_rounding_mode rm_bits;;
    a <- trigger (RegRead rs1);;
    let '(result, flags) := fcvt_i642f_compute a rm op in
    trigger (FPRegWrite fd result);;
    update_fflags flags;;
    Ret Retire_Success.

  (** Execute FMV.X.W: Move FP bits to integer register *)
  Definition exec_FMV_X_W (fs1 : regidx) (rd : regidx)
    : itree (ProcessorE +' VMemE) ExecResult :=
    a <- trigger (FPRegRead fs1);;
    (* Sign-extend the 32-bit value to XLEN for RV64 *)
    trigger (RegWrite rd (sign_extend XLEN a));;
    Ret Retire_Success.

  (** Execute FMV.W.X: Move integer bits to FP register *)
  Definition exec_FMV_W_X (rs1 : regidx) (fd : regidx)
    : itree (ProcessorE +' VMemE) ExecResult :=
    a <- trigger (RegRead rs1);;
    trigger (FPRegWrite fd (bv_extract 0 32 a));;
    Ret Retire_Success.

  (** Execute FCLASS.S: Classify floating-point value *)
  Definition exec_FCLASS (fs1 : regidx) (rd : regidx)
    : itree (ProcessorE +' VMemE) ExecResult :=
    a <- trigger (FPRegRead fs1);;
    let result := fclass_s a in
    trigger (RegWrite rd (zero_extend XLEN result));;
    Ret Retire_Success.

End instructions.

End FInst.
