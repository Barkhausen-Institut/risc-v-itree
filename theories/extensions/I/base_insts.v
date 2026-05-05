(** This file defines the base instructions for I extensions of Risc-V. *)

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

(** Operation types for RISC-V I-extension instructions.
    These are defined at the top level to allow reuse across modules.
*)

(* I-type Immediate Operations *)
Inductive itype_op_type : Type :=
| ADDI
| SLTI
| SLTIU
| ANDI
| ORI
| XORI.

(* R-type Register-register Operations *)
Inductive rtype_op_type : Type :=
| ADD
| SUB
| SLT
| SLTU
| AND
| OR
| XOR
| SLL
| SRL
| SRA.

(* B-type Branch Operations *)
Inductive btype_op_type : Type :=
| BEQ
| BNE
| BLT
| BGE
| BLTU
| BGEU.

(* JAL Operation *)
Inductive jal_op_type : Type :=
| JAL.

(* RV64I: ADDIW and similar word operations *)
Inductive addiw_op_type : Type :=
| ADDIW.

(* RV64I: R-type word operations *)
Inductive rtypew_op_type : Type :=
| ADDW
| SUBW
| SLLW
| SRLW
| SRAW.

(* Upper Immediate Operations *)
Inductive ui_op_type : Type :=
| LUI
| AUIPC.

(* Shift Immediate Operations *)
Inductive shifti_op_type : Type :=
| SLLI
| SRLI
| SRAI.

Module Inst (Import config : RiscVITree.arch.config)
            (Import interpreter : Interpreter config).

Definition XLEN_BYTES := match XLEN with 32%N => Word | _ => Doubleword end.

Definition regidx : Type := stdpp.fin.fin num_regs.

Module Import events := interpreter.events.

Section instructions.
  Context `{BitVec}.

Definition ITYPE_aux (imm : bv XLEN) (rs1 rd : regidx)
  (wval : bv XLEN -> bv XLEN -> bv XLEN)
  : itree (ProcessorE +' VMemE) ExecResult :=
  x_rs1 <- trigger (RegRead rs1);;
  trigger (RegWrite rd (wval x_rs1 imm));;
  ret Retire_Success.

Definition exec_ITYPE (imm : bv 12%N) (rs1 rd : regidx)
                 (op : itype_op_type) : itree (ProcessorE +' VMemE) ExecResult :=
  let immext := sign_extend XLEN imm in
  match op with
  | ADDI => ITYPE_aux immext rs1 rd bv_add
  | SLTI => ITYPE_aux immext rs1 rd
                 (fun x y => (zero_extend XLEN (bv_slt x y)))
  | SLTIU => ITYPE_aux immext rs1 rd
                  (fun x y => (zero_extend XLEN (bv_sltu x y)))
  | ANDI => ITYPE_aux immext rs1 rd bv_and
  | ORI => ITYPE_aux immext rs1 rd bv_or
  | XORI => ITYPE_aux immext rs1 rd bv_xor
  end.

Definition RTYPE_aux (rs1 rs2 rd : regidx)
  (wval : bv XLEN -> bv XLEN -> bv XLEN)
  : itree (ProcessorE +' VMemE) ExecResult :=
  x_rs1 <- trigger (RegRead rs1);;
  x_rs2 <- trigger (RegRead rs2);;
  trigger (RegWrite rd (wval x_rs1 x_rs2));;
  ret Retire_Success.

Definition exec_RTYPE (rs1 rs2 rd : regidx)
                 (op : rtype_op_type) : itree (ProcessorE +' VMemE) ExecResult :=
  (* For shifts, RISC-V spec requires using only lower log2(XLEN) bits of rs2 *)
  let log2_xlen := N.log2 XLEN in
  let mask_shamt := fun (y : bv XLEN) =>
    zero_extend XLEN (bv_extract 0 log2_xlen y) in
  match op with
  | ADD => RTYPE_aux rs1 rs2 rd (bv_add)
  | AND => RTYPE_aux rs1 rs2 rd (bv_and)
  | OR  => RTYPE_aux rs1 rs2 rd (bv_or)
  | XOR => RTYPE_aux rs1 rs2 rd (bv_xor)
  | SUB => RTYPE_aux rs1 rs2 rd (bv_sub)
  | SLT => RTYPE_aux rs1 rs2 rd
                 (fun x y => (zero_extend XLEN (bv_slt x y)))
  | SLTU => RTYPE_aux rs1 rs2 rd
                 (fun x y => (zero_extend XLEN (bv_sltu x y)))
  | SLL => RTYPE_aux rs1 rs2 rd (fun x y => bv_shiftl x (mask_shamt y))
  | SRL => RTYPE_aux rs1 rs2 rd (fun x y => bv_shiftr x (mask_shamt y))
  | SRA => RTYPE_aux rs1 rs2 rd (fun x y => bv_ashiftr x (mask_shamt y))
  end.

(** Jump to target address.
    Corresponds to Sail's [jump_to] function.

    This function:
    1. Performs alignment checks (TODO: not implemented yet)
    2. Sets nextPC to the target address
    3. Returns RETIRE_SUCCESS
*)
Definition jump_to (target : bv XLEN) : itree (ProcessorE +' VMemE) ExecResult :=
  (* TODO: Extension control checks - ext_control_check_pc(target) *)
  (* TODO: Alignment checks - target[0] == 0, and if target[1] == 1
     and compressed not enabled, raise alignment exception *)
  (* Set nextPC to target *)
  trigger (NextPCWrite target);;
  ret Retire_Success.

Definition exec_BType (imm : bv 13%N)(rs1 rs2 : regidx)
  (op : btype_op_type) : itree (ProcessorE +' VMemE) ExecResult :=
  x_rs1 <- trigger (RegRead rs1);;
  x_rs2 <- trigger (RegRead rs2);;
  (* Read current PC for relative branch *)
  pc <- trigger PCRead;;
  let taken := match op with
           | BEQ => bv_equal x_rs1 x_rs2
           | BNE => negb (bv_equal x_rs1 x_rs2)
           | BLT => bv_lt x_rs1 x_rs2
           | BGE => negb (bv_lt x_rs1 x_rs2)
           | BLTU => bv_ltu x_rs1 x_rs2
           | BGEU => negb (bv_ltu x_rs1 x_rs2)
           end in
  if taken
  then jump_to (bv_add pc (sign_extend XLEN imm))
  else ret Retire_Success.

Definition exec_UType (imm : bv 20%N)(rd : regidx)
  (op : ui_op_type) : itree (ProcessorE +' VMemE) ExecResult :=
  let immext := sign_extend XLEN
                  (bv_concat XLEN imm (Z_to_bv 12%N 0)) in
  match op with
  | LUI => trigger (RegWrite rd immext);; ret Retire_Success
  | AUIPC =>
      x_pc <- trigger PCRead ;;
      trigger (RegWrite rd (bv_add x_pc immext)) ;;
      ret Retire_Success
  end.

Definition exec_SHIFTIOP (shamt : bv 6%N) (rs1 rd: regidx)
  (op: shifti_op_type) : itree (ProcessorE +' VMemE) ExecResult :=
  let log2_xlen := N.log2 XLEN in
  let shamt_bits := bv_extract 0 log2_xlen shamt in
  let shamt_ext := zero_extend XLEN shamt_bits in
  x_rs1 <- trigger (RegRead rs1);;
  let v := match op with
  | SLLI => bv_shiftl x_rs1 shamt_ext
  | SRLI => bv_shiftr x_rs1 shamt_ext
  | SRAI => bv_ashiftr x_rs1 shamt_ext
  end in
  trigger (RegWrite rd v);;
  ret Retire_Success.

Definition exec_JALOP (imm : bv 21%N) (rd : regidx)
  : itree (ProcessorE +' VMemE) ExecResult :=
  let immext := sign_extend XLEN imm in
  link_address <- trigger NextPCRead ;;
  pc <- trigger PCRead ;;
  jump_ret <- jump_to (bv_add pc immext);;
  match jump_ret with
  | Retire_Success =>
      trigger (RegWrite rd link_address) ;;
      ret Retire_Success
  | Illegal_Instruction =>
      ret Illegal_Instruction
  end.

(** Execute JALR instruction.
    Corresponds to Sail's execute(RISCV_JALR(imm, rs1, rd)) clause.

    Semantics:
    - t = PC + 4 (link address, already in next_pc)
    - target = (x[rs1] + sign_extend(imm)) & ~1 (clear LSB)
    - PC = target
    - x[rd] = t
*)
Definition exec_JALROP (imm : bv 12%N) (rs1 rd : regidx)
  : itree (ProcessorE +' VMemE) ExecResult :=
  let immext := sign_extend XLEN imm in
  link_address <- trigger NextPCRead ;;
  x_rs1 <- trigger (RegRead rs1) ;;
  (* target = (rs1 + imm) & ~1 *)
  let target := bv_and (bv_add x_rs1 immext) (bv_not (Z_to_bv XLEN 1)) in
  jump_ret <- jump_to target ;;
  match jump_ret with
  | Retire_Success =>
      trigger (RegWrite rd link_address) ;;
      ret Retire_Success
  | Illegal_Instruction =>
      ret Illegal_Instruction
  end.

Definition exec_ADDIWOP (imm : bv 12%N) (rs1 rd : regidx)
  : itree (ProcessorE +' VMemE) ExecResult :=
  let immext := sign_extend XLEN imm in
  x_rs1 <- trigger (RegRead rs1);;
  let sum := bv_add x_rs1 immext in
  let result := sign_extend XLEN (bv_extract 0 32%N sum) in
  trigger (RegWrite rd result);;
  ret Retire_Success.

Definition RTYPEW_aux (rs1 rs2 rd : regidx)
  (wval : bv 32%N -> bv 32%N -> bv 32%N)
  : itree (ProcessorE +' VMemE) ExecResult :=
  x_rs1 <- trigger (RegRead rs1);;
  x_rs2 <- trigger (RegRead rs2);;
  let x_rs1_32 := bv_extract 0 32%N x_rs1 in
  let x_rs2_32 := bv_extract 0 32%N x_rs2 in
  trigger (RegWrite rd (sign_extend XLEN (wval x_rs1_32 x_rs2_32)));;
  ret Retire_Success.

Definition exec_RTYPEW (rs1 rs2 rd : regidx)
  (op : rtypew_op_type)
  : itree (ProcessorE +' VMemE) ExecResult :=
  x_rs2 <- trigger (RegRead rs2);;
  let x_rs2_32 := bv_extract 0 32%N x_rs2 in
  let shamt_32 := zero_extend 32%N (bv_extract 0 5%N x_rs2_32) in
  match op with
  | ADDW => RTYPEW_aux rs1 rs2 rd bv_add
  | SUBW => RTYPEW_aux rs1 rs2 rd bv_sub
  | SLLW => RTYPEW_aux rs1 rs2 rd (fun x _ => bv_shiftl x shamt_32)
  | SRLW => RTYPEW_aux rs1 rs2 rd (fun x _ => bv_shiftr x shamt_32)
  | SRAW => RTYPEW_aux rs1 rs2 rd (fun x _ => bv_ashiftr x shamt_32)
  end.

(** Execute LOAD instruction.
    Corresponds to Sail's execute(LOAD(imm, rs1, rd, is_unsigned, width)) clause.

    Steps:
    1. Read base address from rs1
    2. Compute effective address: base + sign_extend(imm)
    3. Trigger VMemRead event with base and offset
    4. On success: for signed loads, re-sign-extend from width; write to rd
    5. On failure: return exception

    Note: VMemRead returns zero-extended data. For signed loads (is_unsigned=false),
    we need to extract the actual width bits and sign-extend them.
*)
Definition exec_LOAD (imm : bv 12%N) (rs1 rd : regidx)
                     (is_unsigned : bool) (width : WIDTH)
  : itree (ProcessorE +' VMemE) ExecResult :=
  vaddr <- trigger (RegRead rs1);;
  let offset := sign_extend XLEN imm in
  mem_result <- trigger (VMemRead vaddr offset width false);;  (* res=false for normal loads *)
  match mem_result with
  | Ok data =>
      let result :=
        if is_unsigned then data
        else sign_extend XLEN (bv_extract 0 (width_to_bits width) data)
      in
      trigger (RegWrite rd result);;
      ret Retire_Success
  | Err e => ret e
  end.

(** Execute STORE instruction.
    Corresponds to Sail's execute(STORE(imm, rs2, rs1, width)) clause.

    Steps:
    1. Read base address from rs1
    2. Read data from rs2
    3. Compute effective address: base + sign_extend(imm)
    4. Trigger VMemWrite event
    5. Return result
*)
Definition exec_STORE (imm : bv 12%N) (rs1 rs2 : regidx) (width : WIDTH)
  : itree (ProcessorE +' VMemE) ExecResult :=
  vaddr <- trigger (RegRead rs1);;
  data <- trigger (RegRead rs2);;
  let offset := sign_extend XLEN imm in
  mem_result <- trigger (VMemWrite vaddr offset width data false);;  (* res=false for normal stores *)
  match mem_result with
  | Ok _ => ret Retire_Success
  | Err e => ret e
  end.

(** MRET: Machine-mode return from trap handler
    Full implementation per RISC-V Privileged Specification:

    1. Read MEPC (Machine Exception PC) - the return address
    2. Read mstatus to get MPP (previous privilege) and MPIE (previous interrupt enable)
    3. Set privilege level to mstatus.MPP
    4. Set mstatus.MIE = mstatus.MPIE
    5. Set mstatus.MPIE = 1
    6. Set mstatus.MPP = 0 (User mode, or lowest supported privilege)
    7. Set next PC to MEPC

    mstatus bit layout (relevant fields):
    - MIE:  bit 3   - Machine Interrupt Enable
    - MPIE: bit 7   - Machine Previous Interrupt Enable
    - MPP:  bits 12:11 - Machine Previous Privilege (0=U, 1=S, 3=M)
*)
Definition exec_MRET : itree (ProcessorE +' VMemE) ExecResult :=
  (* Read MEPC CSR (0x341) *)
  mepc_result <- trigger (CSRRead (Z_to_bv 12 CSR_MEPC));;
  match mepc_result with
  | Err e => ret e
  | Ok mepc_val =>
      (* Read mstatus CSR (0x300) *)
      mstatus_result <- trigger (CSRRead (Z_to_bv 12 CSR_MSTATUS));;
      match mstatus_result with
      | Err e => ret e
      | Ok mstatus =>
          (* Extract MPP (bits 12:11) - previous privilege level *)
          let mpp := bv_to_N (bv_extract 11 2 mstatus) in
          (* Extract MPIE (bit 7) - previous interrupt enable *)
          let mpie := bv_extract 7 1 mstatus in

          (* Update mstatus:
             - MIE (bit 3) = MPIE
             - MPIE (bit 7) = 1
             - MPP (bits 12:11) = 0 *)

          (* Clear MIE (bit 3), MPIE (bit 7), MPP (bits 12:11) *)
          let mask := bv_not (Z_to_bv XLEN 0x1888) in  (* ~(1<<3 | 1<<7 | 3<<11) *)
          let mstatus_cleared := bv_and mstatus mask in

          (* Set new MIE = old MPIE (shift bit 7 value to bit 3 position) *)
          let new_mie := bv_shiftl (zero_extend XLEN mpie) (Z_to_bv XLEN 3) in

          (* Set new MPIE = 1 (bit 7) *)
          let new_mpie := Z_to_bv XLEN 0x80 in  (* 1 << 7 *)

          (* MPP = 0, so no bits to set for MPP *)

          (* Combine all updates *)
          let new_mstatus := bv_or (bv_or mstatus_cleared new_mie) new_mpie in

          (* Write updated mstatus *)
          _ <- trigger (CSRWrite (Z_to_bv 12 CSR_MSTATUS) new_mstatus);;

          (* Set privilege level to MPP *)
          trigger (PrivWrite mpp);;

          (* Set next PC to MEPC *)
          trigger (NextPCWrite mepc_val);;
          ret Retire_Success
      end
  end.

(** FENCE: Memory ordering instruction
    In a sequential execution model, FENCE is a NOP - it doesn't modify state.
    The instruction ensures that memory accesses before the fence are
    observed before accesses after the fence, but in our sequential model
    this ordering is already guaranteed.

    Parameters:
    - pred: 4-bit predecessor set (IORW bits specifying which prior accesses to order)
    - succ: 4-bit successor set (IORW bits specifying which subsequent accesses to order)

    IORW bits: I=device input, O=device output, R=memory reads, W=memory writes
*)
Definition exec_FENCE (pred succ : bv 4%N) : itree (ProcessorE +' VMemE) ExecResult :=
  (* In a sequential model, FENCE is a no-op *)
  ret Retire_Success.

End instructions.

End Inst.

