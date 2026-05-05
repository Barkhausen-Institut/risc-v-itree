Require Import RiscVITree.arch.
Require Import RiscVITree.data.
Require Import RiscVITree.events.
Require Import RiscVITree.interpreter.
Require Import RiscVITree.extensions.I.base_insts.
Require Import RiscVITree.extensions.M.base_insts.
Require Import RiscVITree.extensions.A.base_insts.
Require Import RiscVITree.extensions.Zicsr.base_insts.
Require Import RiscVITree.extensions.F.base_insts.
Require Import ITree.ITree.
From Stdlib Require Import NArith.NArith.
Require stdpp.fin.

Import ITreeNotations.
Local Open Scope N_scope.
Local Open Scope itree_scope.

(** Instruction representation with decoded operands.
    This mirrors Sail's instruction union type where each variant
    carries its decoded operands (registers, immediates, operation types).

    This allows the execute function to directly access operands without
    needing to re-decode from binary bits.

    The operation types (itype_op_type, reg_op_type, etc.) are imported
    from the I-extension base_insts module to avoid duplication.
*)

Section InstrDef.
  Context `{BitVec}.

  (** RISC-V instruction type with decoded operands.
      Corresponds to Sail's scattered union instruction type.

      Parameters:
      - regidx: Type representing register identifiers

      Uses operation types from base_insts module:
      - itype_op_type (ADDI, SLTI, etc.)
      - rtype_op_type (ADD, SUB, etc.)
      - btype_op_type (BEQ, BNE, BLT, etc.)
      - ui_op_type (LUI, AUIPC)
      - shifti_op_type (SLLI, SRLI, SRAI)
      - JALTYPE for JAL instruction

      ILLEGAL represents an invalid/malformed instruction that
      failed to decode properly (e.g., invalid opcode, invalid register fields).
  *)
  Variant instr (regidx : Type) :=
  | ITYPE (imm : bv 12%N) (rs1 rd : regidx) (op : itype_op_type)
  | RTYPE (rs1 rs2 rd : regidx) (op : rtype_op_type)
  | BTYPE (imm : bv 13%N) (rs1 rs2 : regidx) (op : btype_op_type)
  | UTYPE (imm : bv 20%N) (rd : regidx) (op : ui_op_type)
  | SHIFTIOP (shamt : bv 6%N) (rs1 rd : regidx) (op : shifti_op_type)
  | ADDIWOP (imm : bv 12%N) (rs1 rd: regidx)
  | RTYPEW (rs1 rs2 rd : regidx) (op : rtypew_op_type)
  | JALTYPE (imm : bv 21%N) (rd : regidx)
  (** JALR: imm[11:0], rs1, rd
      I-type instruction: jump to (rs1 + sign_extend(imm)) & ~1, store PC+4 in rd *)
  | JALRTYPE (imm : bv 12%N) (rs1 rd : regidx)
  (** LOAD: imm[11:0], rs1, rd, is_unsigned, width
      Corresponds to Sail: LOAD(bits(12), regidx, regidx, bool, word_width) *)
  | LOAD (imm : bv 12%N) (rs1 rd : regidx) (is_unsigned : bool) (width : WIDTH)
  (** STORE: imm[11:0], rs1, rs2, width
      Corresponds to Sail: STORE(bits(12), regidx, regidx, word_width) *)
  | STORE (imm : bv 12%N) (rs1 rs2 : regidx) (width : WIDTH)
  (** M-extension: multiplication and division (RV32M/RV64M) *)
  | MTYPE (rs1 rs2 rd : regidx) (op : mtype_op_type)
  (** M-extension: word multiplication and division (RV64M only) *)
  | MTYPEW (rs1 rs2 rd : regidx) (op : mtypew_op_type)
  (** A-extension: atomic memory operations (LR/SC and AMOs)
      Parameters: rs1, rs2, rd, width (.W or .D), aq, rl, operation type *)
  | ATYPE (rs1 rs2 rd : regidx) (width : WIDTH) (aq rl : bool) (op : amo_op_type)
  (** Zicsr extension: CSR instructions with register source
      Parameters: csr address, rs1 (source register), rd (destination register), operation type *)
  | CSRTYPE (csr : bv 12%N) (rs1 rd : regidx) (op : csrtype_op_type)
  (** Zicsr extension: CSR instructions with immediate source
      Parameters: csr address, uimm (5-bit unsigned immediate), rd (destination register), operation type *)
  | CSRITYPE (csr : bv 12%N) (uimm : bv 5%N) (rd : regidx) (op : csritype_op_type)
  (** Privileged instruction: MRET - return from machine-mode trap handler
      Sets PC to MEPC, restores privilege from mstatus.MPP, updates mstatus fields *)
  | MRET : instr regidx
  (** FENCE: Memory ordering instruction from base I extension
      Parameters: pred (4-bit predecessor set), succ (4-bit successor set)
      In pred/succ: bit 3=I (device input), bit 2=O (device output),
                    bit 1=R (memory reads), bit 0=W (memory writes) *)
  | FENCE (pred succ : bv 4%N) : instr regidx
  (** F extension: Load floating-point word
      Parameters: imm (12-bit immediate), rs1 (base address register), fd (FP destination register) *)
  | FLOAD (imm : bv 12%N) (rs1 fd : regidx)
  (** F extension: Store floating-point word
      Parameters: imm (12-bit immediate), rs1 (base address register), fs2 (FP source register) *)
  | FSTORE (imm : bv 12%N) (rs1 fs2 : regidx)
  (** F extension: Floating-point arithmetic (FADD.S, FSUB.S, FMUL.S, FDIV.S)
      Parameters: fs1, fs2 (FP source registers), fd (FP destination), rm (rounding mode), operation type *)
  | FARITH (fs1 fs2 fd : regidx) (rm : bv 3%N) (op : ftype_arith_op)
  (** F extension: Floating-point square root
      Parameters: fs1 (FP source), fd (FP destination), rm (rounding mode) *)
  | FSQRT (fs1 fd : regidx) (rm : bv 3%N)
  (** F extension: Fused multiply-add operations (FMADD.S, FMSUB.S, FNMADD.S, FNMSUB.S)
      Parameters: fs1, fs2, fs3 (FP source registers), fd (FP destination), rm (rounding mode), operation type *)
  | FFMA (fs1 fs2 fs3 fd : regidx) (rm : bv 3%N) (op : ftype_fma_op)
  (** F extension: Sign injection operations (FSGNJ.S, FSGNJN.S, FSGNJX.S)
      Parameters: fs1, fs2 (FP source registers), fd (FP destination), operation type *)
  | FSGNJ (fs1 fs2 fd : regidx) (op : ftype_sgnj_op)
  (** F extension: Min/Max operations (FMIN.S, FMAX.S)
      Parameters: fs1, fs2 (FP source registers), fd (FP destination), operation type *)
  | FMINMAX (fs1 fs2 fd : regidx) (op : ftype_minmax_op)
  (** F extension: Floating-point comparison (FEQ.S, FLT.S, FLE.S)
      Parameters: fs1, fs2 (FP source registers), rd (integer destination), operation type *)
  | FCMP (fs1 fs2 : regidx) (rd : regidx) (op : ftype_cmp_op)
  (** F extension: Float-to-int conversion (FCVT.W.S, FCVT.WU.S)
      Parameters: fs1 (FP source), rd (integer destination), rm (rounding mode), operation type *)
  | FCVT_F2I (fs1 : regidx) (rd : regidx) (rm : bv 3%N) (op : ftype_cvt_f2i_op)
  (** F extension: Int-to-float conversion (FCVT.S.W, FCVT.S.WU)
      Parameters: rs1 (integer source), fd (FP destination), rm (rounding mode), operation type *)
  | FCVT_I2F (rs1 : regidx) (fd : regidx) (rm : bv 3%N) (op : ftype_cvt_i2f_op)
  (** F extension: Move FP bits to integer register
      Parameters: fs1 (FP source), rd (integer destination) *)
  | FMV_X_W (fs1 : regidx) (rd : regidx)
  (** F extension: Move integer bits to FP register
      Parameters: rs1 (integer source), fd (FP destination) *)
  | FMV_W_X (rs1 : regidx) (fd : regidx)
  (** F extension: Classify floating-point value
      Parameters: fs1 (FP source), rd (integer destination) *)
  | FCLASS (fs1 : regidx) (rd : regidx)
  (** RV64F extension: Float-to-64bit-int conversion (FCVT.L.S, FCVT.LU.S)
      Parameters: fs1 (FP source), rd (integer destination), rm (rounding mode), operation type *)
  | FCVT_F2I64 (fs1 : regidx) (rd : regidx) (rm : bv 3%N) (op : ftype_cvt_f2i64_op)
  (** RV64F extension: 64bit-int-to-float conversion (FCVT.S.L, FCVT.S.LU)
      Parameters: rs1 (integer source), fd (FP destination), rm (rounding mode), operation type *)
  | FCVT_I642F (rs1 : regidx) (fd : regidx) (rm : bv 3%N) (op : ftype_cvt_i642f_op)
  | ILLEGAL : instr regidx.

End InstrDef.

Arguments instr {H} regidx.

(** Module for instruction execution *)
Module InstrIR (Import a: config) (Import interpreter: Interpreter a).

  Module Import base_inst := Inst a interpreter.
  Module Import m_inst := MInst a interpreter.
  Module Import a_inst := AInst a interpreter.
  Module Import zicsr_inst := ZicsrInst a interpreter.
  Module Import f_inst := FInst a interpreter.
  Module Import events := base_inst.events.
  Definition regidx := reg_id num_regs.

  Section Execute.
    Context `{BitVec}.

    (** Instantiate the instr type with our specific reg_id *)
    Definition instr_t := instr regidx.

    (** Execute a decoded instruction.
        Corresponds to Sail's scattered function execute.

        This function pattern matches on the instruction variant and
        dispatches to the appropriate semantic function from base_insts.

        Parameters:
        - [i]: The decoded instruction with operands

        Returns: An ITree effect producing an ExecResult
     *)
    Definition execute (i : instr_t) : itree (ProcessorE +' VMemE) ExecResult :=
      match i with
      | ITYPE _ imm rs1 rd op =>
          base_inst.exec_ITYPE imm rs1 rd op
      | RTYPE _ rs1 rs2 rd op =>
          base_inst.exec_RTYPE rs1 rs2 rd op
      | BTYPE _ imm rs1 rs2 op =>
          base_inst.exec_BType imm rs1 rs2 op
      | UTYPE _ imm rd op =>
          base_inst.exec_UType imm rd op
      | SHIFTIOP _ shamt rs1 rd op =>
          base_inst.exec_SHIFTIOP shamt rs1 rd op
      | JALTYPE _ imm rd =>
          base_inst.exec_JALOP imm rd
      | JALRTYPE _ imm rs1 rd =>
          base_inst.exec_JALROP imm rs1 rd
      | ADDIWOP _ imm rs1 rd =>
          base_inst.exec_ADDIWOP imm rs1 rd
      | RTYPEW _ rs1 rs2 rd op =>
          base_inst.exec_RTYPEW rs1 rs2 rd op
      | LOAD _ imm rs1 rd is_unsigned width =>
          base_inst.exec_LOAD imm rs1 rd is_unsigned width
      | STORE _ imm rs1 rs2 width =>
          base_inst.exec_STORE imm rs1 rs2 width
      | MTYPE _ rs1 rs2 rd op =>
          m_inst.exec_MTYPE rs1 rs2 rd op
      | MTYPEW _ rs1 rs2 rd op =>
          m_inst.exec_MTYPEW rs1 rs2 rd op
      | ATYPE _ rs1 rs2 rd width aq rl op =>
          a_inst.exec_ATYPE rs1 rs2 rd width aq rl op
      | CSRTYPE _ csr rs1 rd op =>
          zicsr_inst.exec_CSRTYPE csr rs1 rd op
      | CSRITYPE _ csr uimm rd op =>
          zicsr_inst.exec_CSRITYPE csr uimm rd op
      | MRET _ =>
          base_inst.exec_MRET
      | FENCE _ pred succ =>
          base_inst.exec_FENCE pred succ
      (** F extension instructions *)
      | FLOAD _ imm rs1 fd =>
          f_inst.exec_FLOAD imm rs1 fd
      | FSTORE _ imm rs1 fs2 =>
          f_inst.exec_FSTORE imm rs1 fs2
      | FARITH _ fs1 fs2 fd rm op =>
          f_inst.exec_FARITH fs1 fs2 fd rm op
      | FSQRT _ fs1 fd rm =>
          f_inst.exec_FSQRT fs1 fd rm
      | FFMA _ fs1 fs2 fs3 fd rm op =>
          f_inst.exec_FFMA fs1 fs2 fs3 fd rm op
      | FSGNJ _ fs1 fs2 fd op =>
          f_inst.exec_FSGNJ fs1 fs2 fd op
      | FMINMAX _ fs1 fs2 fd op =>
          f_inst.exec_FMINMAX fs1 fs2 fd op
      | FCMP _ fs1 fs2 rd op =>
          f_inst.exec_FCMP fs1 fs2 rd op
      | FCVT_F2I _ fs1 rd rm op =>
          f_inst.exec_FCVT_F2I fs1 rd rm op
      | FCVT_I2F _ rs1 fd rm op =>
          f_inst.exec_FCVT_I2F rs1 fd rm op
      | FMV_X_W _ fs1 rd =>
          f_inst.exec_FMV_X_W fs1 rd
      | FMV_W_X _ rs1 fd =>
          f_inst.exec_FMV_W_X rs1 fd
      | FCLASS _ fs1 rd =>
          f_inst.exec_FCLASS fs1 rd
      (** RV64F extension instructions *)
      | FCVT_F2I64 _ fs1 rd rm op =>
          f_inst.exec_FCVT_F2I64 fs1 rd rm op
      | FCVT_I642F _ rs1 fd rm op =>
          f_inst.exec_FCVT_I642F rs1 fd rm op
      | ILLEGAL _ =>
          Ret Illegal_Instruction
      end.

  End Execute.

End InstrIR.
