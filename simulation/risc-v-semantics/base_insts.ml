open BinNat
open CategoryOps
open Datatypes
open Fin
open Function
open ITreeDefinition
open Monad
open Subevent
open Sum
open VMConfig
open Arch
open Csr_addrs
open Data

type __ = Obj.t
let __ = let rec f _ = Obj.repr f in Obj.repr f

type itype_op_type =
| ADDI
| SLTI
| SLTIU
| ANDI
| ORI
| XORI

type rtype_op_type =
| ADD
| SUB
| SLT
| SLTU
| AND
| OR
| XOR
| SLL
| SRL
| SRA

type btype_op_type =
| BEQ
| BNE
| BLT
| BGE
| BLTU
| BGEU

type rtypew_op_type =
| ADDW
| SUBW
| SLLW
| SRLW
| SRAW

type ui_op_type =
| LUI
| AUIPC

type shifti_op_type =
| SLLI
| SRLI
| SRAI

module Inst =
 functor (Coq_config:Coq_config) ->
 functor (Coq_interpreter:sig
  module Coq_events :
   sig
    type regidx = t

    type 'x coq_ProcessorE =
    | RegRead of regidx
    | RegWrite of regidx * bv
    | FPRegRead of regidx
    | FPRegWrite of regidx * bv
    | NextPCWrite of bv
    | NextPCRead
    | PCRead
    | PCWrite of bv
    | CSRRead of bv
    | CSRWrite of bv * bv
    | PrivRead
    | PrivWrite of Big_int_Z.big_int

    type 'x coq_VMemE =
    | VMemRead of bv * bv * coq_WIDTH * bool
    | VMemWrite of bv * bv * coq_WIDTH * bv * bool
    | VMemInstrFetch of bv

    type 'x coq_VMemAddrE =
    | VMemReadAddr of bv * bv * coq_WIDTH * Events.coq_AccessType * bool
       * bool * bool
    | VMemWriteAddr of bv * bv * coq_WIDTH * bv * Events.coq_AccessType
       * bool * bool * bool
    | VMemAddrInstrFetch of bv
   end

  type regidx = reg_id

  type state

  type ('x0, 'x) stateT

  val processor_event_handler :
    'a1 Coq_events.coq_ProcessorE -> (__, 'a1) stateT

  val vmem_event_handler :
    'a1 Coq_events.coq_VMemE -> (__ Coq_events.coq_VMemAddrE, 'a1) stateT

  val vmemaddr_event_handler :
    vm_mode -> coq_VMConfig -> 'a1 Coq_events.coq_VMemAddrE -> (__
    Events.coq_PMemE, 'a1) stateT
 end) ->
 struct
  (** val coq_XLEN_BYTES : coq_WIDTH **)

  let coq_XLEN_BYTES =
    (fun fO fp n -> if Big_int_Z.sign_big_int n <= 0 then fO () else fp n)
      (fun _ -> Doubleword)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
        (fun _ -> Doubleword)
        (fun p0 ->
        (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
          (fun _ -> Doubleword)
          (fun p1 ->
          (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
            (fun _ -> Doubleword)
            (fun p2 ->
            (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
              (fun _ -> Doubleword)
              (fun p3 ->
              (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
                (fun _ -> Doubleword)
                (fun p4 ->
                (fun f2p1 f2p f1 p ->
  if Big_int_Z.le_big_int p Big_int_Z.unit_big_int then f1 () else
  let (q,r) = Big_int_Z.quomod_big_int p (Big_int_Z.big_int_of_int 2) in
  if Big_int_Z.eq_big_int r Big_int_Z.zero_big_int then f2p q else f2p1 q)
                  (fun _ -> Doubleword)
                  (fun _ -> Doubleword)
                  (fun _ -> Word)
                  p4)
                (fun _ -> Doubleword)
                p3)
              (fun _ -> Doubleword)
              p2)
            (fun _ -> Doubleword)
            p1)
          (fun _ -> Doubleword)
          p0)
        (fun _ -> Doubleword)
        p)
      Coq_config.coq_XLEN

  type regidx = t

  module Coq_events = Coq_interpreter.Coq_events

  (** val coq_ITYPE_aux :
      coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx -> (bv -> bv
      -> bv) -> ((__ Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __)
      sum1, coq_ExecResult) itree **)

  let coq_ITYPE_aux _ imm rs1 rd wval =
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.RegRead rs1)))
      (fun x_rs1 ->
      ITree.bind
        (ITree.trigger
          (subevent
            (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
              coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
              (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
            (Coq_events.RegWrite (rd, (wval x_rs1 imm)))))
        (fun _ -> ret (Obj.magic coq_Monad_itree) Retire_Success))

  (** val exec_ITYPE :
      coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx ->
      itype_op_type -> ((__ Coq_events.coq_ProcessorE, __
      Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree **)

  let exec_ITYPE h imm rs1 rd op =
    let immext =
      h.sign_extend (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int))) Coq_config.coq_XLEN imm
    in
    (match op with
     | ADDI -> coq_ITYPE_aux h immext rs1 rd (h.bv_add Coq_config.coq_XLEN)
     | SLTI ->
       coq_ITYPE_aux h immext rs1 rd (fun x y ->
         h.zero_extend Big_int_Z.unit_big_int Coq_config.coq_XLEN
           (h.bv_slt Coq_config.coq_XLEN x y))
     | SLTIU ->
       coq_ITYPE_aux h immext rs1 rd (fun x y ->
         h.zero_extend Big_int_Z.unit_big_int Coq_config.coq_XLEN
           (h.bv_sltu Coq_config.coq_XLEN x y))
     | ANDI -> coq_ITYPE_aux h immext rs1 rd (h.bv_and Coq_config.coq_XLEN)
     | ORI -> coq_ITYPE_aux h immext rs1 rd (h.bv_or Coq_config.coq_XLEN)
     | XORI -> coq_ITYPE_aux h immext rs1 rd (h.bv_xor Coq_config.coq_XLEN))

  (** val coq_RTYPE_aux :
      coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
      Coq_events.regidx -> (bv -> bv -> bv) -> ((__
      Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
      coq_ExecResult) itree **)

  let coq_RTYPE_aux _ rs1 rs2 rd wval =
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.RegRead rs1)))
      (fun x_rs1 ->
      ITree.bind
        (ITree.trigger
          (subevent
            (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
              coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
              (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
            (Coq_events.RegRead rs2)))
        (fun x_rs2 ->
        ITree.bind
          (ITree.trigger
            (subevent
              (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
              (Coq_events.RegWrite (rd, (wval x_rs1 x_rs2)))))
          (fun _ -> ret (Obj.magic coq_Monad_itree) Retire_Success)))

  (** val exec_RTYPE :
      coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
      Coq_events.regidx -> rtype_op_type -> ((__ Coq_events.coq_ProcessorE,
      __ Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree **)

  let exec_RTYPE h rs1 rs2 rd op =
    let log2_xlen = N.log2 Coq_config.coq_XLEN in
    let mask_shamt = fun y ->
      h.zero_extend log2_xlen Coq_config.coq_XLEN
        (h.bv_extract Coq_config.coq_XLEN Big_int_Z.zero_big_int log2_xlen y)
    in
    (match op with
     | ADD -> coq_RTYPE_aux h rs1 rs2 rd (h.bv_add Coq_config.coq_XLEN)
     | SUB -> coq_RTYPE_aux h rs1 rs2 rd (h.bv_sub Coq_config.coq_XLEN)
     | SLT ->
       coq_RTYPE_aux h rs1 rs2 rd (fun x y ->
         h.zero_extend Big_int_Z.unit_big_int Coq_config.coq_XLEN
           (h.bv_slt Coq_config.coq_XLEN x y))
     | SLTU ->
       coq_RTYPE_aux h rs1 rs2 rd (fun x y ->
         h.zero_extend Big_int_Z.unit_big_int Coq_config.coq_XLEN
           (h.bv_sltu Coq_config.coq_XLEN x y))
     | AND -> coq_RTYPE_aux h rs1 rs2 rd (h.bv_and Coq_config.coq_XLEN)
     | OR -> coq_RTYPE_aux h rs1 rs2 rd (h.bv_or Coq_config.coq_XLEN)
     | XOR -> coq_RTYPE_aux h rs1 rs2 rd (h.bv_xor Coq_config.coq_XLEN)
     | SLL ->
       coq_RTYPE_aux h rs1 rs2 rd (fun x y ->
         h.bv_shiftl Coq_config.coq_XLEN x (mask_shamt y))
     | SRL ->
       coq_RTYPE_aux h rs1 rs2 rd (fun x y ->
         h.bv_shiftr Coq_config.coq_XLEN x (mask_shamt y))
     | SRA ->
       coq_RTYPE_aux h rs1 rs2 rd (fun x y ->
         h.bv_ashiftr Coq_config.coq_XLEN x (mask_shamt y)))

  (** val jump_to :
      coq_BitVec -> bv -> ((__ Coq_events.coq_ProcessorE, __
      Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree **)

  let jump_to _ target =
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.NextPCWrite target)))
      (fun _ -> ret (Obj.magic coq_Monad_itree) Retire_Success)

  (** val exec_BType :
      coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx ->
      btype_op_type -> ((__ Coq_events.coq_ProcessorE, __
      Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree **)

  let exec_BType h imm rs1 rs2 op =
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.RegRead rs1)))
      (fun x_rs1 ->
      ITree.bind
        (ITree.trigger
          (subevent
            (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
              coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
              (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
            (Coq_events.RegRead rs2)))
        (fun x_rs2 ->
        ITree.bind
          (ITree.trigger
            (subevent
              (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
              Coq_events.PCRead))
          (fun pc ->
          let taken =
            match op with
            | BEQ -> h.bv_equal Coq_config.coq_XLEN x_rs1 x_rs2
            | BNE -> negb (h.bv_equal Coq_config.coq_XLEN x_rs1 x_rs2)
            | BLT -> h.bv_lt Coq_config.coq_XLEN x_rs1 x_rs2
            | BGE -> negb (h.bv_lt Coq_config.coq_XLEN x_rs1 x_rs2)
            | BLTU -> h.bv_ltu Coq_config.coq_XLEN x_rs1 x_rs2
            | BGEU -> negb (h.bv_ltu Coq_config.coq_XLEN x_rs1 x_rs2)
          in
          if taken
          then jump_to h
                 (h.bv_add Coq_config.coq_XLEN pc
                   (h.sign_extend
                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                     (Big_int_Z.mult_int_big_int 2
                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                     Big_int_Z.unit_big_int))) Coq_config.coq_XLEN imm))
          else ret (Obj.magic coq_Monad_itree) Retire_Success)))

  (** val exec_UType :
      coq_BitVec -> bv -> Coq_events.regidx -> ui_op_type -> ((__
      Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
      coq_ExecResult) itree **)

  let exec_UType h imm rd op =
    let immext =
      h.sign_extend Coq_config.coq_XLEN Coq_config.coq_XLEN
        (h.bv_concat (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2
          ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
          (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
          Big_int_Z.unit_big_int))) Coq_config.coq_XLEN imm
          (h.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
            (Big_int_Z.mult_int_big_int 2
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            Big_int_Z.unit_big_int))) Big_int_Z.zero_big_int))
    in
    (match op with
     | LUI ->
       ITree.bind
         (ITree.trigger
           (subevent
             (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
               coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
               (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
             (Coq_events.RegWrite (rd, immext))))
         (fun _ -> ret (Obj.magic coq_Monad_itree) Retire_Success)
     | AUIPC ->
       ITree.bind
         (ITree.trigger
           (subevent
             (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
               coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
               (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
             Coq_events.PCRead))
         (fun x_pc ->
         ITree.bind
           (ITree.trigger
             (subevent
               (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                 coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                 (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
               (Coq_events.RegWrite (rd,
               (h.bv_add Coq_config.coq_XLEN x_pc immext)))))
           (fun _ -> ret (Obj.magic coq_Monad_itree) Retire_Success)))

  (** val exec_SHIFTIOP :
      coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx ->
      shifti_op_type -> ((__ Coq_events.coq_ProcessorE, __
      Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree **)

  let exec_SHIFTIOP h shamt rs1 rd op =
    let log2_xlen = N.log2 Coq_config.coq_XLEN in
    let shamt_bits =
      h.bv_extract (Big_int_Z.mult_int_big_int 2
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int)) Big_int_Z.zero_big_int log2_xlen shamt
    in
    let shamt_ext = h.zero_extend log2_xlen Coq_config.coq_XLEN shamt_bits in
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.RegRead rs1)))
      (fun x_rs1 ->
      let v =
        match op with
        | SLLI -> h.bv_shiftl Coq_config.coq_XLEN x_rs1 shamt_ext
        | SRLI -> h.bv_shiftr Coq_config.coq_XLEN x_rs1 shamt_ext
        | SRAI -> h.bv_ashiftr Coq_config.coq_XLEN x_rs1 shamt_ext
      in
      ITree.bind
        (ITree.trigger
          (subevent
            (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
              coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
              (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
            (Coq_events.RegWrite (rd, v))))
        (fun _ -> ret (Obj.magic coq_Monad_itree) Retire_Success))

  (** val exec_JALOP :
      coq_BitVec -> bv -> Coq_events.regidx -> ((__
      Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
      coq_ExecResult) itree **)

  let exec_JALOP h imm rd =
    let immext =
      h.sign_extend
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (Big_int_Z.mult_int_big_int 2
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))
        Coq_config.coq_XLEN imm
    in
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          Coq_events.NextPCRead))
      (fun link_address ->
      ITree.bind
        (ITree.trigger
          (subevent
            (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
              coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
              (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
            Coq_events.PCRead))
        (fun pc ->
        ITree.bind (jump_to h (h.bv_add Coq_config.coq_XLEN pc immext))
          (fun jump_ret ->
          match jump_ret with
          | Retire_Success ->
            ITree.bind
              (ITree.trigger
                (subevent
                  (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                    coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                    (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                  (Coq_events.RegWrite (rd, link_address))))
              (fun _ -> ret (Obj.magic coq_Monad_itree) Retire_Success)
          | Illegal_Instruction ->
            ret (Obj.magic coq_Monad_itree) Illegal_Instruction)))

  (** val exec_JALROP :
      coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx -> ((__
      Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
      coq_ExecResult) itree **)

  let exec_JALROP h imm rs1 rd =
    let immext =
      h.sign_extend (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int))) Coq_config.coq_XLEN imm
    in
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          Coq_events.NextPCRead))
      (fun link_address ->
      ITree.bind
        (ITree.trigger
          (subevent
            (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
              coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
              (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
            (Coq_events.RegRead rs1)))
        (fun x_rs1 ->
        let target =
          h.bv_and Coq_config.coq_XLEN
            (h.bv_add Coq_config.coq_XLEN x_rs1 immext)
            (h.bv_not Coq_config.coq_XLEN
              (h.coq_Z_to_bv Coq_config.coq_XLEN Big_int_Z.unit_big_int))
        in
        ITree.bind (jump_to h target) (fun jump_ret ->
          match jump_ret with
          | Retire_Success ->
            ITree.bind
              (ITree.trigger
                (subevent
                  (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                    coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                    (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                  (Coq_events.RegWrite (rd, link_address))))
              (fun _ -> ret (Obj.magic coq_Monad_itree) Retire_Success)
          | Illegal_Instruction ->
            ret (Obj.magic coq_Monad_itree) Illegal_Instruction)))

  (** val exec_ADDIWOP :
      coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx -> ((__
      Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
      coq_ExecResult) itree **)

  let exec_ADDIWOP h imm rs1 rd =
    let immext =
      h.sign_extend (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int))) Coq_config.coq_XLEN imm
    in
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.RegRead rs1)))
      (fun x_rs1 ->
      let sum = h.bv_add Coq_config.coq_XLEN x_rs1 immext in
      let result =
        h.sign_extend (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          Big_int_Z.unit_big_int))))) Coq_config.coq_XLEN
          (h.bv_extract Coq_config.coq_XLEN Big_int_Z.zero_big_int
            (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
            (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
            (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) sum)
      in
      ITree.bind
        (ITree.trigger
          (subevent
            (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
              coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
              (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
            (Coq_events.RegWrite (rd, result))))
        (fun _ -> ret (Obj.magic coq_Monad_itree) Retire_Success))

  (** val coq_RTYPEW_aux :
      coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
      Coq_events.regidx -> (bv -> bv -> bv) -> ((__
      Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
      coq_ExecResult) itree **)

  let coq_RTYPEW_aux h rs1 rs2 rd wval =
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.RegRead rs1)))
      (fun x_rs1 ->
      ITree.bind
        (ITree.trigger
          (subevent
            (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
              coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
              (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
            (Coq_events.RegRead rs2)))
        (fun x_rs2 ->
        let x_rs1_32 =
          h.bv_extract Coq_config.coq_XLEN Big_int_Z.zero_big_int
            (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
            (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
            (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) x_rs1
        in
        let x_rs2_32 =
          h.bv_extract Coq_config.coq_XLEN Big_int_Z.zero_big_int
            (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
            (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
            (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) x_rs2
        in
        ITree.bind
          (ITree.trigger
            (subevent
              (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
              (Coq_events.RegWrite (rd,
              (h.sign_extend (Big_int_Z.mult_int_big_int 2
                (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                Big_int_Z.unit_big_int))))) Coq_config.coq_XLEN
                (wval x_rs1_32 x_rs2_32))))))
          (fun _ -> ret (Obj.magic coq_Monad_itree) Retire_Success)))

  (** val exec_RTYPEW :
      coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
      Coq_events.regidx -> rtypew_op_type -> ((__ Coq_events.coq_ProcessorE,
      __ Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree **)

  let exec_RTYPEW h rs1 rs2 rd op =
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.RegRead rs2)))
      (fun x_rs2 ->
      let x_rs2_32 =
        h.bv_extract Coq_config.coq_XLEN Big_int_Z.zero_big_int
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) x_rs2
      in
      let shamt_32 =
        h.zero_extend
          ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
          (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
          (h.bv_extract (Big_int_Z.mult_int_big_int 2
            (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
            (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
            Big_int_Z.unit_big_int))))) Big_int_Z.zero_big_int
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)) x_rs2_32)
      in
      (match op with
       | ADDW ->
         coq_RTYPEW_aux h rs1 rs2 rd
           (h.bv_add (Big_int_Z.mult_int_big_int 2
             (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
             (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
             Big_int_Z.unit_big_int))))))
       | SUBW ->
         coq_RTYPEW_aux h rs1 rs2 rd
           (h.bv_sub (Big_int_Z.mult_int_big_int 2
             (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
             (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
             Big_int_Z.unit_big_int))))))
       | SLLW ->
         coq_RTYPEW_aux h rs1 rs2 rd (fun x _ ->
           h.bv_shiftl (Big_int_Z.mult_int_big_int 2
             (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
             (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
             Big_int_Z.unit_big_int))))) x shamt_32)
       | SRLW ->
         coq_RTYPEW_aux h rs1 rs2 rd (fun x _ ->
           h.bv_shiftr (Big_int_Z.mult_int_big_int 2
             (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
             (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
             Big_int_Z.unit_big_int))))) x shamt_32)
       | SRAW ->
         coq_RTYPEW_aux h rs1 rs2 rd (fun x _ ->
           h.bv_ashiftr (Big_int_Z.mult_int_big_int 2
             (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
             (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
             Big_int_Z.unit_big_int))))) x shamt_32)))

  (** val exec_LOAD :
      coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx -> bool ->
      coq_WIDTH -> ((__ Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE,
      __) sum1, coq_ExecResult) itree **)

  let exec_LOAD h imm rs1 rd is_unsigned width =
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.RegRead rs1)))
      (fun vaddr ->
      let offset =
        h.sign_extend (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2
          ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
          Big_int_Z.unit_big_int))) Coq_config.coq_XLEN imm
      in
      ITree.bind
        (ITree.trigger
          (subevent
            (coq_ReSum_inr (Obj.magic __) (fun _ _ _ x x0 _ ->
              coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inr_sum1) __ __ __
              (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
            (Coq_events.VMemRead (vaddr, offset, width, false))))
        (fun mem_result ->
        match mem_result with
        | Ok data ->
          let result =
            if is_unsigned
            then data
            else h.sign_extend (width_to_bits width) Coq_config.coq_XLEN
                   (h.bv_extract Coq_config.coq_XLEN Big_int_Z.zero_big_int
                     (width_to_bits width) data)
          in
          ITree.bind
            (ITree.trigger
              (subevent
                (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                  coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                  (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                (Coq_events.RegWrite (rd, result))))
            (fun _ -> ret (Obj.magic coq_Monad_itree) Retire_Success)
        | Err e -> ret (Obj.magic coq_Monad_itree) e))

  (** val exec_STORE :
      coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx -> coq_WIDTH
      -> ((__ Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
      coq_ExecResult) itree **)

  let exec_STORE h imm rs1 rs2 width =
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.RegRead rs1)))
      (fun vaddr ->
      ITree.bind
        (ITree.trigger
          (subevent
            (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
              coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
              (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
            (Coq_events.RegRead rs2)))
        (fun data ->
        let offset =
          h.sign_extend (Big_int_Z.mult_int_big_int 2
            (Big_int_Z.mult_int_big_int 2
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            Big_int_Z.unit_big_int))) Coq_config.coq_XLEN imm
        in
        ITree.bind
          (ITree.trigger
            (subevent
              (coq_ReSum_inr (Obj.magic __) (fun _ _ _ x x0 _ ->
                coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inr_sum1) __ __ __
                (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
              (Coq_events.VMemWrite (vaddr, offset, width, data, false))))
          (fun mem_result ->
          match mem_result with
          | Ok _ -> ret (Obj.magic coq_Monad_itree) Retire_Success
          | Err e -> ret (Obj.magic coq_Monad_itree) e)))

  (** val exec_MRET :
      coq_BitVec -> ((__ Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE,
      __) sum1, coq_ExecResult) itree **)

  let exec_MRET h =
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.CSRRead
          (h.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
            (Big_int_Z.mult_int_big_int 2
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            Big_int_Z.unit_big_int))) coq_CSR_MEPC))))
      (fun mepc_result ->
      match mepc_result with
      | Ok mepc_val ->
        ITree.bind
          (ITree.trigger
            (subevent
              (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
              (Coq_events.CSRRead
              (h.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
                (Big_int_Z.mult_int_big_int 2
                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                Big_int_Z.unit_big_int))) coq_CSR_MSTATUS))))
          (fun mstatus_result ->
          match mstatus_result with
          | Ok mstatus ->
            let mpp =
              h.bv_to_N (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
                (h.bv_extract Coq_config.coq_XLEN
                  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                  (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))
                  (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
                  mstatus)
            in
            let mpie =
              h.bv_extract Coq_config.coq_XLEN
                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                Big_int_Z.unit_big_int)) Big_int_Z.unit_big_int mstatus
            in
            let mask =
              h.bv_not Coq_config.coq_XLEN
                (h.coq_Z_to_bv Coq_config.coq_XLEN
                  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                  (Big_int_Z.mult_int_big_int 2
                  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                  (Big_int_Z.mult_int_big_int 2
                  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                  (Big_int_Z.mult_int_big_int 2
                  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                  Big_int_Z.unit_big_int)))))))))))))
            in
            let mstatus_cleared = h.bv_and Coq_config.coq_XLEN mstatus mask in
            let new_mie =
              h.bv_shiftl Coq_config.coq_XLEN
                (h.zero_extend Big_int_Z.unit_big_int Coq_config.coq_XLEN
                  mpie)
                (h.coq_Z_to_bv Coq_config.coq_XLEN
                  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                  Big_int_Z.unit_big_int))
            in
            let new_mpie =
              h.coq_Z_to_bv Coq_config.coq_XLEN (Big_int_Z.mult_int_big_int 2
                (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                Big_int_Z.unit_big_int)))))))
            in
            let new_mstatus =
              h.bv_or Coq_config.coq_XLEN
                (h.bv_or Coq_config.coq_XLEN mstatus_cleared new_mie) new_mpie
            in
            ITree.bind
              (ITree.trigger
                (subevent
                  (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                    coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                    (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                  (Coq_events.CSRWrite
                  ((h.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                     Big_int_Z.unit_big_int))) coq_CSR_MSTATUS),
                  new_mstatus))))
              (fun _ ->
              ITree.bind
                (ITree.trigger
                  (subevent
                    (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                      coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                      (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                    (Coq_events.PrivWrite mpp)))
                (fun _ ->
                ITree.bind
                  (ITree.trigger
                    (subevent
                      (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                        coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __
                        __ (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                      (Coq_events.NextPCWrite mepc_val)))
                  (fun _ -> ret (Obj.magic coq_Monad_itree) Retire_Success)))
          | Err e -> ret (Obj.magic coq_Monad_itree) e)
      | Err e -> ret (Obj.magic coq_Monad_itree) e)

  (** val exec_FENCE :
      coq_BitVec -> bv -> bv -> ((__ Coq_events.coq_ProcessorE, __
      Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree **)

  let exec_FENCE _ _ _ =
    ret (Obj.magic coq_Monad_itree) Retire_Success
 end
