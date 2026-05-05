open CategoryOps
open Fin
open Function
open ITreeDefinition
open Monad
open Subevent
open Sum
open VMConfig
open Arch
open Data

type __ = Obj.t
let __ = let rec f _ = Obj.repr f in Obj.repr f

type amo_op_type =
| LR
| SC
| AMOSWAP
| AMOADD
| AMOXOR
| AMOAND
| AMOOR
| AMOMIN
| AMOMAX
| AMOMINU
| AMOMAXU

module AInst =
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
  type regidx = t

  module Coq_events = Coq_interpreter.Coq_events

  (** val zero_offset : coq_BitVec -> bv **)

  let zero_offset h =
    h.coq_Z_to_bv Coq_config.coq_XLEN Big_int_Z.zero_big_int

  (** val bv_mins : coq_BitVec -> bv -> bv -> bv **)

  let bv_mins h a b =
    if h.bv_lt Coq_config.coq_XLEN a b then a else b

  (** val bv_maxs : coq_BitVec -> bv -> bv -> bv **)

  let bv_maxs h a b =
    if h.bv_lt Coq_config.coq_XLEN a b then b else a

  (** val bv_minu : coq_BitVec -> bv -> bv -> bv **)

  let bv_minu h a b =
    if h.bv_ltu Coq_config.coq_XLEN a b then a else b

  (** val bv_maxu : coq_BitVec -> bv -> bv -> bv **)

  let bv_maxu h a b =
    if h.bv_ltu Coq_config.coq_XLEN a b then b else a

  (** val bv_mins_32 : coq_BitVec -> bv -> bv -> bv **)

  let bv_mins_32 h a b =
    if h.bv_lt (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) a b
    then a
    else b

  (** val bv_maxs_32 : coq_BitVec -> bv -> bv -> bv **)

  let bv_maxs_32 h a b =
    if h.bv_lt (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) a b
    then b
    else a

  (** val bv_minu_32 : coq_BitVec -> bv -> bv -> bv **)

  let bv_minu_32 h a b =
    if h.bv_ltu (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) a b
    then a
    else b

  (** val bv_maxu_32 : coq_BitVec -> bv -> bv -> bv **)

  let bv_maxu_32 h a b =
    if h.bv_ltu (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) a b
    then b
    else a

  (** val sign_extend_load : coq_BitVec -> coq_WIDTH -> bv -> bv **)

  let sign_extend_load h width data =
    match width with
    | Word ->
      h.sign_extend (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int))))) Coq_config.coq_XLEN
        (h.bv_extract Coq_config.coq_XLEN Big_int_Z.zero_big_int
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) data)
    | _ -> data

  (** val amo_op_word : coq_BitVec -> amo_op_type -> bv -> bv -> bv **)

  let amo_op_word h op old_val src_val =
    let old_32 =
      h.bv_extract Coq_config.coq_XLEN Big_int_Z.zero_big_int
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) old_val
    in
    let src_32 =
      h.bv_extract Coq_config.coq_XLEN Big_int_Z.zero_big_int
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) src_val
    in
    let result_32 =
      match op with
      | AMOSWAP -> src_32
      | AMOADD ->
        h.bv_add (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) old_32
          src_32
      | AMOXOR ->
        h.bv_xor (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) old_32
          src_32
      | AMOAND ->
        h.bv_and (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) old_32
          src_32
      | AMOOR ->
        h.bv_or (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) old_32
          src_32
      | AMOMIN -> bv_mins_32 h old_32 src_32
      | AMOMAX -> bv_maxs_32 h old_32 src_32
      | AMOMINU -> bv_minu_32 h old_32 src_32
      | AMOMAXU -> bv_maxu_32 h old_32 src_32
      | _ -> old_32
    in
    h.zero_extend (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
      Coq_config.coq_XLEN result_32

  (** val amo_op_dword : coq_BitVec -> amo_op_type -> bv -> bv -> bv **)

  let amo_op_dword h op old_val src_val =
    match op with
    | AMOSWAP -> src_val
    | AMOADD -> h.bv_add Coq_config.coq_XLEN old_val src_val
    | AMOXOR -> h.bv_xor Coq_config.coq_XLEN old_val src_val
    | AMOAND -> h.bv_and Coq_config.coq_XLEN old_val src_val
    | AMOOR -> h.bv_or Coq_config.coq_XLEN old_val src_val
    | AMOMIN -> bv_mins h old_val src_val
    | AMOMAX -> bv_maxs h old_val src_val
    | AMOMINU -> bv_minu h old_val src_val
    | AMOMAXU -> bv_maxu h old_val src_val
    | _ -> old_val

  (** val exec_LR :
      coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> coq_WIDTH ->
      bool -> bool -> ((__ Coq_events.coq_ProcessorE, __
      Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree **)

  let exec_LR h rs1 rd width _ _ =
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.RegRead rs1)))
      (fun addr ->
      ITree.bind
        (ITree.trigger
          (subevent
            (coq_ReSum_inr (Obj.magic __) (fun _ _ _ x x0 _ ->
              coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inr_sum1) __ __ __
              (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
            (Coq_events.VMemRead (addr, (zero_offset h), width, true))))
        (fun mem_result ->
        match mem_result with
        | Ok data ->
          ITree.bind
            (ITree.trigger
              (subevent
                (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                  coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                  (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                (Coq_events.RegWrite (rd, (sign_extend_load h width data)))))
            (fun _ -> ret (Obj.magic coq_Monad_itree) Retire_Success)
        | Err e -> ret (Obj.magic coq_Monad_itree) e))

  (** val exec_SC :
      coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
      Coq_events.regidx -> coq_WIDTH -> bool -> bool -> ((__
      Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
      coq_ExecResult) itree **)

  let exec_SC h rs1 rs2 rd width _ _ =
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.RegRead rs1)))
      (fun addr ->
      ITree.bind
        (ITree.trigger
          (subevent
            (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
              coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
              (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
            (Coq_events.RegRead rs2)))
        (fun data ->
        ITree.bind
          (ITree.trigger
            (subevent
              (coq_ReSum_inr (Obj.magic __) (fun _ _ _ x x0 _ ->
                coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inr_sum1) __ __ __
                (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
              (Coq_events.VMemWrite (addr, (zero_offset h), width, data,
              true))))
          (fun mem_result ->
          match mem_result with
          | Ok _ ->
            ITree.bind
              (ITree.trigger
                (subevent
                  (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                    coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                    (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                  (Coq_events.RegWrite (rd,
                  (h.coq_Z_to_bv Coq_config.coq_XLEN Big_int_Z.zero_big_int)))))
              (fun _ -> ret (Obj.magic coq_Monad_itree) Retire_Success)
          | Err _ ->
            ITree.bind
              (ITree.trigger
                (subevent
                  (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                    coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                    (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                  (Coq_events.RegWrite (rd,
                  (h.coq_Z_to_bv Coq_config.coq_XLEN Big_int_Z.unit_big_int)))))
              (fun _ -> ret (Obj.magic coq_Monad_itree) Retire_Success))))

  (** val exec_AMO :
      coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
      Coq_events.regidx -> coq_WIDTH -> bool -> bool -> amo_op_type -> ((__
      Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
      coq_ExecResult) itree **)

  let exec_AMO h rs1 rs2 rd width _ _ op =
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.RegRead rs1)))
      (fun addr ->
      ITree.bind
        (ITree.trigger
          (subevent
            (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
              coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
              (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
            (Coq_events.RegRead rs2)))
        (fun src_val ->
        ITree.bind
          (ITree.trigger
            (subevent
              (coq_ReSum_inr (Obj.magic __) (fun _ _ _ x x0 _ ->
                coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inr_sum1) __ __ __
                (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
              (Coq_events.VMemRead (addr, (zero_offset h), width, false))))
          (fun read_result ->
          match read_result with
          | Ok old_val ->
            let new_val =
              match width with
              | Word -> amo_op_word h op old_val src_val
              | _ -> amo_op_dword h op old_val src_val
            in
            ITree.bind
              (ITree.trigger
                (subevent
                  (coq_ReSum_inr (Obj.magic __) (fun _ _ _ x x0 _ ->
                    coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inr_sum1) __ __ __
                    (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                  (Coq_events.VMemWrite (addr, (zero_offset h), width,
                  new_val, false))))
              (fun write_result ->
              match write_result with
              | Ok _ ->
                ITree.bind
                  (ITree.trigger
                    (subevent
                      (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                        coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __
                        __ (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                      (Coq_events.RegWrite (rd,
                      (sign_extend_load h width old_val)))))
                  (fun _ -> ret (Obj.magic coq_Monad_itree) Retire_Success)
              | Err e -> ret (Obj.magic coq_Monad_itree) e)
          | Err e -> ret (Obj.magic coq_Monad_itree) e)))

  (** val exec_ATYPE :
      coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
      Coq_events.regidx -> coq_WIDTH -> bool -> bool -> amo_op_type -> ((__
      Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
      coq_ExecResult) itree **)

  let exec_ATYPE h rs1 rs2 rd width aq rl op = match op with
  | LR -> exec_LR h rs1 rd width aq rl
  | SC -> exec_SC h rs1 rs2 rd width aq rl
  | _ -> exec_AMO h rs1 rs2 rd width aq rl op
 end
