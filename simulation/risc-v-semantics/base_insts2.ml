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
open Fin0

type __ = Obj.t
let __ = let rec f _ = Obj.repr f in Obj.repr f

type csrtype_op_type =
| CSRRW
| CSRRS
| CSRRC

type csritype_op_type =
| CSRRWI
| CSRRSI
| CSRRCI

module ZicsrInst =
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

  (** val exec_CSRRW :
      coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx -> ((__
      Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
      coq_ExecResult) itree **)

  let exec_CSRRW _ csr rs1 rd =
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.RegRead rs1)))
      (fun src ->
      if (=) (fin_to_nat Coq_config.num_regs rd) 0
      then ITree.bind
             (ITree.trigger
               (subevent
                 (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                   coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                   (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                 (Coq_events.CSRWrite (csr, src))))
             (fun result ->
             match result with
             | Ok _ -> ret (Obj.magic coq_Monad_itree) Retire_Success
             | Err e -> ret (Obj.magic coq_Monad_itree) e)
      else ITree.bind
             (ITree.trigger
               (subevent
                 (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                   coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                   (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                 (Coq_events.CSRRead csr)))
             (fun old_val ->
             match old_val with
             | Ok val0 ->
               ITree.bind
                 (ITree.trigger
                   (subevent
                     (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                       coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __
                       __ (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                     (Coq_events.CSRWrite (csr, src))))
                 (fun result ->
                 match result with
                 | Ok _ ->
                   ITree.bind
                     (ITree.trigger
                       (subevent
                         (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                           coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __
                           __ __ (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                         (Coq_events.RegWrite (rd, val0))))
                     (fun _ -> ret (Obj.magic coq_Monad_itree) Retire_Success)
                 | Err e -> ret (Obj.magic coq_Monad_itree) e)
             | Err e -> ret (Obj.magic coq_Monad_itree) e))

  (** val exec_CSRRS :
      coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx -> ((__
      Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
      coq_ExecResult) itree **)

  let exec_CSRRS h csr rs1 rd =
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.CSRRead csr)))
      (fun old_val ->
      match old_val with
      | Ok val0 ->
        if (=) (fin_to_nat Coq_config.num_regs rs1) 0
        then ITree.bind
               (ITree.trigger
                 (subevent
                   (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                     coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                     (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                   (Coq_events.RegWrite (rd, val0))))
               (fun _ -> ret (Obj.magic coq_Monad_itree) Retire_Success)
        else ITree.bind
               (ITree.trigger
                 (subevent
                   (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                     coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                     (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                   (Coq_events.RegRead rs1)))
               (fun src ->
               let new_val = h.bv_or Coq_config.coq_XLEN val0 src in
               ITree.bind
                 (ITree.trigger
                   (subevent
                     (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                       coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __
                       __ (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                     (Coq_events.CSRWrite (csr, new_val))))
                 (fun result ->
                 match result with
                 | Ok _ ->
                   ITree.bind
                     (ITree.trigger
                       (subevent
                         (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                           coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __
                           __ __ (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                         (Coq_events.RegWrite (rd, val0))))
                     (fun _ -> ret (Obj.magic coq_Monad_itree) Retire_Success)
                 | Err e -> ret (Obj.magic coq_Monad_itree) e))
      | Err e -> ret (Obj.magic coq_Monad_itree) e)

  (** val exec_CSRRC :
      coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx -> ((__
      Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
      coq_ExecResult) itree **)

  let exec_CSRRC h csr rs1 rd =
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.CSRRead csr)))
      (fun old_val ->
      match old_val with
      | Ok val0 ->
        if (=) (fin_to_nat Coq_config.num_regs rs1) 0
        then ITree.bind
               (ITree.trigger
                 (subevent
                   (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                     coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                     (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                   (Coq_events.RegWrite (rd, val0))))
               (fun _ -> ret (Obj.magic coq_Monad_itree) Retire_Success)
        else ITree.bind
               (ITree.trigger
                 (subevent
                   (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                     coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                     (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                   (Coq_events.RegRead rs1)))
               (fun src ->
               let new_val =
                 h.bv_and Coq_config.coq_XLEN val0
                   (h.bv_not Coq_config.coq_XLEN src)
               in
               ITree.bind
                 (ITree.trigger
                   (subevent
                     (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                       coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __
                       __ (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                     (Coq_events.CSRWrite (csr, new_val))))
                 (fun result ->
                 match result with
                 | Ok _ ->
                   ITree.bind
                     (ITree.trigger
                       (subevent
                         (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                           coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __
                           __ __ (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                         (Coq_events.RegWrite (rd, val0))))
                     (fun _ -> ret (Obj.magic coq_Monad_itree) Retire_Success)
                 | Err e -> ret (Obj.magic coq_Monad_itree) e))
      | Err e -> ret (Obj.magic coq_Monad_itree) e)

  (** val exec_CSRRWI :
      coq_BitVec -> bv -> bv -> Coq_events.regidx -> ((__
      Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
      coq_ExecResult) itree **)

  let exec_CSRRWI h csr uimm rd =
    let src =
      h.zero_extend
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))
        Coq_config.coq_XLEN uimm
    in
    if (=) (fin_to_nat Coq_config.num_regs rd) 0
    then ITree.bind
           (ITree.trigger
             (subevent
               (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                 coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                 (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
               (Coq_events.CSRWrite (csr, src))))
           (fun result ->
           match result with
           | Ok _ -> ret (Obj.magic coq_Monad_itree) Retire_Success
           | Err e -> ret (Obj.magic coq_Monad_itree) e)
    else ITree.bind
           (ITree.trigger
             (subevent
               (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                 coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                 (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
               (Coq_events.CSRRead csr)))
           (fun old_val ->
           match old_val with
           | Ok val0 ->
             ITree.bind
               (ITree.trigger
                 (subevent
                   (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                     coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                     (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                   (Coq_events.CSRWrite (csr, src))))
               (fun result ->
               match result with
               | Ok _ ->
                 ITree.bind
                   (ITree.trigger
                     (subevent
                       (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                         coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __
                         __ (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                       (Coq_events.RegWrite (rd, val0))))
                   (fun _ -> ret (Obj.magic coq_Monad_itree) Retire_Success)
               | Err e -> ret (Obj.magic coq_Monad_itree) e)
           | Err e -> ret (Obj.magic coq_Monad_itree) e)

  (** val exec_CSRRSI :
      coq_BitVec -> bv -> bv -> Coq_events.regidx -> ((__
      Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
      coq_ExecResult) itree **)

  let exec_CSRRSI h csr uimm rd =
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.CSRRead csr)))
      (fun old_val ->
      match old_val with
      | Ok val0 ->
        let src =
          h.zero_extend
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))
            Coq_config.coq_XLEN uimm
        in
        let new_val = h.bv_or Coq_config.coq_XLEN val0 src in
        ITree.bind
          (ITree.trigger
            (subevent
              (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
              (Coq_events.CSRWrite (csr, new_val))))
          (fun result ->
          match result with
          | Ok _ ->
            ITree.bind
              (ITree.trigger
                (subevent
                  (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                    coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                    (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                  (Coq_events.RegWrite (rd, val0))))
              (fun _ -> ret (Obj.magic coq_Monad_itree) Retire_Success)
          | Err e -> ret (Obj.magic coq_Monad_itree) e)
      | Err e -> ret (Obj.magic coq_Monad_itree) e)

  (** val exec_CSRRCI :
      coq_BitVec -> bv -> bv -> Coq_events.regidx -> ((__
      Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
      coq_ExecResult) itree **)

  let exec_CSRRCI h csr uimm rd =
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.CSRRead csr)))
      (fun old_val ->
      match old_val with
      | Ok val0 ->
        let src =
          h.zero_extend
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))
            Coq_config.coq_XLEN uimm
        in
        let new_val =
          h.bv_and Coq_config.coq_XLEN val0 (h.bv_not Coq_config.coq_XLEN src)
        in
        ITree.bind
          (ITree.trigger
            (subevent
              (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
              (Coq_events.CSRWrite (csr, new_val))))
          (fun result ->
          match result with
          | Ok _ ->
            ITree.bind
              (ITree.trigger
                (subevent
                  (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                    coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                    (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                  (Coq_events.RegWrite (rd, val0))))
              (fun _ -> ret (Obj.magic coq_Monad_itree) Retire_Success)
          | Err e -> ret (Obj.magic coq_Monad_itree) e)
      | Err e -> ret (Obj.magic coq_Monad_itree) e)

  (** val exec_CSRTYPE :
      coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx ->
      csrtype_op_type -> ((__ Coq_events.coq_ProcessorE, __
      Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree **)

  let exec_CSRTYPE h csr rs1 rd = function
  | CSRRW -> exec_CSRRW h csr rs1 rd
  | CSRRS -> exec_CSRRS h csr rs1 rd
  | CSRRC -> exec_CSRRC h csr rs1 rd

  (** val exec_CSRITYPE :
      coq_BitVec -> bv -> bv -> Coq_events.regidx -> csritype_op_type -> ((__
      Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
      coq_ExecResult) itree **)

  let exec_CSRITYPE h csr uimm rd = function
  | CSRRWI -> exec_CSRRWI h csr uimm rd
  | CSRRSI -> exec_CSRRSI h csr uimm rd
  | CSRRCI -> exec_CSRRCI h csr uimm rd
 end
