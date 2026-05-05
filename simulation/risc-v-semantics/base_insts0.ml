open BinInt
open BinNat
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

type mtype_op_type =
| MUL
| MULH
| MULHSU
| MULHU
| DIV
| DIVU
| REM
| REMU

type mtypew_op_type =
| MULW
| DIVW
| DIVUW
| REMW
| REMUW

module MInst =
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

  (** val coq_DOUBLE_XLEN : Big_int_Z.big_int **)

  let coq_DOUBLE_XLEN =
    N.mul (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
      Coq_config.coq_XLEN

  (** val is_zero : coq_BitVec -> bv -> bool **)

  let is_zero h v =
    h.bv_equal Coq_config.coq_XLEN v
      (h.coq_Z_to_bv Coq_config.coq_XLEN Big_int_Z.zero_big_int)

  (** val is_signed_div_overflow : coq_BitVec -> bv -> bv -> bool **)

  let is_signed_div_overflow h dividend divisor =
    let min_int =
      h.coq_Z_to_bv Coq_config.coq_XLEN
        (Z.opp
          (Z.pow (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
            (Z.sub (Z.of_N Coq_config.coq_XLEN) Big_int_Z.unit_big_int)))
    in
    let minus_one =
      h.coq_Z_to_bv Coq_config.coq_XLEN (Big_int_Z.minus_big_int
        Big_int_Z.unit_big_int)
    in
    (&&) (h.bv_equal Coq_config.coq_XLEN dividend min_int)
      (h.bv_equal Coq_config.coq_XLEN divisor minus_one)

  (** val mulh_signed : coq_BitVec -> bv -> bv -> bv **)

  let mulh_signed h rs1_val rs2_val =
    let rs1_ext = h.sign_extend Coq_config.coq_XLEN coq_DOUBLE_XLEN rs1_val in
    let rs2_ext = h.sign_extend Coq_config.coq_XLEN coq_DOUBLE_XLEN rs2_val in
    let product = h.bv_mul coq_DOUBLE_XLEN rs1_ext rs2_ext in
    h.bv_extract coq_DOUBLE_XLEN Coq_config.coq_XLEN Coq_config.coq_XLEN
      product

  (** val mulhsu_signed_unsigned : coq_BitVec -> bv -> bv -> bv **)

  let mulhsu_signed_unsigned h rs1_val rs2_val =
    let rs1_ext = h.sign_extend Coq_config.coq_XLEN coq_DOUBLE_XLEN rs1_val in
    let rs2_ext = h.zero_extend Coq_config.coq_XLEN coq_DOUBLE_XLEN rs2_val in
    let product = h.bv_mul coq_DOUBLE_XLEN rs1_ext rs2_ext in
    h.bv_extract coq_DOUBLE_XLEN Coq_config.coq_XLEN Coq_config.coq_XLEN
      product

  (** val mulhu_unsigned : coq_BitVec -> bv -> bv -> bv **)

  let mulhu_unsigned h rs1_val rs2_val =
    let rs1_ext = h.zero_extend Coq_config.coq_XLEN coq_DOUBLE_XLEN rs1_val in
    let rs2_ext = h.zero_extend Coq_config.coq_XLEN coq_DOUBLE_XLEN rs2_val in
    let product = h.bv_mul coq_DOUBLE_XLEN rs1_ext rs2_ext in
    h.bv_extract coq_DOUBLE_XLEN Coq_config.coq_XLEN Coq_config.coq_XLEN
      product

  (** val exec_MTYPE :
      coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
      Coq_events.regidx -> mtype_op_type -> ((__ Coq_events.coq_ProcessorE,
      __ Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree **)

  let exec_MTYPE h rs1 rs2 rd op =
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
        let result =
          match op with
          | MUL -> h.bv_mul Coq_config.coq_XLEN x_rs1 x_rs2
          | MULH -> mulh_signed h x_rs1 x_rs2
          | MULHSU -> mulhsu_signed_unsigned h x_rs1 x_rs2
          | MULHU -> mulhu_unsigned h x_rs1 x_rs2
          | DIV ->
            if is_zero h x_rs2
            then h.coq_Z_to_bv Coq_config.coq_XLEN (Big_int_Z.minus_big_int
                   Big_int_Z.unit_big_int)
            else if is_signed_div_overflow h x_rs1 x_rs2
                 then x_rs1
                 else h.bv_quots Coq_config.coq_XLEN x_rs1 x_rs2
          | DIVU ->
            if is_zero h x_rs2
            then h.coq_Z_to_bv Coq_config.coq_XLEN (Big_int_Z.minus_big_int
                   Big_int_Z.unit_big_int)
            else h.bv_divu Coq_config.coq_XLEN x_rs1 x_rs2
          | REM ->
            if is_zero h x_rs2
            then x_rs1
            else if is_signed_div_overflow h x_rs1 x_rs2
                 then h.coq_Z_to_bv Coq_config.coq_XLEN Big_int_Z.zero_big_int
                 else h.bv_rems Coq_config.coq_XLEN x_rs1 x_rs2
          | REMU ->
            if is_zero h x_rs2
            then x_rs1
            else h.bv_modu Coq_config.coq_XLEN x_rs1 x_rs2
        in
        ITree.bind
          (ITree.trigger
            (subevent
              (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
              (Coq_events.RegWrite (rd, result))))
          (fun _ -> ret (Obj.magic coq_Monad_itree) Retire_Success)))

  (** val is_signed_div_overflow_32 : coq_BitVec -> bv -> bv -> bool **)

  let is_signed_div_overflow_32 h dividend divisor =
    let min_int_32 =
      h.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int)))))
        (Z.opp
          (Z.pow (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            Big_int_Z.unit_big_int))))))
    in
    let minus_one_32 =
      h.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int))))) (Big_int_Z.minus_big_int
        Big_int_Z.unit_big_int)
    in
    (&&)
      (h.bv_equal (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) dividend
        min_int_32)
      (h.bv_equal (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) divisor
        minus_one_32)

  (** val is_zero_32 : coq_BitVec -> bv -> bool **)

  let is_zero_32 h v =
    h.bv_equal (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) v
      (h.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int))))) Big_int_Z.zero_big_int)

  (** val exec_MTYPEW :
      coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
      Coq_events.regidx -> mtypew_op_type -> ((__ Coq_events.coq_ProcessorE,
      __ Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree **)

  let exec_MTYPEW h rs1 rs2 rd op =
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
        let result_32 =
          match op with
          | MULW ->
            h.bv_mul (Big_int_Z.mult_int_big_int 2
              (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
              (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
              Big_int_Z.unit_big_int))))) x_rs1_32 x_rs2_32
          | DIVW ->
            if is_zero_32 h x_rs2_32
            then h.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
                   (Big_int_Z.mult_int_big_int 2
                   (Big_int_Z.mult_int_big_int 2
                   (Big_int_Z.mult_int_big_int 2
                   (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
                   (Big_int_Z.minus_big_int Big_int_Z.unit_big_int)
            else if is_signed_div_overflow_32 h x_rs1_32 x_rs2_32
                 then x_rs1_32
                 else h.bv_quots (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        Big_int_Z.unit_big_int))))) x_rs1_32 x_rs2_32
          | DIVUW ->
            if is_zero_32 h x_rs2_32
            then h.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
                   (Big_int_Z.mult_int_big_int 2
                   (Big_int_Z.mult_int_big_int 2
                   (Big_int_Z.mult_int_big_int 2
                   (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
                   (Big_int_Z.minus_big_int Big_int_Z.unit_big_int)
            else h.bv_divu (Big_int_Z.mult_int_big_int 2
                   (Big_int_Z.mult_int_big_int 2
                   (Big_int_Z.mult_int_big_int 2
                   (Big_int_Z.mult_int_big_int 2
                   (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
                   x_rs1_32 x_rs2_32
          | REMW ->
            if is_zero_32 h x_rs2_32
            then x_rs1_32
            else if is_signed_div_overflow_32 h x_rs1_32 x_rs2_32
                 then h.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        Big_int_Z.unit_big_int))))) Big_int_Z.zero_big_int
                 else h.bv_rems (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        (Big_int_Z.mult_int_big_int 2
                        Big_int_Z.unit_big_int))))) x_rs1_32 x_rs2_32
          | REMUW ->
            if is_zero_32 h x_rs2_32
            then x_rs1_32
            else h.bv_modu (Big_int_Z.mult_int_big_int 2
                   (Big_int_Z.mult_int_big_int 2
                   (Big_int_Z.mult_int_big_int 2
                   (Big_int_Z.mult_int_big_int 2
                   (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
                   x_rs1_32 x_rs2_32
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
                Big_int_Z.unit_big_int))))) Coq_config.coq_XLEN result_32)))))
          (fun _ -> ret (Obj.magic coq_Monad_itree) Retire_Success)))
 end
