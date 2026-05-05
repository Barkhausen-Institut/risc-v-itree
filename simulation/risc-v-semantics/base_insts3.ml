open BinInt
open CategoryOps
open Fin
open Function
open ITreeDefinition
open Subevent
open Sum
open VMConfig
open Arch
open Csr_addrs
open Data
open Fp_ops

type __ = Obj.t
let __ = let rec f _ = Obj.repr f in Obj.repr f

type ftype_arith_op =
| FADD_S
| FSUB_S
| FMUL_S
| FDIV_S

type ftype_fma_op =
| FMADD_S
| FMSUB_S
| FNMADD_S
| FNMSUB_S

type ftype_sgnj_op =
| FSGNJ_S
| FSGNJN_S
| FSGNJX_S

type ftype_minmax_op =
| FMIN_S
| FMAX_S

type ftype_cmp_op =
| FEQ_S
| FLT_S
| FLE_S

type ftype_cvt_f2i_op =
| FCVT_W_S
| FCVT_WU_S

type ftype_cvt_f2i64_op =
| FCVT_L_S
| FCVT_LU_S

type ftype_cvt_i2f_op =
| FCVT_S_W
| FCVT_S_WU

type ftype_cvt_i642f_op =
| FCVT_S_L
| FCVT_S_LU

module FInst =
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

  (** val coq_CSR_FFLAGS_ADDR : coq_BitVec -> bv **)

  let coq_CSR_FFLAGS_ADDR h =
    h.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int))) coq_CSR_FFLAGS

  (** val coq_CSR_FRM_ADDR : coq_BitVec -> bv **)

  let coq_CSR_FRM_ADDR h =
    h.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int))) coq_CSR_FRM

  (** val rm_from_bits : coq_BitVec -> bv -> rounding_mode **)

  let rm_from_bits h rm_bits =
    let rm_z =
      h.bv_to_Z
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int) rm_bits
    in
    if Z.eqb rm_z Big_int_Z.zero_big_int
    then RNE
    else if Z.eqb rm_z Big_int_Z.unit_big_int
         then RTZ
         else if Z.eqb rm_z (Big_int_Z.mult_int_big_int 2
                   Big_int_Z.unit_big_int)
              then RDN
              else if Z.eqb rm_z
                        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                        Big_int_Z.unit_big_int)
                   then RUP
                   else if Z.eqb rm_z (Big_int_Z.mult_int_big_int 2
                             (Big_int_Z.mult_int_big_int 2
                             Big_int_Z.unit_big_int))
                        then RMM
                        else DYN

  (** val get_rounding_mode :
      coq_BitVec -> bv -> ((__ Coq_events.coq_ProcessorE, __
      Coq_events.coq_VMemE, __) sum1, rounding_mode) itree **)

  let get_rounding_mode h rm_bits =
    let rm = rm_from_bits h rm_bits in
    (match rm with
     | DYN ->
       ITree.bind
         (ITree.trigger
           (subevent
             (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
               coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
               (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
             (Coq_events.CSRRead (coq_CSR_FRM_ADDR h))))
         (fun frm_result ->
         match frm_result with
         | Ok frm_val ->
           lazy (Coq_go (RetF
             (rm_from_bits h
               (h.bv_extract Coq_config.coq_XLEN Big_int_Z.zero_big_int
                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                 Big_int_Z.unit_big_int) frm_val))))
         | Err _ -> lazy (Coq_go (RetF RNE)))
     | _ -> lazy (Coq_go (RetF rm)))

  (** val update_fflags :
      coq_BitVec -> fp_flags -> ((__ Coq_events.coq_ProcessorE, __
      Coq_events.coq_VMemE, __) sum1, unit) itree **)

  let update_fflags h flags =
    if (||) ((||) ((||) ((||) flags.nv flags.dz) flags.coq_of) flags.uf)
         flags.nx
    then ITree.bind
           (ITree.trigger
             (subevent
               (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                 coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                 (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
               (Coq_events.CSRRead (coq_CSR_FFLAGS_ADDR h))))
           (fun fflags_result ->
           match fflags_result with
           | Ok old_fflags ->
             let new_bits =
               h.coq_Z_to_bv Coq_config.coq_XLEN
                 (Z.coq_lor (h.bv_to_Z Coq_config.coq_XLEN old_fflags)
                   (Z.coq_lor
                     (if flags.nv
                      then (Big_int_Z.mult_int_big_int 2
                             (Big_int_Z.mult_int_big_int 2
                             (Big_int_Z.mult_int_big_int 2
                             (Big_int_Z.mult_int_big_int 2
                             Big_int_Z.unit_big_int))))
                      else Big_int_Z.zero_big_int)
                     (Z.coq_lor
                       (if flags.dz
                        then (Big_int_Z.mult_int_big_int 2
                               (Big_int_Z.mult_int_big_int 2
                               (Big_int_Z.mult_int_big_int 2
                               Big_int_Z.unit_big_int)))
                        else Big_int_Z.zero_big_int)
                       (Z.coq_lor
                         (if flags.coq_of
                          then (Big_int_Z.mult_int_big_int 2
                                 (Big_int_Z.mult_int_big_int 2
                                 Big_int_Z.unit_big_int))
                          else Big_int_Z.zero_big_int)
                         (Z.coq_lor
                           (if flags.uf
                            then (Big_int_Z.mult_int_big_int 2
                                   Big_int_Z.unit_big_int)
                            else Big_int_Z.zero_big_int)
                           (if flags.nx
                            then Big_int_Z.unit_big_int
                            else Big_int_Z.zero_big_int))))))
             in
             ITree.bind
               (ITree.trigger
                 (subevent
                   (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                     coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                     (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                   (Coq_events.CSRWrite ((coq_CSR_FFLAGS_ADDR h), new_bits))))
               (fun _ -> lazy (Coq_go (RetF ())))
           | Err _ -> lazy (Coq_go (RetF ())))
    else lazy (Coq_go (RetF ()))

  (** val exec_FLOAD :
      coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx -> ((__
      Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
      coq_ExecResult) itree **)

  let exec_FLOAD h imm rs1 fd =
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
            (Coq_events.VMemRead (vaddr, offset, Word, false))))
        (fun mem_result ->
        match mem_result with
        | Ok data ->
          ITree.bind
            (ITree.trigger
              (subevent
                (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                  coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                  (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                (Coq_events.FPRegWrite (fd,
                (h.bv_extract Coq_config.coq_XLEN Big_int_Z.zero_big_int
                  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                  (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
                  data)))))
            (fun _ -> lazy (Coq_go (RetF Retire_Success)))
        | Err e -> lazy (Coq_go (RetF e))))

  (** val exec_FSTORE :
      coq_BitVec -> bv -> Coq_events.regidx -> Coq_events.regidx -> ((__
      Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
      coq_ExecResult) itree **)

  let exec_FSTORE h imm rs1 fs2 =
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
            (Coq_events.FPRegRead fs2)))
        (fun data ->
        let offset =
          h.sign_extend (Big_int_Z.mult_int_big_int 2
            (Big_int_Z.mult_int_big_int 2
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            Big_int_Z.unit_big_int))) Coq_config.coq_XLEN imm
        in
        let data_xlen =
          h.zero_extend (Big_int_Z.mult_int_big_int 2
            (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
            (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
            Big_int_Z.unit_big_int))))) Coq_config.coq_XLEN data
        in
        ITree.bind
          (ITree.trigger
            (subevent
              (coq_ReSum_inr (Obj.magic __) (fun _ _ _ x x0 _ ->
                coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inr_sum1) __ __ __
                (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
              (Coq_events.VMemWrite (vaddr, offset, Word, data_xlen, false))))
          (fun mem_result ->
          match mem_result with
          | Ok _ -> lazy (Coq_go (RetF Retire_Success))
          | Err e -> lazy (Coq_go (RetF e)))))

  (** val exec_FARITH :
      coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
      Coq_events.regidx -> bv -> ftype_arith_op -> ((__
      Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
      coq_ExecResult) itree **)

  let exec_FARITH h fs1 fs2 fd rm_bits op =
    ITree.bind (get_rounding_mode h rm_bits) (fun rm ->
      ITree.bind
        (ITree.trigger
          (subevent
            (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
              coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
              (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
            (Coq_events.FPRegRead fs1)))
        (fun a ->
        ITree.bind
          (ITree.trigger
            (subevent
              (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
              (Coq_events.FPRegRead fs2)))
          (fun b ->
          let (result, flags) =
            match op with
            | FADD_S -> fadd_s h a b rm
            | FSUB_S -> fsub_s h a b rm
            | FMUL_S -> fmul_s h a b rm
            | FDIV_S -> fdiv_s h a b rm
          in
          ITree.bind
            (ITree.trigger
              (subevent
                (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                  coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                  (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                (Coq_events.FPRegWrite (fd, result))))
            (fun _ ->
            ITree.bind (update_fflags h flags) (fun _ -> lazy (Coq_go (RetF
              Retire_Success)))))))

  (** val exec_FSQRT :
      coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> bv -> ((__
      Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
      coq_ExecResult) itree **)

  let exec_FSQRT h fs1 fd rm_bits =
    ITree.bind (get_rounding_mode h rm_bits) (fun rm ->
      ITree.bind
        (ITree.trigger
          (subevent
            (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
              coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
              (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
            (Coq_events.FPRegRead fs1)))
        (fun a ->
        let (result, flags) = fsqrt_s h a rm in
        ITree.bind
          (ITree.trigger
            (subevent
              (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
              (Coq_events.FPRegWrite (fd, result))))
          (fun _ ->
          ITree.bind (update_fflags h flags) (fun _ -> lazy (Coq_go (RetF
            Retire_Success))))))

  (** val exec_FFMA :
      coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
      Coq_events.regidx -> Coq_events.regidx -> bv -> ftype_fma_op -> ((__
      Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
      coq_ExecResult) itree **)

  let exec_FFMA h fs1 fs2 fs3 fd rm_bits op =
    ITree.bind (get_rounding_mode h rm_bits) (fun rm ->
      ITree.bind
        (ITree.trigger
          (subevent
            (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
              coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
              (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
            (Coq_events.FPRegRead fs1)))
        (fun a ->
        ITree.bind
          (ITree.trigger
            (subevent
              (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
              (Coq_events.FPRegRead fs2)))
          (fun b ->
          ITree.bind
            (ITree.trigger
              (subevent
                (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                  coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                  (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                (Coq_events.FPRegRead fs3)))
            (fun c ->
            let (result, flags) =
              match op with
              | FMADD_S -> fmadd_s h a b c rm
              | FMSUB_S -> fmsub_s h a b c rm
              | FNMADD_S -> fnmadd_s h a b c rm
              | FNMSUB_S -> fnmsub_s h a b c rm
            in
            ITree.bind
              (ITree.trigger
                (subevent
                  (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                    coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                    (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                  (Coq_events.FPRegWrite (fd, result))))
              (fun _ ->
              ITree.bind (update_fflags h flags) (fun _ -> lazy (Coq_go (RetF
                Retire_Success))))))))

  (** val exec_FSGNJ :
      coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
      Coq_events.regidx -> ftype_sgnj_op -> ((__ Coq_events.coq_ProcessorE,
      __ Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree **)

  let exec_FSGNJ h fs1 fs2 fd op =
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.FPRegRead fs1)))
      (fun a ->
      ITree.bind
        (ITree.trigger
          (subevent
            (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
              coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
              (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
            (Coq_events.FPRegRead fs2)))
        (fun b ->
        let result =
          match op with
          | FSGNJ_S -> fsgnj_s h a b
          | FSGNJN_S -> fsgnjn_s h a b
          | FSGNJX_S -> fsgnjx_s h a b
        in
        ITree.bind
          (ITree.trigger
            (subevent
              (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
              (Coq_events.FPRegWrite (fd, result))))
          (fun _ -> lazy (Coq_go (RetF Retire_Success)))))

  (** val exec_FMINMAX :
      coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
      Coq_events.regidx -> ftype_minmax_op -> ((__ Coq_events.coq_ProcessorE,
      __ Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree **)

  let exec_FMINMAX h fs1 fs2 fd op =
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.FPRegRead fs1)))
      (fun a ->
      ITree.bind
        (ITree.trigger
          (subevent
            (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
              coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
              (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
            (Coq_events.FPRegRead fs2)))
        (fun b ->
        let (result, flags) =
          match op with
          | FMIN_S -> fmin_s h a b
          | FMAX_S -> fmax_s h a b
        in
        ITree.bind
          (ITree.trigger
            (subevent
              (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
              (Coq_events.FPRegWrite (fd, result))))
          (fun _ ->
          ITree.bind (update_fflags h flags) (fun _ -> lazy (Coq_go (RetF
            Retire_Success))))))

  (** val exec_FCMP :
      coq_BitVec -> Coq_events.regidx -> Coq_events.regidx ->
      Coq_events.regidx -> ftype_cmp_op -> ((__ Coq_events.coq_ProcessorE, __
      Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree **)

  let exec_FCMP h fs1 fs2 rd op =
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.FPRegRead fs1)))
      (fun a ->
      ITree.bind
        (ITree.trigger
          (subevent
            (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
              coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
              (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
            (Coq_events.FPRegRead fs2)))
        (fun b ->
        let (result, flags) =
          match op with
          | FEQ_S -> feq_s h a b
          | FLT_S -> flt_s h a b
          | FLE_S -> fle_s h a b
        in
        ITree.bind
          (ITree.trigger
            (subevent
              (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
              (Coq_events.RegWrite (rd,
              (h.zero_extend (Big_int_Z.mult_int_big_int 2
                (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                Big_int_Z.unit_big_int))))) Coq_config.coq_XLEN result)))))
          (fun _ ->
          ITree.bind (update_fflags h flags) (fun _ -> lazy (Coq_go (RetF
            Retire_Success))))))

  (** val exec_FCVT_F2I :
      coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> bv ->
      ftype_cvt_f2i_op -> ((__ Coq_events.coq_ProcessorE, __
      Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree **)

  let exec_FCVT_F2I h fs1 rd rm_bits op =
    ITree.bind (get_rounding_mode h rm_bits) (fun rm ->
      ITree.bind
        (ITree.trigger
          (subevent
            (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
              coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
              (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
            (Coq_events.FPRegRead fs1)))
        (fun a ->
        let (result, flags) =
          match op with
          | FCVT_W_S -> fcvt_w_s h a rm
          | FCVT_WU_S -> fcvt_wu_s h a rm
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
                Big_int_Z.unit_big_int))))) Coq_config.coq_XLEN result)))))
          (fun _ ->
          ITree.bind (update_fflags h flags) (fun _ -> lazy (Coq_go (RetF
            Retire_Success))))))

  (** val fcvt_i2f_compute :
      coq_BitVec -> bv -> rounding_mode -> ftype_cvt_i2f_op -> bv * fp_flags **)

  let fcvt_i2f_compute h a rm op =
    let a_32 =
      h.bv_extract Coq_config.coq_XLEN Big_int_Z.zero_big_int
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) a
    in
    (match op with
     | FCVT_S_W -> fcvt_s_w h a_32 rm
     | FCVT_S_WU -> fcvt_s_wu h a_32 rm)

  (** val exec_FCVT_I2F :
      coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> bv ->
      ftype_cvt_i2f_op -> ((__ Coq_events.coq_ProcessorE, __
      Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree **)

  let exec_FCVT_I2F h rs1 fd rm_bits op =
    ITree.bind (get_rounding_mode h rm_bits) (fun rm ->
      ITree.bind
        (ITree.trigger
          (subevent
            (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
              coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
              (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
            (Coq_events.RegRead rs1)))
        (fun a ->
        let (result, flags) = fcvt_i2f_compute h a rm op in
        ITree.bind
          (ITree.trigger
            (subevent
              (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
              (Coq_events.FPRegWrite (fd, result))))
          (fun _ ->
          ITree.bind (update_fflags h flags) (fun _ -> lazy (Coq_go (RetF
            Retire_Success))))))

  (** val exec_FCVT_F2I64 :
      coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> bv ->
      ftype_cvt_f2i64_op -> ((__ Coq_events.coq_ProcessorE, __
      Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree **)

  let exec_FCVT_F2I64 h fs1 rd rm_bits op =
    ITree.bind (get_rounding_mode h rm_bits) (fun rm ->
      ITree.bind
        (ITree.trigger
          (subevent
            (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
              coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
              (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
            (Coq_events.FPRegRead fs1)))
        (fun a ->
        let (result, flags) =
          match op with
          | FCVT_L_S -> fcvt_l_s h a rm
          | FCVT_LU_S -> fcvt_lu_s h a rm
        in
        ITree.bind
          (ITree.trigger
            (subevent
              (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
              (Coq_events.RegWrite (rd,
              (h.bv_extract (Big_int_Z.mult_int_big_int 2
                (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
                (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))))
                Big_int_Z.zero_big_int Coq_config.coq_XLEN result)))))
          (fun _ ->
          ITree.bind (update_fflags h flags) (fun _ -> lazy (Coq_go (RetF
            Retire_Success))))))

  (** val fcvt_i642f_compute :
      coq_BitVec -> bv -> rounding_mode -> ftype_cvt_i642f_op -> bv * fp_flags **)

  let fcvt_i642f_compute h a rm op =
    let a_64 =
      match op with
      | FCVT_S_L ->
        h.sign_extend Coq_config.coq_XLEN (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))) a
      | FCVT_S_LU ->
        h.zero_extend Coq_config.coq_XLEN (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))) a
    in
    (match op with
     | FCVT_S_L -> fcvt_s_l h a_64 rm
     | FCVT_S_LU -> fcvt_s_lu h a_64 rm)

  (** val exec_FCVT_I642F :
      coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> bv ->
      ftype_cvt_i642f_op -> ((__ Coq_events.coq_ProcessorE, __
      Coq_events.coq_VMemE, __) sum1, coq_ExecResult) itree **)

  let exec_FCVT_I642F h rs1 fd rm_bits op =
    ITree.bind (get_rounding_mode h rm_bits) (fun rm ->
      ITree.bind
        (ITree.trigger
          (subevent
            (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
              coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
              (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
            (Coq_events.RegRead rs1)))
        (fun a ->
        let (result, flags) = fcvt_i642f_compute h a rm op in
        ITree.bind
          (ITree.trigger
            (subevent
              (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
              (Coq_events.FPRegWrite (fd, result))))
          (fun _ ->
          ITree.bind (update_fflags h flags) (fun _ -> lazy (Coq_go (RetF
            Retire_Success))))))

  (** val exec_FMV_X_W :
      coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> ((__
      Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
      coq_ExecResult) itree **)

  let exec_FMV_X_W h fs1 rd =
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.FPRegRead fs1)))
      (fun a ->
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
              Big_int_Z.unit_big_int))))) Coq_config.coq_XLEN a)))))
        (fun _ -> lazy (Coq_go (RetF Retire_Success))))

  (** val exec_FMV_W_X :
      coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> ((__
      Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
      coq_ExecResult) itree **)

  let exec_FMV_W_X h rs1 fd =
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.RegRead rs1)))
      (fun a ->
      ITree.bind
        (ITree.trigger
          (subevent
            (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
              coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
              (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
            (Coq_events.FPRegWrite (fd,
            (h.bv_extract Coq_config.coq_XLEN Big_int_Z.zero_big_int
              (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
              (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
              (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) a)))))
        (fun _ -> lazy (Coq_go (RetF Retire_Success))))

  (** val exec_FCLASS :
      coq_BitVec -> Coq_events.regidx -> Coq_events.regidx -> ((__
      Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE, __) sum1,
      coq_ExecResult) itree **)

  let exec_FCLASS h fs1 rd =
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.FPRegRead fs1)))
      (fun a ->
      let result = fclass_s h a in
      ITree.bind
        (ITree.trigger
          (subevent
            (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
              coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
              (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
            (Coq_events.RegWrite (rd,
            (h.zero_extend (Big_int_Z.mult_int_big_int 2
              (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
              (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
              Big_int_Z.unit_big_int))))) Coq_config.coq_XLEN result)))))
        (fun _ -> lazy (Coq_go (RetF Retire_Success))))
 end
