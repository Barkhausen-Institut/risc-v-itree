open BinNat
open CategoryOps
open Fin
open Function
open ITreeDefinition
open Subevent
open Sum
open VMConfig
open Arch
open Base_insts1
open Base_insts3
open Base_insts
open Base_insts0
open Base_insts2
open Data
open Decoder
open Fp_ops
open Instruction

type __ = Obj.t
let __ = let rec f _ = Obj.repr f in Obj.repr f

module Step =
 functor (Coq_a:Coq_config) ->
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
  module Coq_instr_mod = InstrIR(Coq_a)(Coq_interpreter)

  module Coq_events = Coq_instr_mod.Coq_base_inst.Coq_events

  type regidx = t

  type instr_t = regidx instr

  type coq_StepResult =
  | Step_Fetch_Failure of bv
  | Step_Execute of coq_ExecResult

  (** val fetch :
      coq_BitVec -> bv -> ((__ Coq_events.coq_ProcessorE, __
      Coq_events.coq_VMemE, __) sum1, instr_t option) itree **)

  let fetch h addr =
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inr (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inr_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.VMemInstrFetch addr)))
      (fun result ->
      match result with
      | Ok inst_word ->
        lazy (Coq_go (RetF
          (decode h
            (N.eqb Coq_a.coq_XLEN (Big_int_Z.mult_int_big_int 2
              (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
              (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
              (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))))
            Coq_a.num_regs inst_word)))
      | Err _ -> lazy (Coq_go (RetF None)))

  (** val run_hart_active :
      coq_BitVec -> ((__ Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE,
      __) sum1, coq_StepResult) itree **)

  let run_hart_active h =
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          Coq_events.PCRead))
      (fun pc ->
      ITree.bind (fetch h pc) (fun instr_opt ->
        match instr_opt with
        | Some i ->
          ITree.bind
            (ITree.trigger
              (subevent
                (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
                  coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
                  (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
                (Coq_events.NextPCWrite
                (h.bv_add Coq_a.coq_XLEN pc
                  (h.coq_Z_to_bv Coq_a.coq_XLEN (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))))
            (fun _ ->
            ITree.bind (Coq_instr_mod.execute h i) (fun result ->
              lazy (Coq_go (RetF (Step_Execute result)))))
        | None -> lazy (Coq_go (RetF (Step_Fetch_Failure pc)))))

  (** val tick_pc :
      coq_BitVec -> ((__ Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE,
      __) sum1, unit) itree **)

  let tick_pc _ =
    ITree.bind
      (ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          Coq_events.NextPCRead))
      (fun next_pc ->
      ITree.trigger
        (subevent
          (coq_ReSum_inl (Obj.magic __) (fun _ _ _ x x0 _ ->
            coq_Cat_IFun x x0) (fun _ _ _ -> coq_Inl_sum1) __ __ __
            (coq_ReSum_id (fun _ _ -> coq_Id_IFun) __))
          (Coq_events.PCWrite next_pc)))

  (** val try_step :
      coq_BitVec -> ((__ Coq_events.coq_ProcessorE, __ Coq_events.coq_VMemE,
      __) sum1, bool) itree **)

  let try_step h =
    ITree.bind (run_hart_active h) (fun step_val ->
      match step_val with
      | Step_Fetch_Failure _ -> lazy (Coq_go (RetF true))
      | Step_Execute e ->
        (match e with
         | Retire_Success ->
           ITree.bind (tick_pc h) (fun _ -> lazy (Coq_go (RetF false)))
         | Illegal_Instruction -> lazy (Coq_go (RetF true))))

  (** val loop :
      coq_BitVec -> int -> ((__ Coq_events.coq_ProcessorE, __
      Coq_events.coq_VMemE, __) sum1, unit) itree **)

  let rec loop h fuel =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> lazy (Coq_go (RetF ())))
      (fun fuel' ->
      ITree.bind (try_step h) (fun is_waiting ->
        if is_waiting then lazy (Coq_go (RetF ())) else loop h fuel'))
      fuel
 end
