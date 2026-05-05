open Basics0
open CategoryOps
open Function
open ITreeDefinition
open RV32I
open RV64I
open Sum
open VMConfig

type __ = Obj.t
let __ = let rec f _ = Obj.repr f in Obj.repr f

(** val combined_handler_rv32 :
    (__ RV32I_interp.Coq_events.coq_ProcessorE, __
    RV32I_interp.Coq_events.coq_VMemE, 'a1) sum1 ->
    (RV32I_interp.Coq_state_mod.state, (__, __) itree, 'a1) Monads.stateT **)

let combined_handler_rv32 x x0 =
  case_ (Obj.magic __) (Obj.magic (fun _ _ _ x1 x2 _ -> coq_Case_sum1 x1 x2))
    __ __ __ (Obj.magic (fun _ -> RV32I_interp.processor_event_handler))
    (Obj.magic (fun _ ->
      RV32I_interp.combined_vmem_handler Sv32 coq_Sv32Config))
    __ x x0

(** val combined_handler_rv64 :
    (__ RV64I_interp.Coq_events.coq_ProcessorE, __
    RV64I_interp.Coq_events.coq_VMemE, 'a1) sum1 ->
    (RV64I_interp.Coq_state_mod.state, (__, __) itree, 'a1) Monads.stateT **)

let combined_handler_rv64 x x0 =
  case_ (Obj.magic __) (Obj.magic (fun _ _ _ x1 x2 _ -> coq_Case_sum1 x1 x2))
    __ __ __ (Obj.magic (fun _ -> RV64I_interp.processor_event_handler))
    (Obj.magic (fun _ ->
      RV64I_interp.combined_vmem_handler Sv39 coq_Sv39Config))
    __ x x0
