open Basics0
open CategoryOps
open Function
open ITreeDefinition
open RV32I
open RV64I
open Sum
open VMConfig

type __ = Obj.t

val combined_handler_rv32 :
  (__ RV32I_interp.Coq_events.coq_ProcessorE, __
  RV32I_interp.Coq_events.coq_VMemE, 'a1) sum1 ->
  (RV32I_interp.Coq_state_mod.state, (__, __) itree, 'a1) Monads.stateT

val combined_handler_rv64 :
  (__ RV64I_interp.Coq_events.coq_ProcessorE, __
  RV64I_interp.Coq_events.coq_VMemE, 'a1) sum1 ->
  (RV64I_interp.Coq_state_mod.state, (__, __) itree, 'a1) Monads.stateT
