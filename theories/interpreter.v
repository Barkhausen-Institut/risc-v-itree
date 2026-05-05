From ITree Require Import
  ITree
  Events.State
  Basics.Monad
  Basics.Category
  Core.ITreeDefinition.

From Stdlib Require Import ZArith.
Require Import stdpp.fin.

Local Open Scope itree_scope.
Local Open Scope Z_scope.

Require Import RiscVITree.arch.
Require Import RiscVITree.data.
Require Import RiscVITree.events.
Require Import RiscVITree.data.stdpp_impl.
From RiscVITree.vmem Require Import VMConfig.

Module Type Interpreter (Import a : config).

  Module Import events := Events a.

  Definition regidx : Type := reg_id num_regs.

  (** The state type for the interpreter *)
  Parameter state : Type.

  (** State transformer parameterized by event type *)
  Parameter stateT : (Type -> Type) -> Type -> Type.

  Parameter processor_event_handler : ProcessorE ~> stateT void1.

  (** Layered Memory Event Handlers:
      Level 1: VMemE - Simple virtual memory (vmem_read/vmem_write)
               Returns itree VMemAddrE for composition with level 2
      Level 2: VMemAddrE - Full virtual memory with translation
               Returns itree (PMemE paddr_width) for composition with physical memory *)
  Parameter vmem_event_handler : VMemE ~> stateT VMemAddrE.
  Parameter vmemaddr_event_handler : forall {mode : vm_mode} `{HC: VMConfig mode},
    VMemAddrE ~> stateT (PMemE paddr_width).

End Interpreter.

(** Interpreter for running RISC-V programs with a given handler

    Takes a handler as a parameter instead of hardcoding a specific handler.
    This allows the function to work with any event type and state type.

    Parameters:
    - handler: Event handler that converts events to state monad operations

    Returns: An ITree interpreter using the provided handler
*)
Definition run_risc_program {E S} (handler : E ~> Monads.stateT S (itree void1)) :=
  interp handler.

(** Extract result from a completed ITree

    Observes an ITree and extracts the result if it has finished executing.
    Returns None if the ITree is still computing or waiting for events.

    Parameters:
    - t: The ITree to extract the result from

    Returns:
    - Some r if the ITree has completed with result r
    - None if the ITree has not completed
*)
Definition get_result {R} (t : itree void1 R) : option R :=
  match observe t with
  | RetF r => Some r
  | _      => None
  end.

(** Execute an ITree with fuel using burn

    Runs an ITree for a specified number of computational steps (fuel).
    Uses the burn function to consume Tau nodes, then extracts the result.

    Parameters:
    - fuel: Maximum number of Tau nodes to consume
    - t: The ITree to execute

    Returns:
    - Some r if execution completes with result r
    - None if fuel runs out before completion
*)
Definition run_itree {R} (fuel : nat) (t : itree void1 R) : option R :=
  get_result $ burn fuel t.
