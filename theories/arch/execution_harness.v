(** execution_harness.v - Generic execution utilities for RISC-V test programs

    This module provides generic functions for running RISC-V test programs
    using ITrees. These functions are config-independent and work with any
    XLEN configuration (RV32I, RV64I, RV128I, etc.).
*)

From ITree Require Import
     ITree
     Events.State
     Basics.Monad
     Core.ITreeDefinition.

Require Import stdpp.bitvector.definitions.
From Stdlib Require Import ZArith.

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

(** Helper functions to convert Z to bitvector for immediate values

    These helpers simplify encoding of immediate values in RISC-V instructions.
    Common immediate sizes:
    - imm12: 12-bit immediates (I-type, S-type instructions)
    - imm13: 13-bit immediates (B-type instructions)
    - imm20: 20-bit immediates (U-type, J-type instructions)
    - imm6: 6-bit immediates (shift amounts for RV64I)
*)
Definition imm12 (z : Z) : definitions.bv 12 := definitions.Z_to_bv 12 z.
Definition imm13 (z : Z) : definitions.bv 13 := definitions.Z_to_bv 13 z.
Definition imm20 (z : Z) : definitions.bv 20 := definitions.Z_to_bv 20 z.
Definition imm6 (z : Z) : definitions.bv 6 := definitions.Z_to_bv 6 z.
