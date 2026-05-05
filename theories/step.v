From ITree Require Import
  ITree
  Events.State
  Basics.Monad
  Core.ITreeDefinition.

Require Import RiscVITree.arch.
Require Import RiscVITree.data.
Require Import RiscVITree.instruction.
Require Import RiscVITree.events.
Require Import RiscVITree.interpreter.

Require Import RiscVITree.rv_encdec.decoder.
From Stdlib Require Import ZArith.

Local Open Scope itree_scope.
Import ITreeNotations.

(** * Step Module

    This module implements the core instruction execution step,
    mimicking the behavior of Sail RISC-V's step semantics.

    The [run_hart_active] function performs a fetch-decode-execute
    cycle for a single instruction when the hart is in an active state.
*)
Module Step (Import a: config) (Import interpreter: Interpreter a).

  (** Use the same Events module as the instruction semantics to ensure type compatibility *)
  Module Import instr_mod := InstrIR a interpreter.
  Module Import events := instr_mod.base_inst.events.

  Definition regidx := stdpp.fin.fin num_regs.

  Section StepSec.
    Context `{BitVec}.

    (** Instantiate the instr type with our specific regidx *)
    Definition instr_t := instr regidx.

    (** * Step Result Type

        Represents the possible outcomes of attempting to execute one step.
        This mirrors a subset of the Sail [Step] union type.
    *)
    Variant StepResult : Type :=
    | Step_Fetch_Failure : bv XLEN -> StepResult  (* PC where fetch failed *)
    | Step_Execute : ExecResult -> StepResult.

    (** ** Fetch instruction from memory

        Fetch a 32-bit instruction word from memory and decode it.

        Parameters:
        - addr: Program counter (byte address)

        Returns:
        - ITree effect producing an option instr
        - None: Fetch failed (memory access failure or invalid instruction)
        - Some instr: Successfully fetched and decoded instruction

        This function:
        1. Issues an InstrFetch event to read a 32-bit instruction from absolute address
        2. Decodes the 32-bit instruction word using IS.decode
        3. Returns the decoded instruction or None on failure

        Note: Uses InstrFetch instead of MemRead to properly distinguish
        instruction fetches from data accesses, matching Sail RISC-V semantics.
    *)
    Definition fetch (addr : bv XLEN) : itree (ProcessorE +' VMemE) (option instr_t) :=
      result <- trigger (VMemInstrFetch addr);;
      match result with
      | Err _ => Ret None
      | Ok inst_word => Ret (decode (N.eqb XLEN 64%N) num_regs inst_word)
      end.

    (** ** Run hart in active state

        Fetch and execute the next instruction.
        Corresponds to Sail's [run_hart_active] function.

        Steps:
        1. Read the current PC
        2. Fetch instruction at PC using the fetch function (MemRead + decode)
        3. If fetch fails, return Step_Fetch_Failure
        4. If fetch succeeds:
           - Update nextPC (move to next instruction)
           - Execute the instruction using the execute function from Instruction module
           - Return the execution result

        Returns: An ITree effect producing a StepResult
    *)
    Definition run_hart_active : itree (ProcessorE +' VMemE) StepResult :=
      (* Read current PC *)
      pc <- trigger PCRead;;
      (* Fetch instruction at PC *)
      instr_opt <- fetch pc;;
      match instr_opt with
      | None =>
          (* Fetch failure - return error with PC *)
          Ret (Step_Fetch_Failure pc)
      | Some i =>
          (* Fetch succeeded - set nextPC and execute *)
          (* Standard instruction size is 4 bytes *)
          trigger (NextPCWrite (bv_add pc (Z_to_bv XLEN 4)));;
          (* Execute the decoded instruction *)
          result <- instr_mod.execute i;;
          Ret (Step_Execute result)
      end.

    (** ** Tick PC

        Commit the nextPC to PC.
        Corresponds to Sail's [tick_pc] function.

        This operation updates the PC register with the value from nextPC,
        effectively committing the PC update for the next instruction.
    *)
    Definition tick_pc : itree (ProcessorE +' VMemE) unit :=
      next_pc <- trigger NextPCRead;;
      trigger (PCWrite next_pc).

    (** ** Try to execute one step

        Main entry point for executing one instruction step.
        Simplified version of Sail's [try_step] function without hart states.

        In Sail, try_step returns a bool indicating whether the hart is waiting.
        We maintain this interface for consistency.

        Returns: An ITree effect producing a bool
        - [true] if the hart is waiting (never in our simplified version)
        - [false] if the hart is active (not waiting)

        Workflow (simplified from Sail):
        1. Call run_hart_active to fetch and execute
        2. Process the step result:
           - Step_Fetch_Failure: handle fetch exception
           - Step_Execute(Retire_Success): instruction completed successfully
           - (Future: handle traps, exceptions, etc.)
        3. If HART_ACTIVE (always in our simplified version):
           - Commit PC (tick_pc)
           - Increment minstret if instruction retired
           - Return false (not waiting)
    *)
    Definition try_step : itree (ProcessorE +' VMemE) bool :=
      (* Fetch and execute instruction *)
      step_val <- run_hart_active;;

      (* Process the result *)
      match step_val with
      | Step_Fetch_Failure pc =>
          (* Unrecoverable error: halt the hart *)
          Ret true

      | Step_Execute Retire_Success =>
          (* Instruction retired successfully *)
          (* Commit nextPC to PC (corresponds to Sail's tick_pc) *)
          tick_pc;;
          (* TODO: Increment minstret *)
          (* Hart is active, not waiting *)
          Ret false

      | Step_Execute Illegal_Instruction =>
          (* Unrecoverable error: halt the hart *)
          Ret true
      end.

    (** ** Execution loop

        Execute instructions in a loop for a given number of steps.
        Simplified version of Sail's [loop] function.

        In Sail, loop runs until htif_done flag is set. In our simplified
        version, we run for a fixed number of steps (fuel-based).

        Parameters:
        - [fuel]: Maximum number of steps to execute

        Returns: An ITree effect producing unit

        Workflow:
        1. Check if fuel is exhausted
        2. If fuel remains, call try_step
        3. If not waiting (always false in simplified version), recurse with fuel-1
        4. Continue until fuel is exhausted
    *)
    Fixpoint loop (fuel : nat) : itree (ProcessorE +' VMemE) unit :=
      match fuel with
      | O => Ret tt  (* Fuel exhausted *)
      | S fuel' =>
          (* Execute one step *)
          is_waiting <- try_step;;
          (* In Sail: if stepped (not waiting), increment step_no and continue *)
          (* In our simplified version, is_waiting is always false *)
          if is_waiting
          then Ret tt  (* Hart is waiting - stop (never happens in simplified version) *)
          else loop fuel'  (* Continue with remaining fuel *)
      end.

  End StepSec.
End Step.
