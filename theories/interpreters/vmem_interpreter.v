(* ******************************************************************* *)
(*                                                                     *)
(*   vmem_interpreter.v                                                *)
(*   Virtual memory event handler for VMemAddrE                       *)
(*   Performs address translation and produces PMemE events           *)
(*                                                                     *)
(* ******************************************************************* *)

From ITree Require Import
     ITree
     Events.State
     Basics.Monad
     Core.ITreeDefinition
     Interp.Interp
     Interp.InterpFacts.

From Stdlib Require Import ZArith.

Local Open Scope Z_scope.
Local Open Scope itree_scope.
Import ITreeNotations.

Require Import RiscVITree.arch.
Require Import RiscVITree.data.
Require Import RiscVITree.data.stdpp_impl.
Require Import RiscVITree.register.
Require Import RiscVITree.register.base.
Require Import RiscVITree.events.
Require Import RiscVITree.interpreter.
Require Import RiscVITree.interpreters.vec_interpreter.

(* Virtual memory translation *)
From RiscVITree.vmem Require Import VMConfig Address PTE SATP PTEAccess Translation PageTableWalk.

(* Import Sv32 and Sv39 instances *)
From RiscVITree.vmem Require Import VMConfig.

Module VMem_Interpreter (Import a : config) <: Interpreter a.
  Import arch.

  (* Include Vec_Interpreter to share state_mod and events types *)
  Module Import vec_interp := Vec_Interpreter a.
  (* Re-export state_mod and events from vec_interp for convenience *)
  Module Import state_mod := vec_interp.state_mod.
  Module Import events := vec_interp.events.

  (** The state type for the interpreter *)
  Definition state := state_mod.state.

  (** State transformer parameterized by event type *)
  Definition stateT (E : Type -> Type) : Type -> Type :=
    Monads.stateT state (itree E).

  Definition regidx := arch.reg_id num_regs.

  Definition processor_event_handler := vec_interp.processor_event_handler.

  (** Canonical VM mode for this XLEN (Sv32 for RV32, Sv39 for RV64) *)
  Definition canonical_mode : vm_mode :=
    if (XLEN =? 32)%N then Sv32 else Sv39.

  (** Canonical VMConfig instance *)
  Definition canonical_vm_cfg : VMConfig canonical_mode :=
    if (XLEN =? 32)%N as b return (VMConfig (if b then Sv32 else Sv39))
    then Sv32Config
    else Sv39Config.

  (** Helper: Convert N privilege to Privilege type **)
  Definition N_to_privilege (n : N) : Privilege :=
    match n with
    | 0%N => User
    | 1%N => Supervisor
    | 3%N => Machine
    | _ => User  (* Default to User for invalid values *)
    end.

  (** Helper: Convert SATP bitvector from XLEN to satp_reg_size for the mode.
      Extract exactly the bits needed for the SATP register based on mode. **)
  Definition satp_bv_to_mode_size (mode : vm_mode) (satp_bv : bv XLEN) : bv (satp_reg_size mode) :=
    bv_extract 0 (satp_reg_size mode) satp_bv.

  (** Helper: Convert address bitvector from XLEN to vaddr_width for the mode.
      Extract exactly the bits needed for the virtual address based on mode. **)
  Definition addr_bv_to_vaddr_size (mode : vm_mode) (vm_cfg : VMConfig mode) (addr_bv : bv XLEN)
    : bv (@vaddr_width mode vm_cfg) :=
    bv_extract 0 (@vaddr_width mode vm_cfg) addr_bv.

  (** Virtual memory address event handler for VMemAddrE events.

      This handler interprets VMemAddrE events by:
      1. Extracting translation parameters from state
      2. Calling translate to get physical address (which produces PMemE events)
      3. Using the physical address to trigger PMemE read/write events
      4. Returning results with PMemE events uninterpreted (they bubble up)

      The return type is: state -> (state * result, itree PMemE)
      This means PMemE events are NOT interpreted here - they will be handled
      by a separate physical memory handler at a higher level.
   *)

  Definition vmemaddr_event_handler {mode : vm_mode} `{HC: VMConfig mode} :
    VMemAddrE ~> Monads.stateT state (itree (PMemE paddr_width)) :=
    fun _ e s =>
      match e with
      | VMemReadAddr vaddr offset width access aq rl res =>
          (* Step 1: Compute effective virtual address *)
          let eff_vaddr_bv := bv_add vaddr offset in

          (* Step 2: Extract translation parameters from state *)
          let priv := N_to_privilege (get_priv s) in
          let mxr := get_mxr s in
          let sum := get_sum s in
          let satp_bv := get_satp s in

          (* Step 3: Build SATP register and VirtAddr for the mode *)
          let satp := @Build_SATP _ mode HC (satp_bv_to_mode_size mode satp_bv) in
          let va := @Build_VirtAddr _ mode HC (addr_bv_to_vaddr_size mode HC eff_vaddr_bv) in

          (* Step 4: Perform translation (produces PMemE events) *)
          trans_result <- @translate _ mode HC va access priv satp mxr sum true;;

          (* Step 5: Handle translation result *)
          match trans_result with
          | inr trans_err =>
              (* Translation failed - return error *)
              Ret (s, Err Illegal_Instruction)

          | inl pa =>
              (* Translation succeeded - trigger PMemRead *)
              (* Extract paddr bits and convert to local paddr_width *)
              let pa_bv := bv_extract 0 paddr_width (paddr_bits pa) in

              (* Pass res to PMemRead - reservation handled at physical level *)
              data_result <- trigger (PMemRead paddr_width pa_bv width res);;

              (* Step 6: Convert result from width_to_bits width to XLEN *)
              match data_result with
              | Ok data =>
                  (* Zero-extend or sign-extend data to XLEN *)
                  let xlen_data := zero_extend XLEN data in
                  Ret (s, Ok xlen_data)
              | Err err =>
                  Ret (s, Err err)
              end
          end

      | VMemWriteAddr vaddr offset width data access aq rl res =>
          (* Step 1: Compute effective virtual address *)
          let eff_vaddr_bv := bv_add vaddr offset in

          (* Step 2: Extract translation parameters from state *)
          let priv := N_to_privilege (get_priv s) in
          let mxr := get_mxr s in
          let sum := get_sum s in
          let satp_bv := get_satp s in

          (* Step 3: Build SATP register and VirtAddr for the mode *)
          let satp := @Build_SATP _ mode HC (satp_bv_to_mode_size mode satp_bv) in
          let va := @Build_VirtAddr _ mode HC (addr_bv_to_vaddr_size mode HC eff_vaddr_bv) in

          (* Step 4: Perform translation (produces PMemE events) *)
          trans_result <- @translate _ mode HC va access priv satp mxr sum true;;

          (* Step 5: Handle translation result *)
          match trans_result with
          | inr trans_err =>
              (* Translation failed - return error *)
              Ret (s, Err Illegal_Instruction)

          | inl pa =>
              (* Extract paddr bits *)
              let pa_bv := bv_extract 0 paddr_width (paddr_bits pa) in

              (* Pass res to PMemWrite - reservation handled at physical level *)
              let data_bits := bv_extract 0 (width_to_bits width) data in
              write_result <- trigger (PMemWrite paddr_width pa_bv width data_bits res);;
              Ret (s, write_result)
          end

      | VMemAddrInstrFetch addr =>
          (* Step 1: Extract translation parameters from state *)
          let priv := N_to_privilege (get_priv s) in
          let mxr := get_mxr s in
          let sum := get_sum s in
          let satp_bv := get_satp s in

          (* Step 2: Build SATP register and VirtAddr for the mode *)
          let satp := @Build_SATP _ mode HC (satp_bv_to_mode_size mode satp_bv) in
          let va := @Build_VirtAddr _ mode HC (addr_bv_to_vaddr_size mode HC addr) in

          (* Step 3: Perform translation with Execute access type *)
          trans_result <- @translate _ mode HC va Execute priv satp mxr sum true;;

          (* Step 4: Handle translation result *)
          match trans_result with
          | inr trans_err =>
              (* Translation failed - return error *)
              Ret (s, Err Illegal_Instruction)

          | inl pa =>
              (* Translation succeeded - fetch instruction (Word = 32 bits, res=false) *)
              instr_result <- trigger (PMemRead paddr_width (paddr_bits pa) Word false);;

              Ret (s, instr_result)
          end
      end.

  (** Virtual memory event handler for VMemE events.

      This handler interprets VMemE events by:
      1. Triggering the corresponding VMemAddrE event with default atomic parameters
      2. VMemAddrE events will be handled by vmemaddr_event_handler

      Handler composition:
        VMemE ~> itree VMemAddrE     (add default atomic parameters)
        VMemAddrE ~> itree PMemE     (perform translation)
   *)

  Definition vmem_event_handler :
    VMemE ~> Monads.stateT state (itree VMemAddrE) :=
    fun _ e s =>
      match e with
      | VMemRead vaddr offset width res =>
          (* Pass res parameter through to VMemReadAddr *)
          result <- trigger (VMemReadAddr vaddr offset width Read false false res);;
          Ret (s, result)

      | VMemWrite vaddr offset width data res =>
          (* Pass res parameter through to VMemWriteAddr *)
          result <- trigger (VMemWriteAddr vaddr offset width data Write false false res);;
          Ret (s, result)

      | VMemInstrFetch addr =>
          (* Instruction fetch: directly trigger VMemAddrInstrFetch *)
          result <- trigger (VMemAddrInstrFetch addr);;
          Ret (s, result)
      end.

  (** Combined VMemE handler that composes all three layers:
      VMemE -> VMemAddrE -> PMemE -> void1

      This handler fully interprets VMemE events down to physical memory
      by composing:
      1. vmem_event_handler: VMemE ~> stateT VMemAddrE
      2. vmemaddr_event_handler: VMemAddrE ~> stateT PMemE
      3. pmem_event_handler: PMemE ~> stateT void1

      Usage: Use this with interp_state or run_risc_program to execute
      programs that use VMemE events.
   *)
  Definition combined_vmem_handler
    {mode : vm_mode} `{HC: VMConfig mode} :
    VMemE ~> Monads.stateT state (itree void1) :=
    fun T e s =>
      let t1 := vmem_event_handler T e s in
      let t2 := interp_state (@vmemaddr_event_handler mode HC) t1 s in
      let t3 := interp_state vec_interp.pmem_event_handler t2 s in
      (* t3 has type: itree void1 (state * (state * (state * T)))
         - outermost state: from pmem_event_handler (actual memory ops)
         - middle state: from vmemaddr_event_handler (translation)
         - innermost state: from vmem_event_handler
         We want the outermost state (s3) and the innermost result (r) *)
      ITree.map (fun '(s3, (_, (_, r))) => (s3, r)) t3.

End VMem_Interpreter.
