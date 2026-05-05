(** * Tactics for RISC-V ITree Application Proofs

    General-purpose tactics for symbolic execution of RISC-V interpreters.
    Used by multiple case studies (llvm_riscv, macro_fusion, etc.)
*)

From ITree Require Import
  ITree
  Basics.Monad
  Core.ITreeDefinition
  Eq.Eqit
  Interp.InterpFacts
  Events.State
  Events.StateFacts.

From RiscVITree Require Import arch.
From RiscVITree Require Import data.
From RiscVITree Require Import events.
From RiscVITree Require Import data.stdpp_impl.
From RiscVITree Require Import arch.RV32I.

Import RV32I_interp.state_mod.
Import RV32I_interp.events.

(** Tactic for symbolic execution of interp_state *)
Ltac interp_state_step :=
  repeat (
    first [
      rewrite interp_state_bind |
      rewrite interp_state_ret |
      rewrite interp_state_trigger |
      rewrite bind_bind |
      rewrite bind_ret_l
    ]
  ); try simpl.

(** Version without simpl - preserves vinsert structure for vlookup_insert *)
Ltac interp_state_step_nosimpl :=
  repeat (
    first [
      rewrite interp_state_bind |
      rewrite interp_state_ret |
      rewrite interp_state_trigger |
      rewrite bind_bind |
      rewrite bind_ret_l
    ]
  ).

(** More aggressive symbolic execution including handler unfolding *)
Ltac riscv_symb_exec :=
  repeat (
    first [
      rewrite interp_state_bind |
      rewrite interp_state_ret |
      rewrite interp_state_trigger |
      rewrite bind_bind |
      rewrite bind_ret_l |
      progress simpl |
      progress (unfold case_, Case_sum1, case_sum1)
    ]
  ).
