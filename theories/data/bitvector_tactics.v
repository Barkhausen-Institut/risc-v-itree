(* ******************************************************************* *)
(*                                                                     *)
(*   bitvector_tactics.v                                               *)
(*   Tactics and automation for bitvector operations                  *)
(*   Shared utilities for working with stdpp bitvectors               *)
(*                                                                     *)
(* ******************************************************************* *)

From RiscVITree.data Require Import stdpp_impl.
From stdpp Require Import bitvector.
Require stdpp.bitvector.definitions.

(* ================================================================== *)
(** * Bitvector Extraction Simplification *)
(* ================================================================== *)

(** Tactic to simplify bitvector extraction chains.

    This tactic repeatedly applies lemmas to simplify nested
    bv_extract operations on bv_concat results. It handles:
    - bv_extract_concat_snd: extracting from the lower part
    - bv_extract_concat_fst: extracting from the upper part
    - extract_exact: extracting the full bitvector

    The tactic automatically solves arithmetic side conditions
    using the lia tactic.

    Example usage:
      rewrite some_def.
      simplify_bv_extract.
      reflexivity.
*)
Ltac simplify_bv_extract :=
  repeat (rewrite bv_extract_concat_snd; [| lia..] ||
          rewrite bv_extract_concat_fst; [| lia..] ||
          rewrite extract_exact).

(* Future tactics can be added here, such as:
   - simplify_bv_concat: simplify bitvector concatenation
   - solve_bv_eq: automation for bitvector equality
   - solve_bv_arithmetic: automation for bitvector arithmetic
*)
