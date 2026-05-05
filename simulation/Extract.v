(** * RISC-V ITree Extraction to OCaml

    This module extracts the RISC-V ITree semantics to OCaml for
    running riscv-tests binaries.
*)

From Stdlib Require Import String List ZArith NArith.
From ITree Require Import ITree.

From RiscVITree Require Import arch.
From RiscVITree Require Import data.
From RiscVITree Require Import instruction.
From RiscVITree Require Import interpreter.
From RiscVITree Require Import arch.RV32I.
From RiscVITree Require Import arch.RV64I.
From RiscVITree.vmem Require Import VMConfig.

Require Import stdpp.bitvector.definitions.
From stdpp Require Import gmap.

(* Standard extraction libraries *)
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ExtrOcamlString.
From Stdlib Require Import ExtrOcamlNatInt.
(* Use big integers for arbitrary precision - supports 128-bit multiplication
   needed for RV64 mulh/mulhsu/mulhu instructions *)
From Stdlib Require Import ExtrOcamlZBigInt.

Extraction Language OCaml.
Extraction Blacklist String List Char.

(** Extract Z.of_nat - nat is int, Z is Big_int_Z.big_int *)
Extract Inlined Constant BinInt.Z.of_nat => "Big_int_Z.big_int_of_int".

(** Extract bitvector to Big_int_Z.big_int - same as Z extraction from ExtrOCamlZBigInt.
    This provides arbitrary precision arithmetic, supporting:
    - Full 64-bit values (INT64_MIN, etc.)
    - 128-bit multiplication for mulh/mulhsu/mulhu

    Note: We use Big_int_Z functions directly because the extracted BinInt.Z
    module shadows Zarith's Z module. The extracted Z module has different
    function names (coq_land vs logand, shiftl vs shift_left, etc.)
*)
(* The bv constructor BV : Z -> bv n becomes identity since both Z and bv are Big_int_Z.big_int *)
Extract Inductive definitions.bv => "Big_int_Z.big_int" ["(fun x -> x)"].
(* Z_to_bv must mask to n bits: z & ((1 << n) - 1)
   Uses extracted BinInt.Z functions: coq_land, pred, shiftl *)
Extract Constant definitions.Z_to_bv => "(fun n z -> Z.coq_land z (Z.pred (Z.shiftl Big_int_Z.unit_big_int n)))".
Extract Constant definitions.bv_unsigned => "(fun _ bv -> bv)".
Extract Constant definitions.bv_signed => "(fun _ bv -> bv)".

(* Import FP operations for custom extraction *)
Require Import RiscVITree.extensions.F.fp_ops.

(* Custom extraction for fcvt_s_l: signed 64-bit int to single-precision float.
   With Big_int_Z, we can handle the full 64-bit signed range.
   Note: Uses Obj.magic to match interface types (Obj.t) with implementation (Big_int_Z.big_int) *)
Extract Constant fp_ops.fcvt_s_l =>
  "(fun bV a _ ->
    let a_z : Big_int_Z.big_int = Obj.magic a in
    let i64 = Big_int_Z.int64_of_big_int a_z in
    let fval = Int64.to_float i64 in
    let bits = Int32.bits_of_float fval in
    mk_result bV (Obj.magic (Big_int_Z.big_int_of_int32 bits)))".

(* Custom extraction for fcvt_s_lu: unsigned 64-bit int to single-precision float.
   With Big_int_Z, we can properly handle unsigned values >= 2^63. *)
Extract Constant fp_ops.fcvt_s_lu =>
  "(fun bV a _ ->
    let a_z : Big_int_Z.big_int = Obj.magic a in
    let fval = Big_int_Z.float_of_big_int a_z in
    let bits = Int32.bits_of_float fval in
    mk_result bV (Obj.magic (Big_int_Z.big_int_of_int32 bits)))".

(* Custom extraction for fcvt_l_s: float to signed 64-bit int.
   With Big_int_Z, we can return the full 64-bit signed range including INT64_MIN.
   Uses Int64.of_float for conversion then to big_int. *)
Extract Constant fp_ops.fcvt_l_s =>
  "(fun _bV a _ ->
    let a_z : Big_int_Z.big_int = Obj.magic a in
    let fbits = Big_int_Z.int32_of_big_int a_z in
    let fval = Int32.float_of_bits fbits in
    let result =
      if Float.is_nan fval then Big_int_Z.big_int_of_int64 Int64.max_int
      else if fval >= 9223372036854775807.0 then Big_int_Z.big_int_of_int64 Int64.max_int
      else if fval <= -9223372036854775808.0 then Big_int_Z.big_int_of_int64 Int64.min_int
      else Big_int_Z.big_int_of_int64 (Int64.of_float fval)
    in
    (Obj.magic result, no_flags))".

(* Custom extraction for fcvt_lu_s: float to unsigned 64-bit int.
   With Big_int_Z, we can handle the full unsigned 64-bit range.
   For values >= 2^63, we need special handling since Int64 is signed. *)
Extract Constant fp_ops.fcvt_lu_s =>
  "(fun _bV a _ ->
    let a_z : Big_int_Z.big_int = Obj.magic a in
    let fbits = Big_int_Z.int32_of_big_int a_z in
    let fval = Int32.float_of_bits fbits in
    let max_uint64 = Z.pred (Z.shiftl Big_int_Z.unit_big_int (Big_int_Z.big_int_of_int 64)) in
    let result =
      if Float.is_nan fval || fval < 0.0 then Big_int_Z.zero_big_int
      else if fval >= 18446744073709551616.0 then max_uint64
      else if fval >= 9223372036854775808.0 then
        (* Value >= 2^63: subtract 2^63, convert, then add back *)
        let adjusted = fval -. 9223372036854775808.0 in
        let base = Big_int_Z.big_int_of_int64 (Int64.of_float adjusted) in
        Z.add base (Z.shiftl Big_int_Z.unit_big_int (Big_int_Z.big_int_of_int 63))
      else Big_int_Z.big_int_of_int64 (Int64.of_float fval)
    in
    (Obj.magic result, no_flags))".

(** Import modules for extraction - RV32I *)
Import RV32I_interp.state_mod.
Import RV32I_interp.events.
Import RV32I_interp.vec_interp.

(** Combined event handler for RV32I *)
Definition combined_handler_rv32 : (ProcessorE +' VMemE) ~> Monads.stateT state (itree void1) :=
  case_ RV32I_interp.processor_event_handler (@RV32I_interp.combined_vmem_handler Sv32 Sv32Config).

(** Combined event handler for RV64I *)
Definition combined_handler_rv64 : (RV64I_interp.events.ProcessorE +' RV64I_interp.events.VMemE) ~>
    Monads.stateT RV64I_interp.state_mod.state (itree void1) :=
  case_ RV64I_interp.processor_event_handler (@RV64I_interp.combined_vmem_handler Sv39 Sv39Config).

(** Set extraction output directory *)
Set Extraction Output Directory "simulation/risc-v-semantics".

(** Main extraction *)
Separate Extraction
  (* RV32I Execution *)
  RV32I_step.loop
  RV32I_step.try_step
  combined_handler_rv32
  (* RV64I Execution *)
  RV64I_step.loop
  RV64I_step.try_step
  combined_handler_rv64
  (* Common *)
  run_risc_program
  run_itree
  (* State *)
  initial_regs
  register.get_gp
  write_word
  (* Map operations *)
  gmap_fold
  map_to_list.
