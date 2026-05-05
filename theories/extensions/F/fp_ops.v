(** Floating-Point Operations for RISC-V F Extension

    This module provides IEEE 754 single-precision floating-point operations
    using the Flocq library, with the BitVec typeclass as the interface.

    The operations follow RISC-V F extension semantics.
*)

From Flocq Require Import IEEE754.BinarySingleNaN.
From Flocq Require Import IEEE754.Binary IEEE754.Bits.
From Flocq Require Import Core.Raux Core.Zaux Core.Generic_fmt.
From Stdlib Require Import Reals.

From RiscVITree Require Import data.

From Stdlib Require Import ZArith.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.

Local Open Scope Z_scope.

(** * IEEE 754 Single Precision Parameters *)

(** Precision (mantissa bits + 1 for implicit bit) *)
Definition prec : Z := 24.

(** Maximum exponent *)
Definition emax : Z := 128.

(** Proof that prec > 0 *)
Lemma prec_gt_0 : (0 < prec)%Z.
Proof. unfold prec. lia. Qed.

(** Proof that prec < emax *)
Lemma prec_lt_emax : (prec < emax)%Z.
Proof. unfold prec, emax. lia. Qed.

(** The binary32 type from Flocq - use the predefined type *)
Definition float32 := binary32.

(** * NaN Handling for Binary Operations *)

(** Canonical quiet NaN payload for float32: bit 22 set (0x400000) *)
Definition canonical_nan_pl : positive := 4194304%positive.  (* 2^22 *)

(** Proof that canonical_nan_pl is a valid NaN payload *)
Lemma canonical_nan_pl_valid : nan_pl prec canonical_nan_pl = true.
Proof. reflexivity. Qed.

(** The canonical quiet NaN for float32 *)
Definition canonical_nan : float32 :=
  B754_nan prec emax false canonical_nan_pl canonical_nan_pl_valid.

(** Proof that canonical_nan is indeed a NaN *)
Lemma canonical_nan_is_nan : is_nan prec emax canonical_nan = true.
Proof. reflexivity. Qed.

(** Canonical NaN as a sigma type (required by Binary operations) *)
Definition canonical_nan_sig : {x : float32 | is_nan prec emax x = true} :=
  exist _ canonical_nan canonical_nan_is_nan.

(** NaN handler for binary operations (2 args): always returns canonical NaN *)
Definition nan_handler (x y : float32) : {z : float32 | is_nan prec emax z = true} :=
  canonical_nan_sig.

(** NaN handler for unary operations (1 arg): for Bsqrt *)
Definition nan_handler_unary (x : float32) : {z : float32 | is_nan prec emax z = true} :=
  canonical_nan_sig.

(** NaN handler for ternary operations (3 args): for Bfma *)
Definition nan_handler_ternary (x y z : float32) : {w : float32 | is_nan prec emax w = true} :=
  canonical_nan_sig.

(** * Rounding Modes *)

(** RISC-V floating-point rounding modes (frm field encoding) *)
Inductive rounding_mode : Type :=
| RNE   (* 000: Round to Nearest, ties to Even *)
| RTZ   (* 001: Round towards Zero *)
| RDN   (* 010: Round Down (towards -∞) *)
| RUP   (* 011: Round Up (towards +∞) *)
| RMM   (* 100: Round to Nearest, ties to Max Magnitude *)
| DYN.  (* 111: Dynamic rounding mode (use frm CSR) *)


(** Convert RISC-V rounding mode to Flocq mode *)
Definition rm_to_flocq (rm : rounding_mode) : mode :=
  match rm with
  | RNE => mode_NE
  | RTZ => mode_ZR
  | RDN => mode_DN
  | RUP => mode_UP
  | RMM => mode_NA  (* Flocq's mode_NA = round to nearest, ties away from zero *)
  | DYN => mode_NE  (* Default to RNE for dynamic; actual mode from CSR *)
  end.

(** Convert finite float32 to integer using specified rounding mode.
    Uses efficient binary operations (Btrunc, binary_normalize, Bminus, Bcompare)
    instead of real number operations for vm_compute efficiency.

    Strategy:
    1. Btrunc gives truncation toward zero (RTZ mode)
    2. For other modes, detect if there's a fractional part and adjust accordingly
    3. For RNE/RMM, also detect if |frac| >= 0.5 to determine rounding direction
*)

(** 0.5 as IEEE 754 single-precision float (bit pattern 0x3F000000) *)
Definition half_float : float32 := b32_of_bits 0x3F000000.

(** NaN handler for absolute value operation *)
Definition nan_handler_abs (x : float32) : {z : float32 | is_nan prec emax z = true} :=
  canonical_nan_sig.

(** Check if float has a fractional part by round-tripping through integer *)
Definition has_frac (f : float32) (z : Z) : bool :=
  let z_f := binary_normalize prec emax prec_gt_0 prec_lt_emax mode_NE z 0 false in
  negb (Z.eqb (bits_of_b32 f) (bits_of_b32 z_f)).

(** Get sign of float: true if negative *)
Definition get_sign (f : float32) : bool :=
  match f with
  | B754_zero _ _ s => s
  | B754_infinity _ _ s => s
  | B754_nan _ _ s _ _ => s
  | B754_finite _ _ s _ _ _ => s
  end.

Definition float32_to_int (f : float32) (rm : rounding_mode) : Z :=
  let z := Btrunc prec emax f in
  let is_neg := get_sign f in
  match rm with
  | RTZ => z
  | RDN =>
      (* Floor: trunc - 1 if negative with fractional part *)
      if has_frac f z && is_neg then (z - 1)%Z else z
  | RUP =>
      (* Ceiling: trunc + 1 if positive with fractional part *)
      if has_frac f z && negb is_neg then (z + 1)%Z else z
  | RNE | RMM | DYN =>
      if negb (has_frac f z) then z
      else
        (* Compute |frac| = |f| - |z_as_float| *)
        let z_f := binary_normalize prec emax prec_gt_0 prec_lt_emax mode_NE z 0 false in
        let abs_f := Babs prec emax nan_handler_abs f in
        let abs_z_f := Babs prec emax nan_handler_abs z_f in
        let frac := Bminus prec emax prec_gt_0 prec_lt_emax nan_handler mode_NE abs_f abs_z_f in
        match Bcompare prec emax frac half_float with
        | Some Lt => z  (* |frac| < 0.5: stay at z *)
        | Some Gt =>
            (* |frac| > 0.5: round away from zero *)
            if is_neg then (z - 1)%Z else (z + 1)%Z
        | Some Eq =>
            (* |frac| = 0.5: RNE ties to even, RMM ties away from zero *)
            match rm with
            | RMM => if is_neg then (z - 1)%Z else (z + 1)%Z
            | _ => (* RNE, DYN: ties to even *)
                if Z.even z then z
                else if is_neg then (z - 1)%Z else (z + 1)%Z
            end
        | None => z
        end
  end.

(** * Floating-Point Exception Flags *)

(** RISC-V fflags bits *)
Record fp_flags := {
  nv : bool;  (* Invalid operation *)
  dz : bool;  (* Divide by zero *)
  of : bool;  (* Overflow *)
  uf : bool;  (* Underflow *)
  nx : bool   (* Inexact *)
}.

Definition no_flags : fp_flags :=
  {| nv := false; dz := false; of := false; uf := false; nx := false |}.

(** Combine two flag sets (OR) *)
Definition merge_flags (f1 f2 : fp_flags) : fp_flags :=
  {| nv := f1.(nv) || f2.(nv);
     dz := f1.(dz) || f2.(dz);
     of := f1.(of) || f2.(of);
     uf := f1.(uf) || f2.(uf);
     nx := f1.(nx) || f2.(nx) |}.

Section FPOps.
  (** All operations are parameterized by a BitVec instance *)
  Context `{BV : BitVec}.

  (** * Conversion between bv 32 and Flocq binary_float *)

  (** Convert bv 32 bits to Flocq float32 *)
  Definition bv_to_float32 (b : bv 32) : float32 :=
    let z := bv_to_Z b in
    b32_of_bits z.

  (** Convert Flocq float32 to bv 32 bits *)
  Definition float32_to_bv (f : float32) : bv 32 :=
    let z := bits_of_b32 f in
    Z_to_bv 32 z.

  (** * Result Types *)

  (** Result type: value with exception flags *)
  Definition fp_result := (bv 32 * fp_flags)%type.

  (** Helper to create result with no flags *)
  Definition mk_result (b : bv 32) : fp_result := (b, no_flags).

  (** * Classification *)

  (** Classify float for FCLASS.S instruction
      Returns a 10-bit mask with exactly one bit set:
      bit 0: negative infinity
      bit 1: negative normal
      bit 2: negative subnormal
      bit 3: negative zero
      bit 4: positive zero
      bit 5: positive subnormal
      bit 6: positive normal
      bit 7: positive infinity
      bit 8: signaling NaN
      bit 9: quiet NaN

      We check the IEEE 754 bit pattern directly to correctly classify subnormals,
      since Flocq's internal representation normalizes the mantissa.
   *)

  Definition fclass_s (a : bv 32) : bv 32 :=
    let z := bv_to_Z a in
    let sign := Z.testbit z 31 in
    let exp := Z.land (Z.shiftr z 23) 0xFF in  (* exponent field: bits 30:23 *)
    let mant := Z.land z 0x7FFFFF in           (* mantissa field: bits 22:0 *)
    let result :=
      if Z.eqb exp 0xFF then
        (* exponent all 1s: infinity or NaN *)
        if Z.eqb mant 0 then
          (* infinity *)
          if sign then 1 else 128
        else
          (* NaN: bit 22 of mantissa distinguishes qNaN (1) from sNaN (0) *)
          if Z.testbit mant 22 then 512 else 256
      else if Z.eqb exp 0 then
        (* exponent all 0s: zero or subnormal *)
        if Z.eqb mant 0 then
          (* zero *)
          if sign then 8 else 16
        else
          (* subnormal *)
          if sign then 4 else 32
      else
        (* normal number *)
        if sign then 2 else 64
    in
    Z_to_bv 32 result.

  (** * Float Classification Helpers *)

  (** Helper: check if float is NaN *)
  Definition is_nan_f32 (f : float32) : bool := is_nan prec emax f.

  (** Helper: check if float is a signaling NaN (bit 22 of payload = 0) *)
  Definition is_snan_f32 (f : float32) : bool :=
    match f with
    | B754_nan _ _ _ pl _ => negb (Pos.testbit pl 22)
    | _ => false
    end.

  (** Helper: check if float is infinity *)
  Definition is_inf_f32 (f : float32) : bool :=
    match f with
    | B754_infinity _ _ _ => true
    | _ => false
    end.

  (** Helper: check if float is zero *)
  Definition is_zero_f32 (f : float32) : bool :=
    match f with
    | B754_zero _ _ _ => true
    | _ => false
    end.

  (** Helper: check if float is subnormal
      Check the IEEE bit pattern: exponent field = 0 and mantissa != 0 *)
  Definition is_subnormal_f32 (f : float32) : bool :=
    let z := bits_of_b32 f in
    let exp := Z.land (Z.shiftr z 23) 0xFF in
    let mant := Z.land z 0x7FFFFF in
    Z.eqb exp 0 && negb (Z.eqb mant 0).

  (** Helper: get sign of float (true = negative) *)
  Definition is_negative_f32 (f : float32) : bool :=
    match f with
    | B754_zero _ _ s => s
    | B754_infinity _ _ s => s
    | B754_nan _ _ s _ _ => s
    | B754_finite _ _ s _ _ _ => s
    end.

  (** * Inexact Detection Helpers *)

  (** Check if two float32 values have identical bit patterns *)
  Definition float32_beq (f1 f2 : float32) : bool :=
    Z.eqb (bits_of_b32 f1) (bits_of_b32 f2).

  (** Check if addition/subtraction was exact using bit-level analysis.
      Based on Berkeley SoftFloat approach: check if any bits are lost during
      mantissa alignment or final rounding.

      For add/sub to be exact:
      1. No bits should be lost when aligning mantissas (shifting smaller exponent)
      2. The result significand should fit exactly in 24 bits

      We check the IEEE bit patterns directly for accurate detection.
  *)

  (** Extract IEEE 754 components from bit pattern *)
  Definition ieee_sign (z : Z) : bool := Z.testbit z 31.
  Definition ieee_exp (z : Z) : Z := Z.land (Z.shiftr z 23) 0xFF.
  Definition ieee_mant (z : Z) : Z := Z.land z 0x7FFFFF.

  (** Get mantissa with implicit bit for normal numbers (24 bits total) *)
  Definition ieee_full_mant (z : Z) : Z :=
    let exp := ieee_exp z in
    let mant := ieee_mant z in
    if Z.eqb exp 0 then mant (* subnormal: no implicit bit *)
    else Z.lor mant 0x800000. (* normal: add implicit 1 bit = 2^23 *)

  (** Get effective exponent (unbiased, accounting for subnormals) *)
  Definition ieee_eff_exp (z : Z) : Z :=
    let exp := ieee_exp z in
    if Z.eqb exp 0 then (-126)%Z (* subnormal exponent *)
    else (exp - 127)%Z. (* normal exponent, remove bias *)

  (** Check if operation is exact by examining bit loss during alignment.
      This follows the SoftFloat approach: if any bits are shifted out during
      mantissa alignment, or if the result requires rounding, the operation is inexact. *)
  Definition is_addsub_exact_bits (a b : bv 32) : bool :=
    let za := bv_to_Z a in
    let zb := bv_to_Z b in
    let ea := ieee_exp za in
    let eb := ieee_exp zb in
    let ma := ieee_mant za in
    let mb := ieee_mant zb in
    (* Handle special cases via bit patterns *)
    (* Zero: exp=0, mant=0 *)
    if (Z.eqb ea 0 && Z.eqb ma 0) then true (* a is zero *)
    else if (Z.eqb eb 0 && Z.eqb mb 0) then true (* b is zero *)
    (* Inf/NaN: exp=0xFF *)
    else if Z.eqb ea 0xFF then false
    else if Z.eqb eb 0xFF then false
    else
      (* Both are finite non-zero *)
      let full_ma := ieee_full_mant za in
      let full_mb := ieee_full_mant zb in
      let eff_ea := ieee_eff_exp za in
      let eff_eb := ieee_eff_exp zb in
      let exp_diff := (eff_ea - eff_eb)%Z in
      let abs_diff := Z.abs exp_diff in
      (* If exponent difference >= 25, smaller number is completely shifted out *)
      (* (24 mantissa bits + 1 guard bit) *)
      if Z.geb abs_diff 25 then false
      else if Z.eqb abs_diff 0 then
        (* Same exponent: no alignment needed, check if result fits *)
        (* For same-sign add, sum might be 25 bits; for diff-sign sub, always fits *)
        let sa := ieee_sign za in
        let sb := ieee_sign zb in
        if Bool.eqb sa sb then
          (* Same sign: magnitude addition *)
          let sum := (full_ma + full_mb)%Z in
          (* If sum >= 2^24, need to shift right 1 bit, check if LSB is 0 *)
          if Z.geb sum (Z.shiftl 1 24) then
            Z.eqb (Z.land sum 1) 0
          else true
        else
          (* Different sign: magnitude subtraction, always exact *)
          true
      else
        (* Different exponents: check bits shifted out during alignment *)
        let shift := abs_diff in
        let mask := Z.sub (Z.shiftl 1 shift) 1 in
        if Z.geb exp_diff 0 then
          (* ea > eb: shift mb right *)
          let bits_lost := Z.land full_mb mask in
          if negb (Z.eqb bits_lost 0) then false (* bits shifted out *)
          else
            let mb_shifted := Z.shiftr full_mb shift in
            let sa := ieee_sign za in
            let sb := ieee_sign zb in
            if Bool.eqb sa sb then
              let sum := (full_ma + mb_shifted)%Z in
              if Z.geb sum (Z.shiftl 1 24) then
                Z.eqb (Z.land sum 1) 0
              else true
            else true
        else
          (* eb > ea: shift ma right *)
          let bits_lost := Z.land full_ma mask in
          if negb (Z.eqb bits_lost 0) then false (* bits shifted out *)
          else
            let ma_shifted := Z.shiftr full_ma shift in
            let sa := ieee_sign za in
            let sb := ieee_sign zb in
            if Bool.eqb sa sb then
              let sum := (ma_shifted + full_mb)%Z in
              if Z.geb sum (Z.shiftl 1 24) then
                Z.eqb (Z.land sum 1) 0
              else true
            else true.

  (** Check if addition was exact *)
  Definition is_add_exact (fa fb result : float32) : bool :=
    if is_zero_f32 fa then true
    else if is_zero_f32 fb then true
    else if negb (is_finite prec emax result) then false
    else is_addsub_exact_bits (float32_to_bv fa) (float32_to_bv fb).

  (** Check if subtraction was exact
      For subtraction fa - fb, we check fa and (-fb) for exactness *)
  Definition is_sub_exact (fa fb result : float32) : bool :=
    if is_zero_f32 fa then true
    else if is_zero_f32 fb then true
    else if negb (is_finite prec emax result) then false
    else
      (* For subtraction, negate fb's sign bit and check *)
      let b_bits := float32_to_bv fb in
      let b_negated := Z_to_bv 32 (Z.lxor (bv_to_Z b_bits) 0x80000000) in
      is_addsub_exact_bits (float32_to_bv fa) b_negated.

  (** Check if multiplication was exact using bit-level analysis.
      Based on Berkeley SoftFloat approach: for two 24-bit mantissas,
      their product is up to 48 bits. If more than 24 significant bits
      remain after normalization, rounding is required (inexact).

      For normalized numbers:
      - Each mantissa is in [2^23, 2^24-1] (24 bits with implicit 1)
      - Product is in [2^46, 2^48-1] (47-48 bits)
      - Result keeps top 24 bits, lower 23-24 bits are rounded off
      - If any of the rounded bits are non-zero, result is inexact
  *)
  Definition is_mul_exact_bits (a b : bv 32) : bool :=
    let za := bv_to_Z a in
    let zb := bv_to_Z b in
    let ea := ieee_exp za in
    let eb := ieee_exp zb in
    let ma := ieee_mant za in
    let mb := ieee_mant zb in
    (* Handle special cases *)
    (* Zero: exp=0, mant=0 *)
    if (Z.eqb ea 0 && Z.eqb ma 0) then true (* a is zero *)
    else if (Z.eqb eb 0 && Z.eqb mb 0) then true (* b is zero *)
    (* Inf/NaN: exp=0xFF *)
    else if Z.eqb ea 0xFF then false
    else if Z.eqb eb 0xFF then false
    else
      (* Both are finite non-zero *)
      let full_ma := ieee_full_mant za in  (* 24 bits with implicit 1 for normals *)
      let full_mb := ieee_full_mant zb in
      (* Compute full 48-bit product *)
      let product := (full_ma * full_mb)%Z in
      (* Determine product bit width and round bit position *)
      (* If product >= 2^47, it's 48 bits, we keep bits 47:24 (24 bits), round bits are 23:0 *)
      (* If product >= 2^46, it's 47 bits, we keep bits 46:23 (24 bits), round bits are 22:0 *)
      if Z.geb product (Z.shiftl 1 47) then
        (* 48-bit product: round bits are bottom 24 bits (bits 23:0) *)
        let round_bits := Z.land product (Z.sub (Z.shiftl 1 24) 1) in
        Z.eqb round_bits 0
      else
        (* 47-bit product: round bits are bottom 23 bits (bits 22:0) *)
        let round_bits := Z.land product (Z.sub (Z.shiftl 1 23) 1) in
        Z.eqb round_bits 0.

  Definition is_mul_exact (fa fb result : float32) : bool :=
    (* Special cases: multiplication by 0 is exact *)
    if is_zero_f32 fa then true
    else if is_zero_f32 fb then true
    else if negb (is_finite prec emax result) then false
    else if is_zero_f32 result then
      (* If finite non-zero * finite non-zero = 0, underflow occurred (inexact) *)
      false
    else
      is_mul_exact_bits (float32_to_bv fa) (float32_to_bv fb).

  (** Check if division was exact using bit-level analysis.
      Division fa / fb is exact iff:
      1. The quotient of mantissas (with proper scaling) has no remainder
      2. The result exponent is within valid range

      For division: ma / mb, we scale to get integer division:
      ma * 2^24 / mb, then check if remainder is 0.
  *)
  Definition is_div_exact_bits (a b : bv 32) : bool :=
    let za := bv_to_Z a in
    let zb := bv_to_Z b in
    let ea := ieee_exp za in
    let eb := ieee_exp zb in
    let ma := ieee_mant za in
    let mb := ieee_mant zb in
    (* Handle special cases *)
    if (Z.eqb ea 0 && Z.eqb ma 0) then true (* a is zero: 0/x = 0 exact *)
    else if Z.eqb ea 0xFF then false (* a is inf/nan *)
    else if Z.eqb eb 0xFF then true  (* b is inf: x/inf = 0 exact *)
    else if (Z.eqb eb 0 && Z.eqb mb 0) then false (* b is zero: x/0 is not exact *)
    else
      (* Both are finite non-zero *)
      let full_ma := ieee_full_mant za in
      let full_mb := ieee_full_mant zb in
      (* Scale dividend by 2^24 to get enough precision for quotient *)
      let scaled_ma := Z.shiftl full_ma 24 in
      (* Check if division is exact: remainder should be 0 *)
      let remainder := Z.modulo scaled_ma full_mb in
      Z.eqb remainder 0.

  Definition is_div_exact (fa fb result : float32) : bool :=
    (* Division by inf gives 0, which is exact *)
    if is_inf_f32 fb then true
    (* Division of 0 by non-zero gives 0, which is exact *)
    else if is_zero_f32 fa && negb (is_zero_f32 fb) then true
    else if negb (is_finite prec emax result) then false
    else if is_zero_f32 result then
      (* If finite non-zero / finite non-zero = 0, underflow (inexact) *)
      false
    else
      is_div_exact_bits (float32_to_bv fa) (float32_to_bv fb).

  (** Integer square root helper - returns floor(sqrt(n)) using Newton's method *)
  Fixpoint isqrt_aux (n guess : Z) (fuel : nat) : Z :=
    match fuel with
    | O => guess
    | S fuel' =>
        let next := Z.div (guess + Z.div n guess) 2 in
        if Z.eqb next guess then guess
        else isqrt_aux n next fuel'
    end.

  Definition isqrt (n : Z) : Z :=
    if Z.leb n 0 then 0
    else isqrt_aux n n 50%nat.

  (** Check if square root was exact using bit-level analysis.
      sqrt(fa) is exact iff:
      - The mantissa (after adjusting for odd exponent) is a perfect square
      - The square root fits in 24 bits

      For normalized fa with mantissa m and exponent e:
      - If e is even: sqrt has mantissa sqrt(m * 2^23) which must be integer
      - If e is odd: sqrt has mantissa sqrt(m * 2^24) which must be integer
  *)
  Definition is_sqrt_exact_bits (a : bv 32) : bool :=
    let za := bv_to_Z a in
    let ea := ieee_exp za in
    let ma := ieee_mant za in
    (* Handle special cases *)
    if (Z.eqb ea 0 && Z.eqb ma 0) then true (* sqrt(0) = 0 exact *)
    else if Z.eqb ea 0xFF then
      if Z.eqb ma 0 then true  (* sqrt(+inf) = +inf exact *)
      else false (* sqrt(NaN) or sqrt(-inf) *)
    else
      (* Finite non-zero - check if negative *)
      let sign := ieee_sign za in
      if sign then false (* sqrt of negative is invalid, not exact *)
      else
        (* Positive finite number *)
        let full_ma := ieee_full_mant za in
        let eff_ea := ieee_eff_exp za in
        (* Adjust mantissa based on exponent parity *)
        (* For sqrt, we need mantissa * 2^(exp mod 2) to be a perfect square *)
        let adjusted_ma :=
          if Z.odd eff_ea then Z.shiftl full_ma 1  (* odd exp: multiply by 2 *)
          else full_ma in
        (* Scale up to get enough precision: multiply by 2^23 *)
        let scaled_ma := Z.shiftl adjusted_ma 23 in
        (* Compute integer sqrt *)
        let sqrt_val := isqrt scaled_ma in
        (* Check if it's a perfect square *)
        Z.eqb (sqrt_val * sqrt_val) scaled_ma.

  Definition is_sqrt_exact (fa result : float32) : bool :=
    (* sqrt(0) = 0 is exact, sqrt(inf) = inf is exact *)
    if is_zero_f32 fa then true
    else if is_inf_f32 fa then true
    else if negb (is_finite prec emax result) then false
    else
      is_sqrt_exact_bits (float32_to_bv fa).

  (** Check if FMA was exact.
      FMA computes (fa * fb) + fc with only ONE rounding at the end.
      We compute fa*fb and (fa*fb)+fc separately, then:
      - If FMA result differs from separate computation, FMA used higher internal precision
        which means some rounding occurred, so it's inexact
      - If results match, check both mul and add operations for exactness *)
  Definition is_fma_exact (fa fb fc result : float32) : bool :=
    (* Special cases *)
    if is_zero_f32 fa || is_zero_f32 fb then
      (* 0 * anything + fc = fc, exact if result equals fc *)
      float32_beq result fc
    else if is_zero_f32 fc then
      (* fa * fb + 0 = fa * fb, use mul exact check *)
      is_mul_exact fa fb result
    else if negb (is_finite prec emax result) then false
    else
      (* General case: compute fa*fb and (fa*fb)+fc separately *)
      let prod := Bmult prec emax prec_gt_0 prec_lt_emax nan_handler mode_NE fa fb in
      let sum := Bplus prec emax prec_gt_0 prec_lt_emax nan_handler mode_NE prod fc in
      (* If FMA result differs from separate computation, FMA captured extra precision
         from the intermediate product, which means rounding occurred *)
      if negb (float32_beq result sum) then false
      else
        (* Results match - check both operations for exactness *)
        is_mul_exact fa fb prod && is_add_exact prod fc result.

  (** * Arithmetic Operations *)

  (** Compute exception flags for addition/subtraction result.
      - NV: signaling NaN input, or inf + (-inf) / inf - inf
      - OF: finite inputs produced infinity (overflow)
      - UF: result is subnormal (underflow)
      - NX: result was rounded (detected by reverse operation check)
  *)
  Definition compute_add_flags (fa fb result : float32) (is_sub : bool) : fp_flags :=
    (* NV: signaling NaN input *)
    let nv_snan := is_snan_f32 fa || is_snan_f32 fb in
    (* NV: inf + (-inf) for add, or inf - inf for sub *)
    let nv_inf :=
      if is_inf_f32 fa && is_inf_f32 fb then
        (* For add: inf + (-inf) is invalid. For sub: inf - inf is invalid *)
        if is_sub then
          Bool.eqb (is_negative_f32 fa) (is_negative_f32 fb)  (* same sign inf - inf *)
        else
          xorb (is_negative_f32 fa) (is_negative_f32 fb)      (* opposite sign inf + inf *)
      else false in
    let nv := nv_snan || nv_inf in
    (* OF: finite inputs but infinite result *)
    let of_flag := is_finite prec emax fa && is_finite prec emax fb && is_inf_f32 result in
    (* UF: result is subnormal *)
    let uf := is_subnormal_f32 result in
    (* NX: Check if result was exact - but NOT set when NV is set (invalid ops don't set NX) *)
    let is_exact := if is_sub then is_sub_exact fa fb result else is_add_exact fa fb result in
    let nx := negb nv && (of_flag || uf || negb is_exact) in
    {| nv := nv; dz := false; of := of_flag; uf := uf; nx := nx |}.

  (** Floating-point addition: FADD.S *)
  Definition fadd_s (a b : bv 32) (rm : rounding_mode) : fp_result :=
    let fa := bv_to_float32 a in
    let fb := bv_to_float32 b in
    let mode := rm_to_flocq rm in
    let result := Bplus prec emax prec_gt_0 prec_lt_emax nan_handler mode fa fb in
    let flags := compute_add_flags fa fb result false in
    (float32_to_bv result, flags).

  (** Floating-point subtraction: FSUB.S *)
  Definition fsub_s (a b : bv 32) (rm : rounding_mode) : fp_result :=
    let fa := bv_to_float32 a in
    let fb := bv_to_float32 b in
    let mode := rm_to_flocq rm in
    let result := Bminus prec emax prec_gt_0 prec_lt_emax nan_handler mode fa fb in
    let flags := compute_add_flags fa fb result true in
    (float32_to_bv result, flags).

  (** Compute exception flags for multiplication result *)
  Definition compute_mul_flags (fa fb result : float32) : fp_flags :=
    (* NV: signaling NaN input, or 0 * inf / inf * 0 *)
    let nv_snan := is_snan_f32 fa || is_snan_f32 fb in
    let nv_zero_inf := (is_zero_f32 fa && is_inf_f32 fb) ||
                       (is_inf_f32 fa && is_zero_f32 fb) in
    let nv := nv_snan || nv_zero_inf in
    (* OF: finite inputs but infinite result *)
    let of_flag := is_finite prec emax fa && is_finite prec emax fb && is_inf_f32 result in
    (* UF: result is subnormal *)
    let uf := is_subnormal_f32 result in
    (* NX: Check if result was exact - but NOT set when NV is set (invalid ops don't set NX) *)
    let is_exact := is_mul_exact fa fb result in
    let nx := negb nv && (of_flag || uf || negb is_exact) in
    {| nv := nv; dz := false; of := of_flag; uf := uf; nx := nx |}.

  (** Floating-point multiplication: FMUL.S *)
  Definition fmul_s (a b : bv 32) (rm : rounding_mode) : fp_result :=
    let fa := bv_to_float32 a in
    let fb := bv_to_float32 b in
    let mode := rm_to_flocq rm in
    let result := Bmult prec emax prec_gt_0 prec_lt_emax nan_handler mode fa fb in
    let flags := compute_mul_flags fa fb result in
    (float32_to_bv result, flags).

  (** Compute exception flags for division result *)
  Definition compute_div_flags (fa fb result : float32) : fp_flags :=
    (* NV: signaling NaN input, or 0/0 / inf/inf *)
    let nv_snan := is_snan_f32 fa || is_snan_f32 fb in
    let nv_special := (is_zero_f32 fa && is_zero_f32 fb) ||
                      (is_inf_f32 fa && is_inf_f32 fb) in
    let nv := nv_snan || nv_special in
    (* DZ: finite non-zero / zero *)
    let dz := is_finite prec emax fa && negb (is_zero_f32 fa) && is_zero_f32 fb in
    (* OF: finite inputs but infinite result (not from DZ) *)
    let of_flag := is_finite prec emax fa && is_finite prec emax fb &&
                   negb (is_zero_f32 fb) && is_inf_f32 result in
    (* UF: result is subnormal *)
    let uf := is_subnormal_f32 result in
    (* NX: Check if result was exact - but NOT set when NV or DZ is set *)
    let is_exact := is_div_exact fa fb result in
    let nx := negb nv && negb dz && (of_flag || uf || negb is_exact) in
    {| nv := nv; dz := dz; of := of_flag; uf := uf; nx := nx |}.

  (** Floating-point division: FDIV.S *)
  Definition fdiv_s (a b : bv 32) (rm : rounding_mode) : fp_result :=
    let fa := bv_to_float32 a in
    let fb := bv_to_float32 b in
    let mode := rm_to_flocq rm in
    let result := Bdiv prec emax prec_gt_0 prec_lt_emax nan_handler mode fa fb in
    let flags := compute_div_flags fa fb result in
    (float32_to_bv result, flags).

  (** Compute exception flags for square root *)
  Definition compute_sqrt_flags (fa result : float32) : fp_flags :=
    (* NV: signaling NaN input, or sqrt of negative (except -0) *)
    let nv_snan := is_snan_f32 fa in
    let nv_neg := is_finite prec emax fa && is_negative_f32 fa && negb (is_zero_f32 fa) in
    let nv := nv_snan || nv_neg in
    (* UF: result is subnormal *)
    let uf := is_subnormal_f32 result in
    (* NX: Check if result was exact - but NOT set when NV is set (invalid ops don't set NX) *)
    let is_exact := is_sqrt_exact fa result in
    let nx := negb nv && (uf || negb is_exact) in
    {| nv := nv; dz := false; of := false; uf := uf; nx := nx |}.

  (** Floating-point square root: FSQRT.S *)
  Definition fsqrt_s (a : bv 32) (rm : rounding_mode) : fp_result :=
    let fa := bv_to_float32 a in
    let mode := rm_to_flocq rm in
    let result := Bsqrt prec emax prec_gt_0 prec_lt_emax nan_handler_unary mode fa in
    let flags := compute_sqrt_flags fa result in
    (float32_to_bv result, flags).

  (** * Fused Multiply-Add Operations *)

  (** Compute exception flags for FMA result *)
  Definition compute_fma_flags (fa fb fc result : float32) : fp_flags :=
    (* NV: signaling NaN input, or 0 * inf, inf * 0 *)
    let nv_snan := is_snan_f32 fa || is_snan_f32 fb || is_snan_f32 fc in
    let nv_zero_inf := (is_zero_f32 fa && is_inf_f32 fb) ||
                       (is_inf_f32 fa && is_zero_f32 fb) in
    (* NV: also inf + (-inf) from the add part *)
    let mul_inf := is_inf_f32 fa || is_inf_f32 fb in
    let nv_add_inf := mul_inf && is_inf_f32 fc in
    let nv := nv_snan || nv_zero_inf || nv_add_inf in
    (* OF: finite inputs but infinite result *)
    let of_flag := is_finite prec emax fa && is_finite prec emax fb &&
                   is_finite prec emax fc && is_inf_f32 result in
    (* UF: result is subnormal *)
    let uf := is_subnormal_f32 result in
    (* NX: Check if result was exact - but NOT set when NV is set (invalid ops don't set NX) *)
    let is_exact := is_fma_exact fa fb fc result in
    let nx := negb nv && (of_flag || uf || negb is_exact) in
    {| nv := nv; dz := false; of := of_flag; uf := uf; nx := nx |}.

  (** Fused multiply-add: FMADD.S = (a * b) + c *)
  Definition fmadd_s (a b c : bv 32) (rm : rounding_mode) : fp_result :=
    let fa := bv_to_float32 a in
    let fb := bv_to_float32 b in
    let fc := bv_to_float32 c in
    let mode := rm_to_flocq rm in
    let result := Bfma prec emax prec_gt_0 prec_lt_emax nan_handler_ternary mode fa fb fc in
    let flags := compute_fma_flags fa fb fc result in
    (float32_to_bv result, flags).

  (** Fused multiply-subtract: FMSUB.S = (a * b) - c *)
  Definition fmsub_s (a b c : bv 32) (rm : rounding_mode) : fp_result :=
    let fa := bv_to_float32 a in
    let fb := bv_to_float32 b in
    let fc := bv_to_float32 c in
    let neg_c := Bopp prec emax nan_handler_unary fc in
    let mode := rm_to_flocq rm in
    let result := Bfma prec emax prec_gt_0 prec_lt_emax nan_handler_ternary mode fa fb neg_c in
    (* Use actual operands for flag computation: fa * fb + neg_c *)
    let flags := compute_fma_flags fa fb neg_c result in
    (float32_to_bv result, flags).

  (** Negated fused multiply-add: FNMADD.S = -(a * b) - c *)
  Definition fnmadd_s (a b c : bv 32) (rm : rounding_mode) : fp_result :=
    let fa := bv_to_float32 a in
    let fb := bv_to_float32 b in
    let fc := bv_to_float32 c in
    let neg_a := Bopp prec emax nan_handler_unary fa in
    let neg_c := Bopp prec emax nan_handler_unary fc in
    let mode := rm_to_flocq rm in
    let result := Bfma prec emax prec_gt_0 prec_lt_emax nan_handler_ternary mode neg_a fb neg_c in
    (* Use actual operands for flag computation: neg_a * fb + neg_c *)
    let flags := compute_fma_flags neg_a fb neg_c result in
    (float32_to_bv result, flags).

  (** Negated fused multiply-subtract: FNMSUB.S = -(a * b) + c *)
  Definition fnmsub_s (a b c : bv 32) (rm : rounding_mode) : fp_result :=
    let fa := bv_to_float32 a in
    let fb := bv_to_float32 b in
    let fc := bv_to_float32 c in
    let neg_a := Bopp prec emax nan_handler_unary fa in
    let mode := rm_to_flocq rm in
    let result := Bfma prec emax prec_gt_0 prec_lt_emax nan_handler_ternary mode neg_a fb fc in
    (* Use actual operands for flag computation: neg_a * fb + fc *)
    let flags := compute_fma_flags neg_a fb fc result in
    (float32_to_bv result, flags).

  (** * Min/Max Operations *)

  (** Flag for NV only - defined here for use by fmin_s/fmax_s *)
  Definition nv_flag : fp_flags :=
    {| nv := true; dz := false; of := false; uf := false; nx := false |}.

  (** Floating-point minimum: FMIN.S
      RISC-V semantics: if either is NaN, return the other (unless both NaN)
      NV flag is set if either operand is a signaling NaN *)
  Definition fmin_s (a b : bv 32) : fp_result :=
    let fa := bv_to_float32 a in
    let fb := bv_to_float32 b in
    (* Set NV flag if either operand is a signaling NaN *)
    let nv := is_snan_f32 fa || is_snan_f32 fb in
    let flags := if nv then nv_flag else no_flags in
    if is_nan_f32 fa then
      if is_nan_f32 fb then
        (* Both NaN: return canonical NaN *)
        (float32_to_bv canonical_nan, flags)
      else
        (* Only a is NaN: return b *)
        (b, flags)
    else if is_nan_f32 fb then
      (* Only b is NaN: return a *)
      (a, flags)
    else
      (* Neither is NaN: use comparison *)
      match Bcompare prec emax fa fb with
      | Some Lt => (a, flags)  (* a < b *)
      | Some Eq =>
          (* For equal values, special handling for signed zeros:
             fmin(+0.0, -0.0) = fmin(-0.0, +0.0) = -0.0 (IEEE 754-2008) *)
          if is_negative_f32 fa then (a, flags)
          else if is_negative_f32 fb then (b, flags)
          else (a, flags)
      | Some Gt => (b, flags)  (* a > b *)
      | None => (float32_to_bv canonical_nan, flags)  (* shouldn't happen *)
      end.

  (** Floating-point maximum: FMAX.S
      NV flag is set if either operand is a signaling NaN *)
  Definition fmax_s (a b : bv 32) : fp_result :=
    let fa := bv_to_float32 a in
    let fb := bv_to_float32 b in
    (* Set NV flag if either operand is a signaling NaN *)
    let nv := is_snan_f32 fa || is_snan_f32 fb in
    let flags := if nv then nv_flag else no_flags in
    if is_nan_f32 fa then
      if is_nan_f32 fb then
        (float32_to_bv canonical_nan, flags)
      else
        (b, flags)
    else if is_nan_f32 fb then
      (a, flags)
    else
      match Bcompare prec emax fa fb with
      | Some Lt => (b, flags)  (* a < b *)
      | Some Eq =>
          (* For equal values, special handling for signed zeros:
             fmax(+0.0, -0.0) = fmax(-0.0, +0.0) = +0.0 (IEEE 754-2008) *)
          if is_negative_f32 fa then (b, flags)
          else (a, flags)
      | Some Gt => (a, flags)  (* a > b *)
      | None => (float32_to_bv canonical_nan, flags)
      end.

  (** * Sign Injection Operations *)

  (** Sign injection: FSGNJ.S - result has magnitude of a, sign of b *)
  Definition fsgnj_s (a b : bv 32) : bv 32 :=
    let sign_mask := Z_to_bv 32 (Z.shiftl 1 31) in    (* 0x80000000 *)
    let mag_mask := Z_to_bv 32 (Z.ones 31) in          (* 0x7FFFFFFF *)
    let a_mag := bv_and a mag_mask in
    let b_sign := bv_and b sign_mask in
    bv_or a_mag b_sign.

  (** Negated sign injection: FSGNJN.S - result has magnitude of a, negated sign of b *)
  Definition fsgnjn_s (a b : bv 32) : bv 32 :=
    let sign_mask := Z_to_bv 32 (Z.shiftl 1 31) in
    let mag_mask := Z_to_bv 32 (Z.ones 31) in
    let a_mag := bv_and a mag_mask in
    let b_sign := bv_and b sign_mask in
    let neg_sign := bv_xor b_sign sign_mask in
    bv_or a_mag neg_sign.

  (** XOR sign injection: FSGNJX.S - result has magnitude of a, sign = XOR of signs *)
  Definition fsgnjx_s (a b : bv 32) : bv 32 :=
    let sign_mask := Z_to_bv 32 (Z.shiftl 1 31) in
    let mag_mask := Z_to_bv 32 (Z.ones 31) in
    let a_mag := bv_and a mag_mask in
    let a_sign := bv_and a sign_mask in
    let b_sign := bv_and b sign_mask in
    let xor_sign := bv_xor a_sign b_sign in
    bv_or a_mag xor_sign.

  (** * Comparison Operations *)

  (** Floating-point equal: FEQ.S
      Quiet comparison: NV flag set only if either input is a signaling NaN *)
  Definition feq_s (a b : bv 32) : fp_result :=
    let fa := bv_to_float32 a in
    let fb := bv_to_float32 b in
    (* FEQ.S sets NV only for signaling NaN inputs *)
    let nv := is_snan_f32 fa || is_snan_f32 fb in
    let flags := if nv then nv_flag else no_flags in
    let result := Bcompare prec emax fa fb in
    match result with
    | Some Eq => (Z_to_bv 32 1, flags)
    | _ => (Z_to_bv 32 0, flags)
    end.

  (** Floating-point less than: FLT.S
      Signaling comparison: NV flag set if either input is any NaN (signaling or quiet) *)
  Definition flt_s (a b : bv 32) : fp_result :=
    let fa := bv_to_float32 a in
    let fb := bv_to_float32 b in
    (* FLT.S sets NV for any NaN input (signaling or quiet) *)
    let nv := is_nan_f32 fa || is_nan_f32 fb in
    let flags := if nv then nv_flag else no_flags in
    let result := Bcompare prec emax fa fb in
    match result with
    | Some Lt => (Z_to_bv 32 1, flags)
    | _ => (Z_to_bv 32 0, flags)
    end.

  (** Floating-point less than or equal: FLE.S
      Signaling comparison: NV flag set if either input is any NaN (signaling or quiet) *)
  Definition fle_s (a b : bv 32) : fp_result :=
    let fa := bv_to_float32 a in
    let fb := bv_to_float32 b in
    (* FLE.S sets NV for any NaN input (signaling or quiet) *)
    let nv := is_nan_f32 fa || is_nan_f32 fb in
    let flags := if nv then nv_flag else no_flags in
    let result := Bcompare prec emax fa fb in
    match result with
    | Some Lt | Some Eq => (Z_to_bv 32 1, flags)
    | _ => (Z_to_bv 32 0, flags)
    end.

  (** * Conversion Operations *)

  (** Helper: check if float is finite (not NaN or infinity) *)
  Definition is_finite_f32 (f : float32) : bool := is_finite prec emax f.

  (** Check if float-to-int conversion is exact (no fractional part lost).
      Returns true iff converting z back to float equals the original float. *)
  Definition is_f2i_exact (fa : float32) (z : Z) : bool :=
    (* Convert the rounded integer back to float and compare *)
    let z_as_float := binary_normalize prec emax prec_gt_0 prec_lt_emax mode_NE z 0 false in
    float32_beq fa z_as_float.

  (** Convert float to signed 32-bit integer: FCVT.W.S
      Uses the specified rounding mode for the conversion. *)
  Definition fcvt_w_s (a : bv 32) (rm : rounding_mode) : fp_result :=
    let fa := bv_to_float32 a in
    let min_val := -(Z.shiftl 1 31) in
    let max_val := Z.shiftl 1 31 - 1 in
    if is_finite_f32 fa then
      let z := float32_to_int fa rm in
      (* Clamp to signed 32-bit range *)
      if Z.ltb z min_val then
        (* Negative overflow: return INT_MIN, set NV *)
        (Z_to_bv 32 min_val, {| nv := true; dz := false; of := false; uf := false; nx := false |})
      else if Z.gtb z max_val then
        (* Positive overflow: return INT_MAX, set NV *)
        (Z_to_bv 32 max_val, {| nv := true; dz := false; of := false; uf := false; nx := false |})
      else
        (* In range - check if conversion was exact (no fractional part truncated) *)
        let nx := negb (is_f2i_exact fa z) in
        (Z_to_bv 32 z, {| nv := false; dz := false; of := false; uf := false; nx := nx |})
    else if is_nan_f32 fa then
      (* NaN -> return INT_MAX with invalid flag *)
      (Z_to_bv 32 max_val, {| nv := true; dz := false; of := false; uf := false; nx := false |})
    else
      (* Infinity: +inf -> INT_MAX, -inf -> INT_MIN *)
      if is_negative_f32 fa then
        (Z_to_bv 32 min_val, {| nv := true; dz := false; of := false; uf := false; nx := false |})
      else
        (Z_to_bv 32 max_val, {| nv := true; dz := false; of := false; uf := false; nx := false |}).

  (** Convert float to unsigned 32-bit integer: FCVT.WU.S
      Uses the specified rounding mode for the conversion. *)
  Definition fcvt_wu_s (a : bv 32) (rm : rounding_mode) : fp_result :=
    let fa := bv_to_float32 a in
    let max_val := Z.shiftl 1 32 - 1 in
    if is_finite_f32 fa then
      let z := float32_to_int fa rm in
      if Z.ltb z 0 then
        (* Negative value for unsigned: return 0, set NV *)
        (Z_to_bv 32 0, {| nv := true; dz := false; of := false; uf := false; nx := false |})
      else if Z.gtb z max_val then
        (* Positive overflow: return UINT_MAX, set NV *)
        (Z_to_bv 32 max_val, {| nv := true; dz := false; of := false; uf := false; nx := false |})
      else
        (* In range - check if conversion was exact (no fractional part truncated) *)
        let nx := negb (is_f2i_exact fa z) in
        (Z_to_bv 32 z, {| nv := false; dz := false; of := false; uf := false; nx := nx |})
    else if is_nan_f32 fa then
      (* NaN -> return UINT_MAX with invalid flag *)
      (Z_to_bv 32 max_val, {| nv := true; dz := false; of := false; uf := false; nx := false |})
    else
      (* Infinity: +inf -> UINT_MAX, -inf -> 0 *)
      if is_negative_f32 fa then
        (Z_to_bv 32 0, {| nv := true; dz := false; of := false; uf := false; nx := false |})
      else
        (Z_to_bv 32 max_val, {| nv := true; dz := false; of := false; uf := false; nx := false |}).

  (** Convert signed 32-bit integer to float: FCVT.S.W
      Note: Interprets the 32-bit input as a signed two's complement integer *)
  Definition fcvt_s_w (a : bv 32) (rm : rounding_mode) : fp_result :=
    (* Get signed value: if MSB is set, interpret as negative *)
    let z_unsigned := bv_to_Z a in
    let z := if Z.testbit z_unsigned 31
             then z_unsigned - Z.shiftl 1 32
             else z_unsigned in
    let mode := rm_to_flocq rm in
    (* binary_normalize determines sign from the sign of z itself:
       - Zpos m => positive result
       - Zneg m => negative result
       - Z0 => zero with sign from szero parameter
       So we pass z directly, not abs(z) with separate sign *)
    let szero := Z.ltb z 0 in  (* sign for zero case *)
    let result := binary_normalize prec emax prec_gt_0 prec_lt_emax mode z 0 szero in
    mk_result (float32_to_bv result).

  (** Convert unsigned 32-bit integer to float: FCVT.S.WU *)
  Definition fcvt_s_wu (a : bv 32) (rm : rounding_mode) : fp_result :=
    let z := bv_to_Z a in
    let mode := rm_to_flocq rm in
    let result := binary_normalize prec emax prec_gt_0 prec_lt_emax mode z 0 false in
    mk_result (float32_to_bv result).

  (** * RV64F Conversion Operations *)

  (** Convert float to signed 64-bit integer: FCVT.L.S (RV64F only)
      Uses the specified rounding mode for the conversion. *)
  Definition fcvt_l_s (a : bv 32) (rm : rounding_mode) : (bv 64 * fp_flags) :=
    let fa := bv_to_float32 a in
    let min_val := -(Z.shiftl 1 63) in
    let max_val := Z.shiftl 1 63 - 1 in
    if is_finite_f32 fa then
      let z := float32_to_int fa rm in
      if Z.ltb z min_val then
        (* Negative overflow: return INT64_MIN, set NV *)
        (Z_to_bv 64 min_val, {| nv := true; dz := false; of := false; uf := false; nx := false |})
      else if Z.gtb z max_val then
        (* Positive overflow: return INT64_MAX, set NV *)
        (Z_to_bv 64 max_val, {| nv := true; dz := false; of := false; uf := false; nx := false |})
      else
        (* In range - check if conversion was exact *)
        let nx := negb (is_f2i_exact fa z) in
        (Z_to_bv 64 z, {| nv := false; dz := false; of := false; uf := false; nx := nx |})
    else if is_nan_f32 fa then
      (* NaN -> return INT64_MAX with invalid flag *)
      (Z_to_bv 64 max_val, {| nv := true; dz := false; of := false; uf := false; nx := false |})
    else
      (* Infinity: +inf -> INT64_MAX, -inf -> INT64_MIN *)
      if is_negative_f32 fa then
        (Z_to_bv 64 min_val, {| nv := true; dz := false; of := false; uf := false; nx := false |})
      else
        (Z_to_bv 64 max_val, {| nv := true; dz := false; of := false; uf := false; nx := false |}).

  (** Convert float to unsigned 64-bit integer: FCVT.LU.S (RV64F only)
      Uses the specified rounding mode for the conversion. *)
  Definition fcvt_lu_s (a : bv 32) (rm : rounding_mode) : (bv 64 * fp_flags) :=
    let fa := bv_to_float32 a in
    let max_val := Z.shiftl 1 64 - 1 in
    if is_finite_f32 fa then
      let z := float32_to_int fa rm in
      if Z.ltb z 0 then
        (* Negative value for unsigned: return 0, set NV *)
        (Z_to_bv 64 0, {| nv := true; dz := false; of := false; uf := false; nx := false |})
      else if Z.gtb z max_val then
        (* Positive overflow: return UINT64_MAX, set NV *)
        (Z_to_bv 64 max_val, {| nv := true; dz := false; of := false; uf := false; nx := false |})
      else
        (* In range - check if conversion was exact *)
        let nx := negb (is_f2i_exact fa z) in
        (Z_to_bv 64 z, {| nv := false; dz := false; of := false; uf := false; nx := nx |})
    else if is_nan_f32 fa then
      (* NaN -> return UINT64_MAX with invalid flag *)
      (Z_to_bv 64 max_val, {| nv := true; dz := false; of := false; uf := false; nx := false |})
    else
      (* Infinity: +inf -> UINT64_MAX, -inf -> 0 *)
      if is_negative_f32 fa then
        (Z_to_bv 64 0, {| nv := true; dz := false; of := false; uf := false; nx := false |})
      else
        (Z_to_bv 64 max_val, {| nv := true; dz := false; of := false; uf := false; nx := false |}).

  (** Convert signed 64-bit integer to float: FCVT.S.L (RV64F only)
      Note: Interprets the 64-bit input as a signed two's complement integer *)
  Definition fcvt_s_l (a : bv 64) (rm : rounding_mode) : fp_result :=
    (* Get signed value: if MSB is set, interpret as negative *)
    let z_unsigned := bv_to_Z a in
    let z := if Z.testbit z_unsigned 63
             then z_unsigned - Z.shiftl 1 64
             else z_unsigned in
    let mode := rm_to_flocq rm in
    let szero := Z.ltb z 0 in
    let result := binary_normalize prec emax prec_gt_0 prec_lt_emax mode z 0 szero in
    mk_result (float32_to_bv result).

  (** Convert unsigned 64-bit integer to float: FCVT.S.LU (RV64F only) *)
  Definition fcvt_s_lu (a : bv 64) (rm : rounding_mode) : fp_result :=
    let z := bv_to_Z a in
    let mode := rm_to_flocq rm in
    let result := binary_normalize prec emax prec_gt_0 prec_lt_emax mode z 0 false in
    mk_result (float32_to_bv result).

  (** * Move Operations *)

  (** Move float bits to integer register: FMV.X.W
      This is just a bit-level copy, no conversion *)
  Definition fmv_x_w (a : bv 32) : bv 32 := a.

  (** Move integer bits to float register: FMV.W.X
      This is just a bit-level copy, no conversion *)
  Definition fmv_w_x (a : bv 32) : bv 32 := a.

End FPOps.
