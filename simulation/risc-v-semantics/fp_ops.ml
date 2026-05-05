open BinInt
open BinPos
open Binary
open BinarySingleNaN
open Bits
open Bool
open Datatypes
open Data

(** val prec : Big_int_Z.big_int **)

let prec =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))))

(** val emax : Big_int_Z.big_int **)

let emax =
  (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))))

type float32 = binary32

(** val canonical_nan_pl : Big_int_Z.big_int **)

let canonical_nan_pl =
  Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    Big_int_Z.unit_big_int)))))))))))))))))))))

(** val canonical_nan : float32 **)

let canonical_nan =
  Binary.B754_nan (false, canonical_nan_pl)

(** val canonical_nan_sig : float32 **)

let canonical_nan_sig =
  canonical_nan

(** val nan_handler : float32 -> float32 -> float32 **)

let nan_handler _ _ =
  canonical_nan_sig

(** val nan_handler_unary : float32 -> float32 **)

let nan_handler_unary _ =
  canonical_nan_sig

(** val nan_handler_ternary : float32 -> float32 -> float32 -> float32 **)

let nan_handler_ternary _ _ _ =
  canonical_nan_sig

type rounding_mode =
| RNE
| RTZ
| RDN
| RUP
| RMM
| DYN

(** val rm_to_flocq : rounding_mode -> mode **)

let rm_to_flocq = function
| RTZ -> Coq_mode_ZR
| RDN -> Coq_mode_DN
| RUP -> Coq_mode_UP
| RMM -> Coq_mode_NA
| _ -> Coq_mode_NE

(** val half_float : float32 **)

let half_float =
  b32_of_bits (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)))))))))))))))))))))))))))))

(** val nan_handler_abs : float32 -> float32 **)

let nan_handler_abs _ =
  canonical_nan_sig

(** val has_frac : float32 -> Big_int_Z.big_int -> bool **)

let has_frac f z =
  let z_f =
    Binary.binary_normalize prec emax Coq_mode_NE z Big_int_Z.zero_big_int
      false
  in
  negb (Z.eqb (bits_of_b32 f) (bits_of_b32 z_f))

(** val get_sign : float32 -> bool **)

let get_sign = function
| Binary.B754_zero s -> s
| Binary.B754_infinity s -> s
| Binary.B754_nan (s, _) -> s
| Binary.B754_finite (s, _, _) -> s

(** val float32_to_int : float32 -> rounding_mode -> Big_int_Z.big_int **)

let float32_to_int f rm =
  let z = Binary.coq_Btrunc prec emax f in
  let is_neg = get_sign f in
  (match rm with
   | RTZ -> z
   | RDN ->
     if (&&) (has_frac f z) is_neg then Z.sub z Big_int_Z.unit_big_int else z
   | RUP ->
     if (&&) (has_frac f z) (negb is_neg)
     then Z.add z Big_int_Z.unit_big_int
     else z
   | _ ->
     if negb (has_frac f z)
     then z
     else let z_f =
            Binary.binary_normalize prec emax Coq_mode_NE z
              Big_int_Z.zero_big_int false
          in
          let abs_f = coq_Babs prec emax nan_handler_abs f in
          let abs_z_f = coq_Babs prec emax nan_handler_abs z_f in
          let frac =
            Binary.coq_Bminus prec emax nan_handler Coq_mode_NE abs_f abs_z_f
          in
          (match Binary.coq_Bcompare prec emax frac half_float with
           | Some c ->
             (match c with
              | Eq ->
                (match rm with
                 | RMM ->
                   if is_neg
                   then Z.sub z Big_int_Z.unit_big_int
                   else Z.add z Big_int_Z.unit_big_int
                 | _ ->
                   if Z.even z
                   then z
                   else if is_neg
                        then Z.sub z Big_int_Z.unit_big_int
                        else Z.add z Big_int_Z.unit_big_int)
              | Lt -> z
              | Gt ->
                if is_neg
                then Z.sub z Big_int_Z.unit_big_int
                else Z.add z Big_int_Z.unit_big_int)
           | None -> z))

type fp_flags = { nv : bool; dz : bool; coq_of : bool; uf : bool; nx : bool }

(** val no_flags : fp_flags **)

let no_flags =
  { nv = false; dz = false; coq_of = false; uf = false; nx = false }

(** val bv_to_float32 : coq_BitVec -> bv -> float32 **)

let bv_to_float32 bV b =
  let z =
    bV.bv_to_Z (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) b
  in
  b32_of_bits z

(** val float32_to_bv : coq_BitVec -> float32 -> bv **)

let float32_to_bv bV f =
  let z = bits_of_b32 f in
  bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) z

type fp_result = bv * fp_flags

(** val mk_result : coq_BitVec -> bv -> fp_result **)

let mk_result _ b =
  (b, no_flags)

(** val fclass_s : coq_BitVec -> bv -> bv **)

let fclass_s bV a =
  let z =
    bV.bv_to_Z (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) a
  in
  let sign =
    Z.testbit z
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int))))
  in
  let exp =
    Z.coq_land
      (Z.shiftr z
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int)))))))
  in
  let mant =
    Z.coq_land z
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int))))))))))))))))))))))
  in
  let result =
    if Z.eqb exp
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         Big_int_Z.unit_big_int)))))))
    then if Z.eqb mant Big_int_Z.zero_big_int
         then if sign
              then Big_int_Z.unit_big_int
              else (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     Big_int_Z.unit_big_int)))))))
         else if Z.testbit mant (Big_int_Z.mult_int_big_int 2
                   ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                   ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                   (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))
              then (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     Big_int_Z.unit_big_int)))))))))
              else (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     Big_int_Z.unit_big_int))))))))
    else if Z.eqb exp Big_int_Z.zero_big_int
         then if Z.eqb mant Big_int_Z.zero_big_int
              then if sign
                   then (Big_int_Z.mult_int_big_int 2
                          (Big_int_Z.mult_int_big_int 2
                          (Big_int_Z.mult_int_big_int 2
                          Big_int_Z.unit_big_int)))
                   else (Big_int_Z.mult_int_big_int 2
                          (Big_int_Z.mult_int_big_int 2
                          (Big_int_Z.mult_int_big_int 2
                          (Big_int_Z.mult_int_big_int 2
                          Big_int_Z.unit_big_int))))
              else if sign
                   then (Big_int_Z.mult_int_big_int 2
                          (Big_int_Z.mult_int_big_int 2
                          Big_int_Z.unit_big_int))
                   else (Big_int_Z.mult_int_big_int 2
                          (Big_int_Z.mult_int_big_int 2
                          (Big_int_Z.mult_int_big_int 2
                          (Big_int_Z.mult_int_big_int 2
                          (Big_int_Z.mult_int_big_int 2
                          Big_int_Z.unit_big_int)))))
         else if sign
              then (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
              else (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     Big_int_Z.unit_big_int))))))
  in
  bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) result

(** val is_nan_f32 : float32 -> bool **)

let is_nan_f32 f =
  is_nan prec emax f

(** val is_snan_f32 : float32 -> bool **)

let is_snan_f32 = function
| Binary.B754_nan (_, pl) ->
  negb
    (Pos.testbit pl (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
| _ -> false

(** val is_inf_f32 : float32 -> bool **)

let is_inf_f32 = function
| Binary.B754_infinity _ -> true
| _ -> false

(** val is_zero_f32 : float32 -> bool **)

let is_zero_f32 = function
| Binary.B754_zero _ -> true
| _ -> false

(** val is_subnormal_f32 : float32 -> bool **)

let is_subnormal_f32 f =
  let z = bits_of_b32 f in
  let exp =
    Z.coq_land
      (Z.shiftr z
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int)))))))
  in
  let mant =
    Z.coq_land z
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int))))))))))))))))))))))
  in
  (&&) (Z.eqb exp Big_int_Z.zero_big_int)
    (negb (Z.eqb mant Big_int_Z.zero_big_int))

(** val is_negative_f32 : float32 -> bool **)

let is_negative_f32 = function
| Binary.B754_zero s -> s
| Binary.B754_infinity s -> s
| Binary.B754_nan (s, _) -> s
| Binary.B754_finite (s, _, _) -> s

(** val float32_beq : float32 -> float32 -> bool **)

let float32_beq f1 f2 =
  Z.eqb (bits_of_b32 f1) (bits_of_b32 f2)

(** val ieee_sign : Big_int_Z.big_int -> bool **)

let ieee_sign z =
  Z.testbit z
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))))

(** val ieee_exp : Big_int_Z.big_int -> Big_int_Z.big_int **)

let ieee_exp z =
  Z.coq_land
    (Z.shiftr z
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)))))))

(** val ieee_mant : Big_int_Z.big_int -> Big_int_Z.big_int **)

let ieee_mant z =
  Z.coq_land z
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))))))))))))))))))))))

(** val ieee_full_mant : Big_int_Z.big_int -> Big_int_Z.big_int **)

let ieee_full_mant z =
  let exp = ieee_exp z in
  let mant = ieee_mant z in
  if Z.eqb exp Big_int_Z.zero_big_int
  then mant
  else Z.coq_lor mant (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
         Big_int_Z.unit_big_int)))))))))))))))))))))))

(** val ieee_eff_exp : Big_int_Z.big_int -> Big_int_Z.big_int **)

let ieee_eff_exp z =
  let exp = ieee_exp z in
  if Z.eqb exp Big_int_Z.zero_big_int
  then Big_int_Z.minus_big_int (Big_int_Z.mult_int_big_int 2
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         Big_int_Z.unit_big_int))))))
  else Z.sub exp
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         Big_int_Z.unit_big_int))))))

(** val is_addsub_exact_bits : coq_BitVec -> bv -> bv -> bool **)

let is_addsub_exact_bits bV a b =
  let za =
    bV.bv_to_Z (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) a
  in
  let zb =
    bV.bv_to_Z (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) b
  in
  let ea = ieee_exp za in
  let eb = ieee_exp zb in
  let ma = ieee_mant za in
  let mb = ieee_mant zb in
  if (&&) (Z.eqb ea Big_int_Z.zero_big_int) (Z.eqb ma Big_int_Z.zero_big_int)
  then true
  else if (&&) (Z.eqb eb Big_int_Z.zero_big_int)
            (Z.eqb mb Big_int_Z.zero_big_int)
       then true
       else if Z.eqb ea
                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                 Big_int_Z.unit_big_int)))))))
            then false
            else if Z.eqb eb
                      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                      Big_int_Z.unit_big_int)))))))
                 then false
                 else let full_ma = ieee_full_mant za in
                      let full_mb = ieee_full_mant zb in
                      let eff_ea = ieee_eff_exp za in
                      let eff_eb = ieee_eff_exp zb in
                      let exp_diff = Z.sub eff_ea eff_eb in
                      let abs_diff = Z.abs exp_diff in
                      if Z.geb abs_diff
                           ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                           (Big_int_Z.mult_int_big_int 2
                           (Big_int_Z.mult_int_big_int 2
                           ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                           Big_int_Z.unit_big_int))))
                      then false
                      else if Z.eqb abs_diff Big_int_Z.zero_big_int
                           then let sa = ieee_sign za in
                                let sb = ieee_sign zb in
                                if eqb sa sb
                                then let sum = Z.add full_ma full_mb in
                                     if Z.geb sum
                                          (Z.shiftl Big_int_Z.unit_big_int
                                            (Big_int_Z.mult_int_big_int 2
                                            (Big_int_Z.mult_int_big_int 2
                                            (Big_int_Z.mult_int_big_int 2
                                            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                            Big_int_Z.unit_big_int)))))
                                     then Z.eqb
                                            (Z.coq_land sum
                                              Big_int_Z.unit_big_int)
                                            Big_int_Z.zero_big_int
                                     else true
                                else true
                           else let mask =
                                  Z.sub
                                    (Z.shiftl Big_int_Z.unit_big_int abs_diff)
                                    Big_int_Z.unit_big_int
                                in
                                if Z.geb exp_diff Big_int_Z.zero_big_int
                                then let bits_lost = Z.coq_land full_mb mask
                                     in
                                     if negb
                                          (Z.eqb bits_lost
                                            Big_int_Z.zero_big_int)
                                     then false
                                     else let mb_shifted =
                                            Z.shiftr full_mb abs_diff
                                          in
                                          let sa = ieee_sign za in
                                          let sb = ieee_sign zb in
                                          if eqb sa sb
                                          then let sum =
                                                 Z.add full_ma mb_shifted
                                               in
                                               if Z.geb sum
                                                    (Z.shiftl
                                                      Big_int_Z.unit_big_int
                                                      (Big_int_Z.mult_int_big_int 2
                                                      (Big_int_Z.mult_int_big_int 2
                                                      (Big_int_Z.mult_int_big_int 2
                                                      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                      Big_int_Z.unit_big_int)))))
                                               then Z.eqb
                                                      (Z.coq_land sum
                                                        Big_int_Z.unit_big_int)
                                                      Big_int_Z.zero_big_int
                                               else true
                                          else true
                                else let bits_lost = Z.coq_land full_ma mask
                                     in
                                     if negb
                                          (Z.eqb bits_lost
                                            Big_int_Z.zero_big_int)
                                     then false
                                     else let ma_shifted =
                                            Z.shiftr full_ma abs_diff
                                          in
                                          let sa = ieee_sign za in
                                          let sb = ieee_sign zb in
                                          if eqb sa sb
                                          then let sum =
                                                 Z.add ma_shifted full_mb
                                               in
                                               if Z.geb sum
                                                    (Z.shiftl
                                                      Big_int_Z.unit_big_int
                                                      (Big_int_Z.mult_int_big_int 2
                                                      (Big_int_Z.mult_int_big_int 2
                                                      (Big_int_Z.mult_int_big_int 2
                                                      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                      Big_int_Z.unit_big_int)))))
                                               then Z.eqb
                                                      (Z.coq_land sum
                                                        Big_int_Z.unit_big_int)
                                                      Big_int_Z.zero_big_int
                                               else true
                                          else true

(** val is_add_exact : coq_BitVec -> float32 -> float32 -> float32 -> bool **)

let is_add_exact bV fa fb result =
  if is_zero_f32 fa
  then true
  else if is_zero_f32 fb
       then true
       else if negb (is_finite prec emax result)
            then false
            else is_addsub_exact_bits bV (float32_to_bv bV fa)
                   (float32_to_bv bV fb)

(** val is_sub_exact : coq_BitVec -> float32 -> float32 -> float32 -> bool **)

let is_sub_exact bV fa fb result =
  if is_zero_f32 fa
  then true
  else if is_zero_f32 fb
       then true
       else if negb (is_finite prec emax result)
            then false
            else let b_bits = float32_to_bv bV fb in
                 let b_negated =
                   bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     Big_int_Z.unit_big_int)))))
                     (Z.coq_lxor
                       (bV.bv_to_Z (Big_int_Z.mult_int_big_int 2
                         (Big_int_Z.mult_int_big_int 2
                         (Big_int_Z.mult_int_big_int 2
                         (Big_int_Z.mult_int_big_int 2
                         (Big_int_Z.mult_int_big_int 2
                         Big_int_Z.unit_big_int))))) b_bits)
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       (Big_int_Z.mult_int_big_int 2
                       Big_int_Z.unit_big_int))))))))))))))))))))))))))))))))
                 in
                 is_addsub_exact_bits bV (float32_to_bv bV fa) b_negated

(** val is_mul_exact_bits : coq_BitVec -> bv -> bv -> bool **)

let is_mul_exact_bits bV a b =
  let za =
    bV.bv_to_Z (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) a
  in
  let zb =
    bV.bv_to_Z (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) b
  in
  let ea = ieee_exp za in
  let eb = ieee_exp zb in
  let ma = ieee_mant za in
  let mb = ieee_mant zb in
  if (&&) (Z.eqb ea Big_int_Z.zero_big_int) (Z.eqb ma Big_int_Z.zero_big_int)
  then true
  else if (&&) (Z.eqb eb Big_int_Z.zero_big_int)
            (Z.eqb mb Big_int_Z.zero_big_int)
       then true
       else if Z.eqb ea
                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                 Big_int_Z.unit_big_int)))))))
            then false
            else if Z.eqb eb
                      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                      Big_int_Z.unit_big_int)))))))
                 then false
                 else let full_ma = ieee_full_mant za in
                      let full_mb = ieee_full_mant zb in
                      let product = Z.mul full_ma full_mb in
                      if Z.geb product
                           (Z.shiftl Big_int_Z.unit_big_int
                             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                             (Big_int_Z.mult_int_big_int 2
                             Big_int_Z.unit_big_int))))))
                      then let round_bits =
                             Z.coq_land product
                               (Z.sub
                                 (Z.shiftl Big_int_Z.unit_big_int
                                   (Big_int_Z.mult_int_big_int 2
                                   (Big_int_Z.mult_int_big_int 2
                                   (Big_int_Z.mult_int_big_int 2
                                   ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                   Big_int_Z.unit_big_int)))))
                                 Big_int_Z.unit_big_int)
                           in
                           Z.eqb round_bits Big_int_Z.zero_big_int
                      else let round_bits =
                             Z.coq_land product
                               (Z.sub
                                 (Z.shiftl Big_int_Z.unit_big_int
                                   ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                   ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                   ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                   (Big_int_Z.mult_int_big_int 2
                                   Big_int_Z.unit_big_int)))))
                                 Big_int_Z.unit_big_int)
                           in
                           Z.eqb round_bits Big_int_Z.zero_big_int

(** val is_mul_exact : coq_BitVec -> float32 -> float32 -> float32 -> bool **)

let is_mul_exact bV fa fb result =
  if is_zero_f32 fa
  then true
  else if is_zero_f32 fb
       then true
       else if negb (is_finite prec emax result)
            then false
            else if is_zero_f32 result
                 then false
                 else is_mul_exact_bits bV (float32_to_bv bV fa)
                        (float32_to_bv bV fb)

(** val is_div_exact_bits : coq_BitVec -> bv -> bv -> bool **)

let is_div_exact_bits bV a b =
  let za =
    bV.bv_to_Z (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) a
  in
  let zb =
    bV.bv_to_Z (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) b
  in
  let ea = ieee_exp za in
  let eb = ieee_exp zb in
  let ma = ieee_mant za in
  let mb = ieee_mant zb in
  if (&&) (Z.eqb ea Big_int_Z.zero_big_int) (Z.eqb ma Big_int_Z.zero_big_int)
  then true
  else if Z.eqb ea
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            Big_int_Z.unit_big_int)))))))
       then false
       else if Z.eqb eb
                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                 Big_int_Z.unit_big_int)))))))
            then true
            else if (&&) (Z.eqb eb Big_int_Z.zero_big_int)
                      (Z.eqb mb Big_int_Z.zero_big_int)
                 then false
                 else let full_ma = ieee_full_mant za in
                      let full_mb = ieee_full_mant zb in
                      let scaled_ma =
                        Z.shiftl full_ma (Big_int_Z.mult_int_big_int 2
                          (Big_int_Z.mult_int_big_int 2
                          (Big_int_Z.mult_int_big_int 2
                          ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                          Big_int_Z.unit_big_int))))
                      in
                      let remainder = Z.modulo scaled_ma full_mb in
                      Z.eqb remainder Big_int_Z.zero_big_int

(** val is_div_exact : coq_BitVec -> float32 -> float32 -> float32 -> bool **)

let is_div_exact bV fa fb result =
  if is_inf_f32 fb
  then true
  else if (&&) (is_zero_f32 fa) (negb (is_zero_f32 fb))
       then true
       else if negb (is_finite prec emax result)
            then false
            else if is_zero_f32 result
                 then false
                 else is_div_exact_bits bV (float32_to_bv bV fa)
                        (float32_to_bv bV fb)

(** val isqrt_aux :
    Big_int_Z.big_int -> Big_int_Z.big_int -> int -> Big_int_Z.big_int **)

let rec isqrt_aux n guess fuel =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> guess)
    (fun fuel' ->
    let next =
      Z.div (Z.add guess (Z.div n guess)) (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int)
    in
    if Z.eqb next guess then guess else isqrt_aux n next fuel')
    fuel

(** val isqrt : Big_int_Z.big_int -> Big_int_Z.big_int **)

let isqrt n =
  if Z.leb n Big_int_Z.zero_big_int
  then Big_int_Z.zero_big_int
  else isqrt_aux n n (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         (Stdlib.Int.succ (Stdlib.Int.succ (Stdlib.Int.succ
         0))))))))))))))))))))))))))))))))))))))))))))))))))

(** val is_sqrt_exact_bits : coq_BitVec -> bv -> bool **)

let is_sqrt_exact_bits bV a =
  let za =
    bV.bv_to_Z (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) a
  in
  let ea = ieee_exp za in
  let ma = ieee_mant za in
  if (&&) (Z.eqb ea Big_int_Z.zero_big_int) (Z.eqb ma Big_int_Z.zero_big_int)
  then true
  else if Z.eqb ea
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            Big_int_Z.unit_big_int)))))))
       then Z.eqb ma Big_int_Z.zero_big_int
       else let sign = ieee_sign za in
            if sign
            then false
            else let full_ma = ieee_full_mant za in
                 let eff_ea = ieee_eff_exp za in
                 let adjusted_ma =
                   if Z.odd eff_ea
                   then Z.shiftl full_ma Big_int_Z.unit_big_int
                   else full_ma
                 in
                 let scaled_ma =
                   Z.shiftl adjusted_ma
                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                     (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))
                 in
                 let sqrt_val = isqrt scaled_ma in
                 Z.eqb (Z.mul sqrt_val sqrt_val) scaled_ma

(** val is_sqrt_exact : coq_BitVec -> float32 -> float32 -> bool **)

let is_sqrt_exact bV fa result =
  if is_zero_f32 fa
  then true
  else if is_inf_f32 fa
       then true
       else if negb (is_finite prec emax result)
            then false
            else is_sqrt_exact_bits bV (float32_to_bv bV fa)

(** val is_fma_exact :
    coq_BitVec -> float32 -> float32 -> float32 -> float32 -> bool **)

let is_fma_exact bV fa fb fc result =
  if (||) (is_zero_f32 fa) (is_zero_f32 fb)
  then float32_beq result fc
  else if is_zero_f32 fc
       then is_mul_exact bV fa fb result
       else if negb (is_finite prec emax result)
            then false
            else let prod =
                   Binary.coq_Bmult prec emax nan_handler Coq_mode_NE fa fb
                 in
                 let sum =
                   Binary.coq_Bplus prec emax nan_handler Coq_mode_NE prod fc
                 in
                 if negb (float32_beq result sum)
                 then false
                 else (&&) (is_mul_exact bV fa fb prod)
                        (is_add_exact bV prod fc result)

(** val compute_add_flags :
    coq_BitVec -> float32 -> float32 -> float32 -> bool -> fp_flags **)

let compute_add_flags bV fa fb result is_sub =
  let nv_snan = (||) (is_snan_f32 fa) (is_snan_f32 fb) in
  let nv_inf =
    if (&&) (is_inf_f32 fa) (is_inf_f32 fb)
    then if is_sub
         then eqb (is_negative_f32 fa) (is_negative_f32 fb)
         else xorb (is_negative_f32 fa) (is_negative_f32 fb)
    else false
  in
  let nv0 = (||) nv_snan nv_inf in
  let of_flag =
    (&&) ((&&) (is_finite prec emax fa) (is_finite prec emax fb))
      (is_inf_f32 result)
  in
  let uf0 = is_subnormal_f32 result in
  let is_exact =
    if is_sub
    then is_sub_exact bV fa fb result
    else is_add_exact bV fa fb result
  in
  let nx0 = (&&) (negb nv0) ((||) ((||) of_flag uf0) (negb is_exact)) in
  { nv = nv0; dz = false; coq_of = of_flag; uf = uf0; nx = nx0 }

(** val fadd_s : coq_BitVec -> bv -> bv -> rounding_mode -> fp_result **)

let fadd_s bV a b rm =
  let fa = bv_to_float32 bV a in
  let fb = bv_to_float32 bV b in
  let mode0 = rm_to_flocq rm in
  let result = Binary.coq_Bplus prec emax nan_handler mode0 fa fb in
  let flags = compute_add_flags bV fa fb result false in
  ((float32_to_bv bV result), flags)

(** val fsub_s : coq_BitVec -> bv -> bv -> rounding_mode -> fp_result **)

let fsub_s bV a b rm =
  let fa = bv_to_float32 bV a in
  let fb = bv_to_float32 bV b in
  let mode0 = rm_to_flocq rm in
  let result = Binary.coq_Bminus prec emax nan_handler mode0 fa fb in
  let flags = compute_add_flags bV fa fb result true in
  ((float32_to_bv bV result), flags)

(** val compute_mul_flags :
    coq_BitVec -> float32 -> float32 -> float32 -> fp_flags **)

let compute_mul_flags bV fa fb result =
  let nv_snan = (||) (is_snan_f32 fa) (is_snan_f32 fb) in
  let nv_zero_inf =
    (||) ((&&) (is_zero_f32 fa) (is_inf_f32 fb))
      ((&&) (is_inf_f32 fa) (is_zero_f32 fb))
  in
  let nv0 = (||) nv_snan nv_zero_inf in
  let of_flag =
    (&&) ((&&) (is_finite prec emax fa) (is_finite prec emax fb))
      (is_inf_f32 result)
  in
  let uf0 = is_subnormal_f32 result in
  let is_exact = is_mul_exact bV fa fb result in
  let nx0 = (&&) (negb nv0) ((||) ((||) of_flag uf0) (negb is_exact)) in
  { nv = nv0; dz = false; coq_of = of_flag; uf = uf0; nx = nx0 }

(** val fmul_s : coq_BitVec -> bv -> bv -> rounding_mode -> fp_result **)

let fmul_s bV a b rm =
  let fa = bv_to_float32 bV a in
  let fb = bv_to_float32 bV b in
  let mode0 = rm_to_flocq rm in
  let result = Binary.coq_Bmult prec emax nan_handler mode0 fa fb in
  let flags = compute_mul_flags bV fa fb result in
  ((float32_to_bv bV result), flags)

(** val compute_div_flags :
    coq_BitVec -> float32 -> float32 -> float32 -> fp_flags **)

let compute_div_flags bV fa fb result =
  let nv_snan = (||) (is_snan_f32 fa) (is_snan_f32 fb) in
  let nv_special =
    (||) ((&&) (is_zero_f32 fa) (is_zero_f32 fb))
      ((&&) (is_inf_f32 fa) (is_inf_f32 fb))
  in
  let nv0 = (||) nv_snan nv_special in
  let dz0 =
    (&&) ((&&) (is_finite prec emax fa) (negb (is_zero_f32 fa)))
      (is_zero_f32 fb)
  in
  let of_flag =
    (&&)
      ((&&) ((&&) (is_finite prec emax fa) (is_finite prec emax fb))
        (negb (is_zero_f32 fb)))
      (is_inf_f32 result)
  in
  let uf0 = is_subnormal_f32 result in
  let is_exact = is_div_exact bV fa fb result in
  let nx0 =
    (&&) ((&&) (negb nv0) (negb dz0))
      ((||) ((||) of_flag uf0) (negb is_exact))
  in
  { nv = nv0; dz = dz0; coq_of = of_flag; uf = uf0; nx = nx0 }

(** val fdiv_s : coq_BitVec -> bv -> bv -> rounding_mode -> fp_result **)

let fdiv_s bV a b rm =
  let fa = bv_to_float32 bV a in
  let fb = bv_to_float32 bV b in
  let mode0 = rm_to_flocq rm in
  let result = Binary.coq_Bdiv prec emax nan_handler mode0 fa fb in
  let flags = compute_div_flags bV fa fb result in
  ((float32_to_bv bV result), flags)

(** val compute_sqrt_flags : coq_BitVec -> float32 -> float32 -> fp_flags **)

let compute_sqrt_flags bV fa result =
  let nv_snan = is_snan_f32 fa in
  let nv_neg =
    (&&) ((&&) (is_finite prec emax fa) (is_negative_f32 fa))
      (negb (is_zero_f32 fa))
  in
  let nv0 = (||) nv_snan nv_neg in
  let uf0 = is_subnormal_f32 result in
  let is_exact = is_sqrt_exact bV fa result in
  let nx0 = (&&) (negb nv0) ((||) uf0 (negb is_exact)) in
  { nv = nv0; dz = false; coq_of = false; uf = uf0; nx = nx0 }

(** val fsqrt_s : coq_BitVec -> bv -> rounding_mode -> fp_result **)

let fsqrt_s bV a rm =
  let fa = bv_to_float32 bV a in
  let mode0 = rm_to_flocq rm in
  let result = Binary.coq_Bsqrt prec emax nan_handler_unary mode0 fa in
  let flags = compute_sqrt_flags bV fa result in
  ((float32_to_bv bV result), flags)

(** val compute_fma_flags :
    coq_BitVec -> float32 -> float32 -> float32 -> float32 -> fp_flags **)

let compute_fma_flags bV fa fb fc result =
  let nv_snan = (||) ((||) (is_snan_f32 fa) (is_snan_f32 fb)) (is_snan_f32 fc)
  in
  let nv_zero_inf =
    (||) ((&&) (is_zero_f32 fa) (is_inf_f32 fb))
      ((&&) (is_inf_f32 fa) (is_zero_f32 fb))
  in
  let mul_inf = (||) (is_inf_f32 fa) (is_inf_f32 fb) in
  let nv_add_inf = (&&) mul_inf (is_inf_f32 fc) in
  let nv0 = (||) ((||) nv_snan nv_zero_inf) nv_add_inf in
  let of_flag =
    (&&)
      ((&&) ((&&) (is_finite prec emax fa) (is_finite prec emax fb))
        (is_finite prec emax fc))
      (is_inf_f32 result)
  in
  let uf0 = is_subnormal_f32 result in
  let is_exact = is_fma_exact bV fa fb fc result in
  let nx0 = (&&) (negb nv0) ((||) ((||) of_flag uf0) (negb is_exact)) in
  { nv = nv0; dz = false; coq_of = of_flag; uf = uf0; nx = nx0 }

(** val fmadd_s :
    coq_BitVec -> bv -> bv -> bv -> rounding_mode -> fp_result **)

let fmadd_s bV a b c rm =
  let fa = bv_to_float32 bV a in
  let fb = bv_to_float32 bV b in
  let fc = bv_to_float32 bV c in
  let mode0 = rm_to_flocq rm in
  let result = Binary.coq_Bfma prec emax nan_handler_ternary mode0 fa fb fc in
  let flags = compute_fma_flags bV fa fb fc result in
  ((float32_to_bv bV result), flags)

(** val fmsub_s :
    coq_BitVec -> bv -> bv -> bv -> rounding_mode -> fp_result **)

let fmsub_s bV a b c rm =
  let fa = bv_to_float32 bV a in
  let fb = bv_to_float32 bV b in
  let fc = bv_to_float32 bV c in
  let neg_c = coq_Bopp prec emax nan_handler_unary fc in
  let mode0 = rm_to_flocq rm in
  let result = Binary.coq_Bfma prec emax nan_handler_ternary mode0 fa fb neg_c
  in
  let flags = compute_fma_flags bV fa fb neg_c result in
  ((float32_to_bv bV result), flags)

(** val fnmadd_s :
    coq_BitVec -> bv -> bv -> bv -> rounding_mode -> fp_result **)

let fnmadd_s bV a b c rm =
  let fa = bv_to_float32 bV a in
  let fb = bv_to_float32 bV b in
  let fc = bv_to_float32 bV c in
  let neg_a = coq_Bopp prec emax nan_handler_unary fa in
  let neg_c = coq_Bopp prec emax nan_handler_unary fc in
  let mode0 = rm_to_flocq rm in
  let result =
    Binary.coq_Bfma prec emax nan_handler_ternary mode0 neg_a fb neg_c
  in
  let flags = compute_fma_flags bV neg_a fb neg_c result in
  ((float32_to_bv bV result), flags)

(** val fnmsub_s :
    coq_BitVec -> bv -> bv -> bv -> rounding_mode -> fp_result **)

let fnmsub_s bV a b c rm =
  let fa = bv_to_float32 bV a in
  let fb = bv_to_float32 bV b in
  let fc = bv_to_float32 bV c in
  let neg_a = coq_Bopp prec emax nan_handler_unary fa in
  let mode0 = rm_to_flocq rm in
  let result = Binary.coq_Bfma prec emax nan_handler_ternary mode0 neg_a fb fc
  in
  let flags = compute_fma_flags bV neg_a fb fc result in
  ((float32_to_bv bV result), flags)

(** val nv_flag : fp_flags **)

let nv_flag =
  { nv = true; dz = false; coq_of = false; uf = false; nx = false }

(** val fmin_s : coq_BitVec -> bv -> bv -> fp_result **)

let fmin_s bV a b =
  let fa = bv_to_float32 bV a in
  let fb = bv_to_float32 bV b in
  let nv0 = (||) (is_snan_f32 fa) (is_snan_f32 fb) in
  let flags = if nv0 then nv_flag else no_flags in
  if is_nan_f32 fa
  then if is_nan_f32 fb
       then ((float32_to_bv bV canonical_nan), flags)
       else (b, flags)
  else if is_nan_f32 fb
       then (a, flags)
       else (match Binary.coq_Bcompare prec emax fa fb with
             | Some c ->
               (match c with
                | Eq ->
                  if is_negative_f32 fa
                  then (a, flags)
                  else if is_negative_f32 fb then (b, flags) else (a, flags)
                | Lt -> (a, flags)
                | Gt -> (b, flags))
             | None -> ((float32_to_bv bV canonical_nan), flags))

(** val fmax_s : coq_BitVec -> bv -> bv -> fp_result **)

let fmax_s bV a b =
  let fa = bv_to_float32 bV a in
  let fb = bv_to_float32 bV b in
  let nv0 = (||) (is_snan_f32 fa) (is_snan_f32 fb) in
  let flags = if nv0 then nv_flag else no_flags in
  if is_nan_f32 fa
  then if is_nan_f32 fb
       then ((float32_to_bv bV canonical_nan), flags)
       else (b, flags)
  else if is_nan_f32 fb
       then (a, flags)
       else (match Binary.coq_Bcompare prec emax fa fb with
             | Some c ->
               (match c with
                | Eq -> if is_negative_f32 fa then (b, flags) else (a, flags)
                | Lt -> (b, flags)
                | Gt -> (a, flags))
             | None -> ((float32_to_bv bV canonical_nan), flags))

(** val fsgnj_s : coq_BitVec -> bv -> bv -> bv **)

let fsgnj_s bV a b =
  let sign_mask =
    bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      Big_int_Z.unit_big_int)))))
      (Z.shiftl Big_int_Z.unit_big_int
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int)))))
  in
  let mag_mask =
    bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      Big_int_Z.unit_big_int)))))
      (Z.ones
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int)))))
  in
  let a_mag =
    bV.bv_and (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) a mag_mask
  in
  let b_sign =
    bV.bv_and (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) b sign_mask
  in
  bV.bv_or (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) a_mag b_sign

(** val fsgnjn_s : coq_BitVec -> bv -> bv -> bv **)

let fsgnjn_s bV a b =
  let sign_mask =
    bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      Big_int_Z.unit_big_int)))))
      (Z.shiftl Big_int_Z.unit_big_int
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int)))))
  in
  let mag_mask =
    bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      Big_int_Z.unit_big_int)))))
      (Z.ones
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int)))))
  in
  let a_mag =
    bV.bv_and (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) a mag_mask
  in
  let b_sign =
    bV.bv_and (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) b sign_mask
  in
  let neg_sign =
    bV.bv_xor (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) b_sign
      sign_mask
  in
  bV.bv_or (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) a_mag neg_sign

(** val fsgnjx_s : coq_BitVec -> bv -> bv -> bv **)

let fsgnjx_s bV a b =
  let sign_mask =
    bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      Big_int_Z.unit_big_int)))))
      (Z.shiftl Big_int_Z.unit_big_int
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int)))))
  in
  let mag_mask =
    bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      Big_int_Z.unit_big_int)))))
      (Z.ones
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int)))))
  in
  let a_mag =
    bV.bv_and (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) a mag_mask
  in
  let a_sign =
    bV.bv_and (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) a sign_mask
  in
  let b_sign =
    bV.bv_and (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) b sign_mask
  in
  let xor_sign =
    bV.bv_xor (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) a_sign b_sign
  in
  bV.bv_or (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) a_mag xor_sign

(** val feq_s : coq_BitVec -> bv -> bv -> fp_result **)

let feq_s bV a b =
  let fa = bv_to_float32 bV a in
  let fb = bv_to_float32 bV b in
  let nv0 = (||) (is_snan_f32 fa) (is_snan_f32 fb) in
  let flags = if nv0 then nv_flag else no_flags in
  let result = Binary.coq_Bcompare prec emax fa fb in
  (match result with
   | Some c ->
     (match c with
      | Eq ->
        ((bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
           (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
           (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
           Big_int_Z.unit_big_int))))) Big_int_Z.unit_big_int),
          flags)
      | _ ->
        ((bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
           (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
           (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
           Big_int_Z.unit_big_int))))) Big_int_Z.zero_big_int),
          flags))
   | None ->
     ((bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int))))) Big_int_Z.zero_big_int),
       flags))

(** val flt_s : coq_BitVec -> bv -> bv -> fp_result **)

let flt_s bV a b =
  let fa = bv_to_float32 bV a in
  let fb = bv_to_float32 bV b in
  let nv0 = (||) (is_nan_f32 fa) (is_nan_f32 fb) in
  let flags = if nv0 then nv_flag else no_flags in
  let result = Binary.coq_Bcompare prec emax fa fb in
  (match result with
   | Some c ->
     (match c with
      | Lt ->
        ((bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
           (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
           (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
           Big_int_Z.unit_big_int))))) Big_int_Z.unit_big_int),
          flags)
      | _ ->
        ((bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
           (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
           (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
           Big_int_Z.unit_big_int))))) Big_int_Z.zero_big_int),
          flags))
   | None ->
     ((bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int))))) Big_int_Z.zero_big_int),
       flags))

(** val fle_s : coq_BitVec -> bv -> bv -> fp_result **)

let fle_s bV a b =
  let fa = bv_to_float32 bV a in
  let fb = bv_to_float32 bV b in
  let nv0 = (||) (is_nan_f32 fa) (is_nan_f32 fb) in
  let flags = if nv0 then nv_flag else no_flags in
  let result = Binary.coq_Bcompare prec emax fa fb in
  (match result with
   | Some c ->
     (match c with
      | Gt ->
        ((bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
           (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
           (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
           Big_int_Z.unit_big_int))))) Big_int_Z.zero_big_int),
          flags)
      | _ ->
        ((bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
           (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
           (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
           Big_int_Z.unit_big_int))))) Big_int_Z.unit_big_int),
          flags))
   | None ->
     ((bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int))))) Big_int_Z.zero_big_int),
       flags))

(** val is_finite_f32 : float32 -> bool **)

let is_finite_f32 f =
  is_finite prec emax f

(** val is_f2i_exact : float32 -> Big_int_Z.big_int -> bool **)

let is_f2i_exact fa z =
  let z_as_float =
    Binary.binary_normalize prec emax Coq_mode_NE z Big_int_Z.zero_big_int
      false
  in
  float32_beq fa z_as_float

(** val fcvt_w_s : coq_BitVec -> bv -> rounding_mode -> fp_result **)

let fcvt_w_s bV a rm =
  let fa = bv_to_float32 bV a in
  let min_val =
    Z.opp
      (Z.shiftl Big_int_Z.unit_big_int
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int)))))
  in
  let max_val =
    Z.sub
      (Z.shiftl Big_int_Z.unit_big_int
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int)))))
      Big_int_Z.unit_big_int
  in
  if is_finite_f32 fa
  then let z = float32_to_int fa rm in
       if Z.ltb z min_val
       then ((bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
               (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
               (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
               Big_int_Z.unit_big_int))))) min_val),
              { nv = true; dz = false; coq_of = false; uf = false; nx =
              false })
       else if Z.gtb z max_val
            then ((bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
                    max_val),
                   { nv = true; dz = false; coq_of = false; uf = false; nx =
                   false })
            else let nx0 = negb (is_f2i_exact fa z) in
                 ((bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
                    z),
                 { nv = false; dz = false; coq_of = false; uf = false; nx =
                 nx0 })
  else if is_nan_f32 fa
       then ((bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
               (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
               (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
               Big_int_Z.unit_big_int))))) max_val),
              { nv = true; dz = false; coq_of = false; uf = false; nx =
              false })
       else if is_negative_f32 fa
            then ((bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
                    min_val),
                   { nv = true; dz = false; coq_of = false; uf = false; nx =
                   false })
            else ((bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
                    max_val),
                   { nv = true; dz = false; coq_of = false; uf = false; nx =
                   false })

(** val fcvt_wu_s : coq_BitVec -> bv -> rounding_mode -> fp_result **)

let fcvt_wu_s bV a rm =
  let fa = bv_to_float32 bV a in
  let max_val =
    Z.sub
      (Z.shiftl Big_int_Z.unit_big_int (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int))))))
      Big_int_Z.unit_big_int
  in
  if is_finite_f32 fa
  then let z = float32_to_int fa rm in
       if Z.ltb z Big_int_Z.zero_big_int
       then ((bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
               (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
               (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
               Big_int_Z.unit_big_int))))) Big_int_Z.zero_big_int),
              { nv = true; dz = false; coq_of = false; uf = false; nx =
              false })
       else if Z.gtb z max_val
            then ((bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
                    max_val),
                   { nv = true; dz = false; coq_of = false; uf = false; nx =
                   false })
            else let nx0 = negb (is_f2i_exact fa z) in
                 ((bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
                    z),
                 { nv = false; dz = false; coq_of = false; uf = false; nx =
                 nx0 })
  else if is_nan_f32 fa
       then ((bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
               (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
               (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
               Big_int_Z.unit_big_int))))) max_val),
              { nv = true; dz = false; coq_of = false; uf = false; nx =
              false })
       else if is_negative_f32 fa
            then ((bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
                    Big_int_Z.zero_big_int),
                   { nv = true; dz = false; coq_of = false; uf = false; nx =
                   false })
            else ((bV.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2
                    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
                    max_val),
                   { nv = true; dz = false; coq_of = false; uf = false; nx =
                   false })

(** val fcvt_s_w : coq_BitVec -> bv -> rounding_mode -> fp_result **)

let fcvt_s_w bV a rm =
  let z_unsigned =
    bV.bv_to_Z (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) a
  in
  let z =
    if Z.testbit z_unsigned
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         Big_int_Z.unit_big_int))))
    then Z.sub z_unsigned
           (Z.shiftl Big_int_Z.unit_big_int (Big_int_Z.mult_int_big_int 2
             (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
             (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
             Big_int_Z.unit_big_int))))))
    else z_unsigned
  in
  let mode0 = rm_to_flocq rm in
  let szero = Z.ltb z Big_int_Z.zero_big_int in
  let result =
    Binary.binary_normalize prec emax mode0 z Big_int_Z.zero_big_int szero
  in
  mk_result bV (float32_to_bv bV result)

(** val fcvt_s_wu : coq_BitVec -> bv -> rounding_mode -> fp_result **)

let fcvt_s_wu bV a rm =
  let z =
    bV.bv_to_Z (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) a
  in
  let mode0 = rm_to_flocq rm in
  let result =
    Binary.binary_normalize prec emax mode0 z Big_int_Z.zero_big_int false
  in
  mk_result bV (float32_to_bv bV result)

(** val fcvt_l_s : coq_BitVec -> bv -> rounding_mode -> bv * fp_flags **)

let fcvt_l_s = (fun _bV a _ ->
    let a_z : Big_int_Z.big_int = Obj.magic a in
    let fbits = Big_int_Z.int32_of_big_int a_z in
    let fval = Int32.float_of_bits fbits in
    let result =
      if Float.is_nan fval then Big_int_Z.big_int_of_int64 Int64.max_int
      else if fval >= 9223372036854775807.0 then Big_int_Z.big_int_of_int64 Int64.max_int
      else if fval <= -9223372036854775808.0 then Big_int_Z.big_int_of_int64 Int64.min_int
      else Big_int_Z.big_int_of_int64 (Int64.of_float fval)
    in
    (Obj.magic result, no_flags))

(** val fcvt_lu_s : coq_BitVec -> bv -> rounding_mode -> bv * fp_flags **)

let fcvt_lu_s = (fun _bV a _ ->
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
    (Obj.magic result, no_flags))

(** val fcvt_s_l : coq_BitVec -> bv -> rounding_mode -> fp_result **)

let fcvt_s_l = (fun bV a _ ->
    let a_z : Big_int_Z.big_int = Obj.magic a in
    let i64 = Big_int_Z.int64_of_big_int a_z in
    let fval = Int64.to_float i64 in
    let bits = Int32.bits_of_float fval in
    mk_result bV (Obj.magic (Big_int_Z.big_int_of_int32 bits)))

(** val fcvt_s_lu : coq_BitVec -> bv -> rounding_mode -> fp_result **)

let fcvt_s_lu = (fun bV a _ ->
    let a_z : Big_int_Z.big_int = Obj.magic a in
    let fval = Big_int_Z.float_of_big_int a_z in
    let bits = Int32.bits_of_float fval in
    mk_result bV (Obj.magic (Big_int_Z.big_int_of_int32 bits)))
