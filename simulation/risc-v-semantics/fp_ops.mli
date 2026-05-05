open BinInt
open BinPos
open Binary
open BinarySingleNaN
open Bits
open Bool
open Datatypes
open Data

val prec : Big_int_Z.big_int

val emax : Big_int_Z.big_int

type float32 = binary32

val canonical_nan_pl : Big_int_Z.big_int

val canonical_nan : float32

val canonical_nan_sig : float32

val nan_handler : float32 -> float32 -> float32

val nan_handler_unary : float32 -> float32

val nan_handler_ternary : float32 -> float32 -> float32 -> float32

type rounding_mode =
| RNE
| RTZ
| RDN
| RUP
| RMM
| DYN

val rm_to_flocq : rounding_mode -> mode

val half_float : float32

val nan_handler_abs : float32 -> float32

val has_frac : float32 -> Big_int_Z.big_int -> bool

val get_sign : float32 -> bool

val float32_to_int : float32 -> rounding_mode -> Big_int_Z.big_int

type fp_flags = { nv : bool; dz : bool; coq_of : bool; uf : bool; nx : bool }

val no_flags : fp_flags

val bv_to_float32 : coq_BitVec -> bv -> float32

val float32_to_bv : coq_BitVec -> float32 -> bv

type fp_result = bv * fp_flags

val mk_result : coq_BitVec -> bv -> fp_result

val fclass_s : coq_BitVec -> bv -> bv

val is_nan_f32 : float32 -> bool

val is_snan_f32 : float32 -> bool

val is_inf_f32 : float32 -> bool

val is_zero_f32 : float32 -> bool

val is_subnormal_f32 : float32 -> bool

val is_negative_f32 : float32 -> bool

val float32_beq : float32 -> float32 -> bool

val ieee_sign : Big_int_Z.big_int -> bool

val ieee_exp : Big_int_Z.big_int -> Big_int_Z.big_int

val ieee_mant : Big_int_Z.big_int -> Big_int_Z.big_int

val ieee_full_mant : Big_int_Z.big_int -> Big_int_Z.big_int

val ieee_eff_exp : Big_int_Z.big_int -> Big_int_Z.big_int

val is_addsub_exact_bits : coq_BitVec -> bv -> bv -> bool

val is_add_exact : coq_BitVec -> float32 -> float32 -> float32 -> bool

val is_sub_exact : coq_BitVec -> float32 -> float32 -> float32 -> bool

val is_mul_exact_bits : coq_BitVec -> bv -> bv -> bool

val is_mul_exact : coq_BitVec -> float32 -> float32 -> float32 -> bool

val is_div_exact_bits : coq_BitVec -> bv -> bv -> bool

val is_div_exact : coq_BitVec -> float32 -> float32 -> float32 -> bool

val isqrt_aux :
  Big_int_Z.big_int -> Big_int_Z.big_int -> int -> Big_int_Z.big_int

val isqrt : Big_int_Z.big_int -> Big_int_Z.big_int

val is_sqrt_exact_bits : coq_BitVec -> bv -> bool

val is_sqrt_exact : coq_BitVec -> float32 -> float32 -> bool

val is_fma_exact :
  coq_BitVec -> float32 -> float32 -> float32 -> float32 -> bool

val compute_add_flags :
  coq_BitVec -> float32 -> float32 -> float32 -> bool -> fp_flags

val fadd_s : coq_BitVec -> bv -> bv -> rounding_mode -> fp_result

val fsub_s : coq_BitVec -> bv -> bv -> rounding_mode -> fp_result

val compute_mul_flags :
  coq_BitVec -> float32 -> float32 -> float32 -> fp_flags

val fmul_s : coq_BitVec -> bv -> bv -> rounding_mode -> fp_result

val compute_div_flags :
  coq_BitVec -> float32 -> float32 -> float32 -> fp_flags

val fdiv_s : coq_BitVec -> bv -> bv -> rounding_mode -> fp_result

val compute_sqrt_flags : coq_BitVec -> float32 -> float32 -> fp_flags

val fsqrt_s : coq_BitVec -> bv -> rounding_mode -> fp_result

val compute_fma_flags :
  coq_BitVec -> float32 -> float32 -> float32 -> float32 -> fp_flags

val fmadd_s : coq_BitVec -> bv -> bv -> bv -> rounding_mode -> fp_result

val fmsub_s : coq_BitVec -> bv -> bv -> bv -> rounding_mode -> fp_result

val fnmadd_s : coq_BitVec -> bv -> bv -> bv -> rounding_mode -> fp_result

val fnmsub_s : coq_BitVec -> bv -> bv -> bv -> rounding_mode -> fp_result

val nv_flag : fp_flags

val fmin_s : coq_BitVec -> bv -> bv -> fp_result

val fmax_s : coq_BitVec -> bv -> bv -> fp_result

val fsgnj_s : coq_BitVec -> bv -> bv -> bv

val fsgnjn_s : coq_BitVec -> bv -> bv -> bv

val fsgnjx_s : coq_BitVec -> bv -> bv -> bv

val feq_s : coq_BitVec -> bv -> bv -> fp_result

val flt_s : coq_BitVec -> bv -> bv -> fp_result

val fle_s : coq_BitVec -> bv -> bv -> fp_result

val is_finite_f32 : float32 -> bool

val is_f2i_exact : float32 -> Big_int_Z.big_int -> bool

val fcvt_w_s : coq_BitVec -> bv -> rounding_mode -> fp_result

val fcvt_wu_s : coq_BitVec -> bv -> rounding_mode -> fp_result

val fcvt_s_w : coq_BitVec -> bv -> rounding_mode -> fp_result

val fcvt_s_wu : coq_BitVec -> bv -> rounding_mode -> fp_result

val fcvt_l_s : coq_BitVec -> bv -> rounding_mode -> bv * fp_flags

val fcvt_lu_s : coq_BitVec -> bv -> rounding_mode -> bv * fp_flags

val fcvt_s_l : coq_BitVec -> bv -> rounding_mode -> fp_result

val fcvt_s_lu : coq_BitVec -> bv -> rounding_mode -> fp_result
