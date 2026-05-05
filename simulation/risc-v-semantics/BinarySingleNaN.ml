open BinInt
open BinPos
open Bool
open Datatypes
open Defs
open Operations
open Round
open SpecFloat
open Zaux

type binary_float =
| B754_zero of bool
| B754_infinity of bool
| B754_nan
| B754_finite of bool * Big_int_Z.big_int * Big_int_Z.big_int

(** val coq_SF2B :
    Big_int_Z.big_int -> Big_int_Z.big_int -> spec_float -> binary_float **)

let coq_SF2B _ _ = function
| S754_zero s -> B754_zero s
| S754_infinity s -> B754_infinity s
| S754_nan -> B754_nan
| S754_finite (s, m, e) -> B754_finite (s, m, e)

(** val coq_B2SF :
    Big_int_Z.big_int -> Big_int_Z.big_int -> binary_float -> spec_float **)

let coq_B2SF _ _ = function
| B754_zero s -> S754_zero s
| B754_infinity s -> S754_infinity s
| B754_nan -> S754_nan
| B754_finite (s, m, e) -> S754_finite (s, m, e)

(** val coq_Bsign :
    Big_int_Z.big_int -> Big_int_Z.big_int -> binary_float -> bool **)

let coq_Bsign _ _ = function
| B754_zero s -> s
| B754_infinity s -> s
| B754_nan -> false
| B754_finite (s, _, _) -> s

(** val coq_Bcompare :
    Big_int_Z.big_int -> Big_int_Z.big_int -> binary_float -> binary_float ->
    comparison option **)

let coq_Bcompare prec emax f1 f2 =
  coq_SFcompare (coq_B2SF prec emax f1) (coq_B2SF prec emax f2)

type mode =
| Coq_mode_NE
| Coq_mode_ZR
| Coq_mode_DN
| Coq_mode_UP
| Coq_mode_NA

(** val choice_mode :
    mode -> bool -> Big_int_Z.big_int -> location -> Big_int_Z.big_int **)

let choice_mode m sx mx lx =
  match m with
  | Coq_mode_NE -> cond_incr (round_N (negb (Z.even mx)) lx) mx
  | Coq_mode_ZR -> mx
  | Coq_mode_DN -> cond_incr (round_sign_DN sx lx) mx
  | Coq_mode_UP -> cond_incr (round_sign_UP sx lx) mx
  | Coq_mode_NA -> cond_incr (round_N true lx) mx

(** val overflow_to_inf : mode -> bool -> bool **)

let overflow_to_inf m s =
  match m with
  | Coq_mode_ZR -> false
  | Coq_mode_DN -> s
  | Coq_mode_UP -> negb s
  | _ -> true

(** val binary_overflow :
    Big_int_Z.big_int -> Big_int_Z.big_int -> mode -> bool -> spec_float **)

let binary_overflow prec emax m s =
  if overflow_to_inf m s
  then S754_infinity s
  else S754_finite (s,
         (Z.to_pos
           (Z.sub
             (Z.pow (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
               prec)
             Big_int_Z.unit_big_int)),
         (Z.sub emax prec))

(** val binary_fit_aux :
    Big_int_Z.big_int -> Big_int_Z.big_int -> mode -> bool ->
    Big_int_Z.big_int -> Big_int_Z.big_int -> spec_float **)

let binary_fit_aux prec emax mode0 sx mx ex =
  if Z.leb ex (Z.sub emax prec)
  then S754_finite (sx, mx, ex)
  else binary_overflow prec emax mode0 sx

(** val binary_round_aux :
    Big_int_Z.big_int -> Big_int_Z.big_int -> mode -> bool ->
    Big_int_Z.big_int -> Big_int_Z.big_int -> location -> spec_float **)

let binary_round_aux prec emax mode0 sx mx ex lx =
  let (mrs', e') = shr_fexp prec emax mx ex lx in
  let (mrs'', e'') =
    shr_fexp prec emax
      (choice_mode mode0 sx mrs'.shr_m (loc_of_shr_record mrs')) e'
      Coq_loc_Exact
  in
  ((fun fO fp fn z -> let s = Big_int_Z.sign_big_int z in
  if s = 0 then fO () else if s > 0 then fp z
  else fn (Big_int_Z.minus_big_int z))
     (fun _ -> S754_zero sx)
     (fun m -> binary_fit_aux prec emax mode0 sx m e'')
     (fun _ -> S754_nan)
     mrs''.shr_m)

(** val coq_Bmult :
    Big_int_Z.big_int -> Big_int_Z.big_int -> mode -> binary_float ->
    binary_float -> binary_float **)

let coq_Bmult prec emax m x y =
  match x with
  | B754_zero sx ->
    (match y with
     | B754_zero sy -> B754_zero (xorb sx sy)
     | B754_finite (sy, _, _) -> B754_zero (xorb sx sy)
     | _ -> B754_nan)
  | B754_infinity sx ->
    (match y with
     | B754_infinity sy -> B754_infinity (xorb sx sy)
     | B754_finite (sy, _, _) -> B754_infinity (xorb sx sy)
     | _ -> B754_nan)
  | B754_nan -> B754_nan
  | B754_finite (sx, mx, ex) ->
    (match y with
     | B754_zero sy -> B754_zero (xorb sx sy)
     | B754_infinity sy -> B754_infinity (xorb sx sy)
     | B754_nan -> B754_nan
     | B754_finite (sy, my, ey) ->
       coq_SF2B prec emax
         (binary_round_aux prec emax m (xorb sx sy) (Pos.mul mx my)
           (Z.add ex ey) Coq_loc_Exact))

(** val shl_align_fexp :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int -> Big_int_Z.big_int * Big_int_Z.big_int **)

let shl_align_fexp prec emax mx ex =
  shl_align mx ex (fexp prec emax (Z.add (digits2_pos mx) ex))

(** val binary_round :
    Big_int_Z.big_int -> Big_int_Z.big_int -> mode -> bool ->
    Big_int_Z.big_int -> Big_int_Z.big_int -> spec_float **)

let binary_round prec emax m sx mx ex =
  let (mz, ez) = shl_align_fexp prec emax mx ex in
  binary_round_aux prec emax m sx mz ez Coq_loc_Exact

(** val binary_normalize :
    Big_int_Z.big_int -> Big_int_Z.big_int -> mode -> Big_int_Z.big_int ->
    Big_int_Z.big_int -> bool -> binary_float **)

let binary_normalize prec emax mode0 m e szero =
  (fun fO fp fn z -> let s = Big_int_Z.sign_big_int z in
  if s = 0 then fO () else if s > 0 then fp z
  else fn (Big_int_Z.minus_big_int z))
    (fun _ -> B754_zero szero)
    (fun m0 ->
    coq_SF2B prec emax (binary_round prec emax mode0 false m0 e))
    (fun m0 -> coq_SF2B prec emax (binary_round prec emax mode0 true m0 e))
    m

(** val coq_Fplus_naive :
    bool -> Big_int_Z.big_int -> Big_int_Z.big_int -> bool ->
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int **)

let coq_Fplus_naive sx mx ex sy my ey ez =
  Z.add (cond_Zopp sx (fst (shl_align mx ex ez)))
    (cond_Zopp sy (fst (shl_align my ey ez)))

(** val coq_Bplus :
    Big_int_Z.big_int -> Big_int_Z.big_int -> mode -> binary_float ->
    binary_float -> binary_float **)

let coq_Bplus prec emax m x y =
  match x with
  | B754_zero sx ->
    (match y with
     | B754_zero sy ->
       if eqb sx sy
       then x
       else (match m with
             | Coq_mode_DN -> B754_zero true
             | _ -> B754_zero false)
     | B754_nan -> B754_nan
     | _ -> y)
  | B754_infinity sx ->
    (match y with
     | B754_infinity sy -> if eqb sx sy then x else B754_nan
     | B754_nan -> B754_nan
     | _ -> x)
  | B754_nan -> B754_nan
  | B754_finite (sx, mx, ex) ->
    (match y with
     | B754_zero _ -> x
     | B754_infinity _ -> y
     | B754_nan -> B754_nan
     | B754_finite (sy, my, ey) ->
       let ez = Z.min ex ey in
       binary_normalize prec emax m (coq_Fplus_naive sx mx ex sy my ey ez) ez
         (match m with
          | Coq_mode_DN -> true
          | _ -> false))

(** val coq_Bminus :
    Big_int_Z.big_int -> Big_int_Z.big_int -> mode -> binary_float ->
    binary_float -> binary_float **)

let coq_Bminus prec emax m x y =
  match x with
  | B754_zero sx ->
    (match y with
     | B754_zero sy ->
       if eqb sx (negb sy)
       then x
       else (match m with
             | Coq_mode_DN -> B754_zero true
             | _ -> B754_zero false)
     | B754_infinity sy -> B754_infinity (negb sy)
     | B754_nan -> B754_nan
     | B754_finite (sy, my, ey) -> B754_finite ((negb sy), my, ey))
  | B754_infinity sx ->
    (match y with
     | B754_infinity sy -> if eqb sx (negb sy) then x else B754_nan
     | B754_nan -> B754_nan
     | _ -> x)
  | B754_nan -> B754_nan
  | B754_finite (sx, mx, ex) ->
    (match y with
     | B754_zero _ -> x
     | B754_infinity sy -> B754_infinity (negb sy)
     | B754_nan -> B754_nan
     | B754_finite (sy, my, ey) ->
       let ez = Z.min ex ey in
       binary_normalize prec emax m
         (coq_Fplus_naive sx mx ex (negb sy) my ey ez) ez
         (match m with
          | Coq_mode_DN -> true
          | _ -> false))

(** val coq_Bfma_szero :
    Big_int_Z.big_int -> Big_int_Z.big_int -> mode -> binary_float ->
    binary_float -> binary_float -> bool **)

let coq_Bfma_szero prec emax m x y z =
  let s_xy = xorb (coq_Bsign prec emax x) (coq_Bsign prec emax y) in
  if eqb s_xy (coq_Bsign prec emax z)
  then s_xy
  else (match m with
        | Coq_mode_DN -> true
        | _ -> false)

(** val coq_Bfma :
    Big_int_Z.big_int -> Big_int_Z.big_int -> mode -> binary_float ->
    binary_float -> binary_float -> binary_float **)

let coq_Bfma prec emax m x y z =
  match x with
  | B754_zero _ ->
    (match y with
     | B754_zero _ ->
       (match z with
        | B754_zero _ -> B754_zero (coq_Bfma_szero prec emax m x y z)
        | B754_nan -> B754_nan
        | _ -> z)
     | B754_finite (_, _, _) ->
       (match z with
        | B754_zero _ -> B754_zero (coq_Bfma_szero prec emax m x y z)
        | B754_nan -> B754_nan
        | _ -> z)
     | _ -> B754_nan)
  | B754_infinity sx ->
    (match y with
     | B754_infinity sy ->
       let s = xorb sx sy in
       (match z with
        | B754_infinity sz -> if eqb s sz then z else B754_nan
        | B754_nan -> B754_nan
        | _ -> B754_infinity s)
     | B754_finite (sy, _, _) ->
       let s = xorb sx sy in
       (match z with
        | B754_infinity sz -> if eqb s sz then z else B754_nan
        | B754_nan -> B754_nan
        | _ -> B754_infinity s)
     | _ -> B754_nan)
  | B754_nan -> B754_nan
  | B754_finite (sx, mx, ex) ->
    (match y with
     | B754_zero _ ->
       (match z with
        | B754_zero _ -> B754_zero (coq_Bfma_szero prec emax m x y z)
        | B754_nan -> B754_nan
        | _ -> z)
     | B754_infinity sy ->
       let s = xorb sx sy in
       (match z with
        | B754_infinity sz -> if eqb s sz then z else B754_nan
        | B754_nan -> B754_nan
        | _ -> B754_infinity s)
     | B754_nan -> B754_nan
     | B754_finite (sy, my, ey) ->
       (match z with
        | B754_zero _ ->
          let x0 = { coq_Fnum = (cond_Zopp sx mx); coq_Fexp = ex } in
          let y0 = { coq_Fnum = (cond_Zopp sy my); coq_Fexp = ey } in
          let { coq_Fnum = mr; coq_Fexp = er } = coq_Fmult radix2 x0 y0 in
          binary_normalize prec emax m mr er
            (coq_Bfma_szero prec emax m x y z)
        | B754_infinity _ -> z
        | B754_nan -> B754_nan
        | B754_finite (sz, mz, ez) ->
          let x0 = { coq_Fnum = (cond_Zopp sx mx); coq_Fexp = ex } in
          let y0 = { coq_Fnum = (cond_Zopp sy my); coq_Fexp = ey } in
          let z0 = { coq_Fnum = (cond_Zopp sz mz); coq_Fexp = ez } in
          let { coq_Fnum = mr; coq_Fexp = er } =
            coq_Fplus radix2 (coq_Fmult radix2 x0 y0) z0
          in
          binary_normalize prec emax m mr er
            (coq_Bfma_szero prec emax m x y z)))

(** val coq_Bdiv :
    Big_int_Z.big_int -> Big_int_Z.big_int -> mode -> binary_float ->
    binary_float -> binary_float **)

let coq_Bdiv prec emax m x y =
  match x with
  | B754_zero sx ->
    (match y with
     | B754_infinity sy -> B754_zero (xorb sx sy)
     | B754_finite (sy, _, _) -> B754_zero (xorb sx sy)
     | _ -> B754_nan)
  | B754_infinity sx ->
    (match y with
     | B754_zero sy -> B754_infinity (xorb sx sy)
     | B754_finite (sy, _, _) -> B754_infinity (xorb sx sy)
     | _ -> B754_nan)
  | B754_nan -> B754_nan
  | B754_finite (sx, mx, ex) ->
    (match y with
     | B754_zero sy -> B754_infinity (xorb sx sy)
     | B754_infinity sy -> B754_zero (xorb sx sy)
     | B754_nan -> B754_nan
     | B754_finite (sy, my, ey) ->
       coq_SF2B prec emax
         (let (p, lz) = coq_SFdiv_core_binary prec emax mx ex my ey in
          let (mz, ez) = p in
          binary_round_aux prec emax m (xorb sx sy) mz ez lz))

(** val coq_Bsqrt :
    Big_int_Z.big_int -> Big_int_Z.big_int -> mode -> binary_float ->
    binary_float **)

let coq_Bsqrt prec emax m x = match x with
| B754_zero _ -> x
| B754_infinity s -> if s then B754_nan else x
| B754_nan -> B754_nan
| B754_finite (sx, mx, ex) ->
  if sx
  then B754_nan
  else coq_SF2B prec emax
         (let (p, lz) = coq_SFsqrt_core_binary prec emax mx ex in
          let (mz, ez) = p in binary_round_aux prec emax m false mz ez lz)

(** val coq_SFnearbyint_binary_aux :
    Big_int_Z.big_int -> mode -> bool -> Big_int_Z.big_int ->
    Big_int_Z.big_int -> Big_int_Z.big_int **)

let coq_SFnearbyint_binary_aux prec m sx mx ex =
  if Z.leb Big_int_Z.zero_big_int ex
  then Z.mul mx
         (Z.pow (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int) ex)
  else let mrs = { shr_m = mx; shr_r = false; shr_s = false } in
       let mrs' =
         if Z.ltb ex (Z.opp prec)
         then { shr_m = Big_int_Z.zero_big_int; shr_r = false; shr_s = true }
         else fst (shr mrs ex (Z.opp ex))
       in
       let l' = loc_of_shr_record mrs' in
       let mx' = mrs'.shr_m in choice_mode m sx mx' l'

(** val coq_Btrunc :
    Big_int_Z.big_int -> Big_int_Z.big_int -> binary_float ->
    Big_int_Z.big_int **)

let coq_Btrunc prec _ = function
| B754_finite (s, m, e) ->
  cond_Zopp s (coq_SFnearbyint_binary_aux prec Coq_mode_ZR s m e)
| _ -> Big_int_Z.zero_big_int
