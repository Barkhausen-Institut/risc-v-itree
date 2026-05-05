open BinInt
open Binary
open SpecFloat

(** val join_bits :
    Big_int_Z.big_int -> Big_int_Z.big_int -> bool -> Big_int_Z.big_int ->
    Big_int_Z.big_int -> Big_int_Z.big_int **)

let join_bits mw ew s m e =
  Z.add
    (Z.shiftl
      (Z.add
        (if s
         then Z.pow (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int) ew
         else Big_int_Z.zero_big_int)
        e)
      mw)
    m

(** val split_bits :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    (bool * Big_int_Z.big_int) * Big_int_Z.big_int **)

let split_bits mw ew x =
  let mm = Z.pow (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int) mw in
  let em = Z.pow (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int) ew in
  (((Z.leb (Z.mul mm em) x), (Z.modulo x mm)), (Z.modulo (Z.div x mm) em))

(** val bits_of_binary_float :
    Big_int_Z.big_int -> Big_int_Z.big_int -> binary_float ->
    Big_int_Z.big_int **)

let bits_of_binary_float mw ew =
  let prec = Z.add mw Big_int_Z.unit_big_int in
  let emax =
    Z.pow (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
      (Z.sub ew Big_int_Z.unit_big_int)
  in
  (fun x ->
  match x with
  | B754_zero sx ->
    join_bits mw ew sx Big_int_Z.zero_big_int Big_int_Z.zero_big_int
  | B754_infinity sx ->
    join_bits mw ew sx Big_int_Z.zero_big_int
      (Z.sub (Z.pow (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int) ew)
        Big_int_Z.unit_big_int)
  | B754_nan (sx, plx) ->
    join_bits mw ew sx plx
      (Z.sub (Z.pow (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int) ew)
        Big_int_Z.unit_big_int)
  | B754_finite (sx, mx, ex) ->
    let m =
      Z.sub mx
        (Z.pow (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int) mw)
    in
    if Z.leb Big_int_Z.zero_big_int m
    then join_bits mw ew sx m
           (Z.add (Z.sub ex (emin prec emax)) Big_int_Z.unit_big_int)
    else join_bits mw ew sx mx Big_int_Z.zero_big_int)

(** val binary_float_of_bits_aux :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int -> full_float **)

let binary_float_of_bits_aux mw ew =
  let prec = Z.add mw Big_int_Z.unit_big_int in
  let emax =
    Z.pow (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
      (Z.sub ew Big_int_Z.unit_big_int)
  in
  (fun x ->
  let (p, ex) = split_bits mw ew x in
  let (sx, mx) = p in
  if Z.eqb ex Big_int_Z.zero_big_int
  then ((fun fO fp fn z -> let s = Big_int_Z.sign_big_int z in
  if s = 0 then fO () else if s > 0 then fp z
  else fn (Big_int_Z.minus_big_int z))
          (fun _ -> F754_zero sx)
          (fun px -> F754_finite (sx, px, (emin prec emax)))
          (fun _ -> F754_nan (false, Big_int_Z.unit_big_int))
          mx)
  else if Z.eqb ex
            (Z.sub
              (Z.pow (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int) ew)
              Big_int_Z.unit_big_int)
       then ((fun fO fp fn z -> let s = Big_int_Z.sign_big_int z in
  if s = 0 then fO () else if s > 0 then fp z
  else fn (Big_int_Z.minus_big_int z))
               (fun _ -> F754_infinity sx)
               (fun plx -> F754_nan (sx, plx))
               (fun _ -> F754_nan (false, Big_int_Z.unit_big_int))
               mx)
       else ((fun fO fp fn z -> let s = Big_int_Z.sign_big_int z in
  if s = 0 then fO () else if s > 0 then fp z
  else fn (Big_int_Z.minus_big_int z))
               (fun _ -> F754_nan (false, Big_int_Z.unit_big_int))
               (fun px -> F754_finite (sx, px,
               (Z.sub (Z.add ex (emin prec emax)) Big_int_Z.unit_big_int)))
               (fun _ -> F754_nan (false,
               Big_int_Z.unit_big_int))
               (Z.add mx
                 (Z.pow (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
                   mw))))

(** val binary_float_of_bits :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    binary_float **)

let binary_float_of_bits mw ew x =
  let prec = Z.add mw Big_int_Z.unit_big_int in
  let emax =
    Z.pow (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
      (Z.sub ew Big_int_Z.unit_big_int)
  in
  coq_FF2B prec emax (binary_float_of_bits_aux mw ew x)

type binary32 = binary_float

(** val b32_of_bits : Big_int_Z.big_int -> binary32 **)

let b32_of_bits =
  binary_float_of_bits
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))

(** val bits_of_b32 : binary32 -> Big_int_Z.big_int **)

let bits_of_b32 =
  bits_of_binary_float
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))
