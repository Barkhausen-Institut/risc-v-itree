open BinInt

(** val bv_unsigned :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

let bv_unsigned = (fun _ bv -> bv)

(** val bv_signed :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

let bv_signed = (fun _ bv -> bv)

(** val coq_Z_to_bv :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

let coq_Z_to_bv = (fun n z -> Z.coq_land z (Z.pred (Z.shiftl Big_int_Z.unit_big_int n)))

(** val bv_add :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int **)

let bv_add n x y =
  coq_Z_to_bv n (Z.add (bv_unsigned n x) (bv_unsigned n y))

(** val bv_sub :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int **)

let bv_sub n x y =
  coq_Z_to_bv n (Z.sub (bv_unsigned n x) (bv_unsigned n y))

(** val bv_mul :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int **)

let bv_mul n x y =
  coq_Z_to_bv n (Z.mul (bv_unsigned n x) (bv_unsigned n y))

(** val bv_divu :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int **)

let bv_divu n x y =
  (fun x -> x) (Z.div (bv_unsigned n x) (bv_unsigned n y))

(** val bv_modu :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int **)

let bv_modu n x y =
  (fun x -> x) (Z.modulo (bv_unsigned n x) (bv_unsigned n y))

(** val bv_quots :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int **)

let bv_quots n x y =
  coq_Z_to_bv n (Z.quot (bv_signed n x) (bv_signed n y))

(** val bv_rems :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int **)

let bv_rems n x y =
  coq_Z_to_bv n (Z.rem (bv_signed n x) (bv_signed n y))

(** val bv_shiftl :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int **)

let bv_shiftl n x y =
  coq_Z_to_bv n (Z.shiftl (bv_unsigned n x) (bv_unsigned n y))

(** val bv_shiftr :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int **)

let bv_shiftr n x y =
  (fun x -> x) (Z.shiftr (bv_unsigned n x) (bv_unsigned n y))

(** val bv_ashiftr :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int **)

let bv_ashiftr n x y =
  coq_Z_to_bv n (Z.shiftr (bv_signed n x) (bv_unsigned n y))

(** val bv_or :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int **)

let bv_or n x y =
  (fun x -> x) (Z.coq_lor (bv_unsigned n x) (bv_unsigned n y))

(** val bv_and :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int **)

let bv_and n x y =
  (fun x -> x) (Z.coq_land (bv_unsigned n x) (bv_unsigned n y))

(** val bv_xor :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int **)

let bv_xor n x y =
  (fun x -> x) (Z.coq_lxor (bv_unsigned n x) (bv_unsigned n y))

(** val bv_not :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

let bv_not n x =
  coq_Z_to_bv n (Z.lnot (bv_unsigned n x))

(** val bv_zero_extend :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int **)

let bv_zero_extend n z b =
  coq_Z_to_bv z (bv_unsigned n b)

(** val bv_sign_extend :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int **)

let bv_sign_extend n z b =
  coq_Z_to_bv z (bv_signed n b)

(** val bv_extract :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int -> Big_int_Z.big_int **)

let bv_extract n s l b =
  coq_Z_to_bv l (Z.shiftr (bv_unsigned n b) (Z.of_N s))

(** val bv_concat :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

let bv_concat n n1 n2 b1 b2 =
  coq_Z_to_bv n
    (Z.coq_lor (Z.shiftl (bv_unsigned n1 b1) (Z.of_N n2)) (bv_unsigned n2 b2))
