open Address
open Datatypes
open VMConfig
open Data

type coq_PTEFlags = { flag_V : bool; flag_R : bool; flag_W : bool;
                      flag_X : bool; flag_U : bool; flag_G : bool;
                      flag_A : bool; flag_D : bool }

type coq_PTE = bv
  (* singleton inductive, whose constructor was Build_PTE *)

(** val extract_ppn :
    coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PTE -> coq_PPN **)

let extract_ppn h _ h0 pte =
  h.bv_extract h0.pte_size (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))) h0.ppn_width pte

(** val extract_flags :
    coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PTE -> coq_PTEFlags **)

let extract_flags h _ h0 pte =
  let flags_bv =
    h.bv_extract h0.pte_size Big_int_Z.zero_big_int
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))) pte
  in
  { flag_V =
  (h.bv_test_bit (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))) flags_bv
    Big_int_Z.zero_big_int);
  flag_R =
  (h.bv_test_bit (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))) flags_bv
    Big_int_Z.unit_big_int);
  flag_W =
  (h.bv_test_bit (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))) flags_bv
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int));
  flag_X =
  (h.bv_test_bit (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))) flags_bv
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int));
  flag_U =
  (h.bv_test_bit (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))) flags_bv
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    Big_int_Z.unit_big_int)));
  flag_G =
  (h.bv_test_bit (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))) flags_bv
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)));
  flag_A =
  (h.bv_test_bit (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))) flags_bv
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)));
  flag_D =
  (h.bv_test_bit (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))) flags_bv
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))) }

(** val extract_rsw :
    coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PTE -> bv **)

let extract_rsw h _ h0 pte =
  h.bv_extract h0.pte_size (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    Big_int_Z.unit_big_int))) (Big_int_Z.mult_int_big_int 2
    Big_int_Z.unit_big_int) pte

(** val pte_is_valid :
    coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PTE -> bool **)

let pte_is_valid h mode h0 pte =
  let flags = extract_flags h mode h0 pte in
  (&&) flags.flag_V (negb ((&&) flags.flag_W (negb flags.flag_R)))

(** val pte_is_leaf :
    coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PTE -> bool **)

let pte_is_leaf h mode h0 pte =
  let flags = extract_flags h mode h0 pte in
  (||) flags.flag_R ((||) flags.flag_W flags.flag_X)

(** val bool_to_bv_bit : coq_BitVec -> bool -> bv **)

let bool_to_bv_bit h = function
| true -> h.coq_Z_to_bv Big_int_Z.unit_big_int Big_int_Z.unit_big_int
| false -> h.coq_Z_to_bv Big_int_Z.unit_big_int Big_int_Z.zero_big_int

(** val flags_to_bv : coq_BitVec -> coq_PTEFlags -> bv **)

let flags_to_bv h flags =
  let b0 = bool_to_bv_bit h flags.flag_V in
  let b1 = bool_to_bv_bit h flags.flag_R in
  let b2 = bool_to_bv_bit h flags.flag_W in
  let b3 = bool_to_bv_bit h flags.flag_X in
  let b4 = bool_to_bv_bit h flags.flag_U in
  let b5 = bool_to_bv_bit h flags.flag_G in
  let b6 = bool_to_bv_bit h flags.flag_A in
  let b7 = bool_to_bv_bit h flags.flag_D in
  h.bv_concat Big_int_Z.unit_big_int
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)) (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    Big_int_Z.unit_big_int))) b7
    (h.bv_concat Big_int_Z.unit_big_int (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int)) b6
      (h.bv_concat Big_int_Z.unit_big_int
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))
        (Big_int_Z.mult_int_big_int 2
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int)) b5
        (h.bv_concat Big_int_Z.unit_big_int (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))
          ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
          (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)) b4
          (h.bv_concat Big_int_Z.unit_big_int
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            Big_int_Z.unit_big_int) (Big_int_Z.mult_int_big_int 2
            (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)) b3
            (h.bv_concat Big_int_Z.unit_big_int (Big_int_Z.mult_int_big_int 2
              Big_int_Z.unit_big_int)
              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
              Big_int_Z.unit_big_int) b2
              (h.bv_concat Big_int_Z.unit_big_int Big_int_Z.unit_big_int
                (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int) b1 b0))))))

(** val make_pte :
    coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PPN -> coq_PTEFlags -> bv ->
    coq_PTE **)

let make_pte h mode h0 ppn flags rsw =
  let flags_bv = flags_to_bv h flags in
  let lower_10 =
    h.bv_concat (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))
      (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))) rsw flags_bv
  in
  (match mode with
   | Sv32 ->
     h.bv_concat h0.ppn_width (Big_int_Z.mult_int_big_int 2
       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
       (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))) h0.pte_size
       ppn lower_10
   | _ ->
     let ppn_and_lower =
       h.bv_concat h0.ppn_width (Big_int_Z.mult_int_big_int 2
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))
         (Big_int_Z.mult_int_big_int 2
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         (Big_int_Z.mult_int_big_int 2
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         Big_int_Z.unit_big_int))))) ppn lower_10
     in
     h.bv_concat (Big_int_Z.mult_int_big_int 2
       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
       (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))
       (Big_int_Z.mult_int_big_int 2
       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
       (Big_int_Z.mult_int_big_int 2
       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
       Big_int_Z.unit_big_int))))) h0.pte_size
       (h.coq_Z_to_bv (Big_int_Z.mult_int_big_int 2
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))
         Big_int_Z.zero_big_int)
       ppn_and_lower)
