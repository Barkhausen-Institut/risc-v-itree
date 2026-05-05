open BinInt
open Data
open Definitions

(** val coq_StdppBV : coq_BitVec **)

let coq_StdppBV =
  { sign_extend = (fun n -> Obj.magic bv_sign_extend n); Data.bv_add =
    (fun n -> Obj.magic bv_add n); Data.bv_sub = (fun n ->
    Obj.magic bv_sub n); Data.bv_and = (fun n -> Obj.magic bv_and n);
    Data.bv_or = (fun n -> Obj.magic bv_or n); Data.bv_xor = (fun n ->
    Obj.magic bv_xor n); Data.bv_not = (fun n -> Obj.magic bv_not n);
    zero_extend = (fun n -> Obj.magic bv_zero_extend n); bv_slt =
    (fun n bv_x bv_y ->
    if Z.ltb (bv_signed n (Obj.magic bv_x)) (bv_signed n (Obj.magic bv_y))
    then Obj.magic coq_Z_to_bv Big_int_Z.unit_big_int Big_int_Z.unit_big_int
    else Obj.magic coq_Z_to_bv Big_int_Z.unit_big_int Big_int_Z.zero_big_int);
    bv_sltu = (fun n bv_x bv_y ->
    if Z.ltb (bv_unsigned n (Obj.magic bv_x)) (bv_unsigned n (Obj.magic bv_y))
    then Obj.magic coq_Z_to_bv Big_int_Z.unit_big_int Big_int_Z.unit_big_int
    else Obj.magic coq_Z_to_bv Big_int_Z.unit_big_int Big_int_Z.zero_big_int);
    Data.bv_shiftl = (fun n -> Obj.magic bv_shiftl n); Data.bv_shiftr =
    (fun n -> Obj.magic bv_shiftr n); Data.bv_ashiftr = (fun n ->
    Obj.magic bv_ashiftr n); bv_equal = (fun n bv_x bv_y ->
    Z.eqb (bv_signed n (Obj.magic bv_x)) (bv_signed n (Obj.magic bv_y)));
    bv_lt = (fun n bv_x bv_y ->
    Z.ltb (bv_signed n (Obj.magic bv_x)) (bv_signed n (Obj.magic bv_y)));
    bv_ltu = (fun n bv_x bv_y ->
    Z.ltb (bv_unsigned n (Obj.magic bv_x)) (bv_unsigned n (Obj.magic bv_y)));
    Data.bv_concat = (fun n1 n2 n bv_x bv_y ->
    Obj.magic bv_concat n n1 n2 bv_x bv_y); Data.coq_Z_to_bv = (fun n z ->
    Obj.magic coq_Z_to_bv n z); bv_to_Z = (fun n bv_x ->
    bv_unsigned n (Obj.magic bv_x)); bv_to_N = (fun n bv_x ->
    Z.to_N (bv_unsigned n (Obj.magic bv_x))); Data.bv_extract = (fun n ->
    Obj.magic bv_extract n); bv_test_bit = (fun n bv_x bit ->
    if Z.eqb
         (bv_unsigned Big_int_Z.unit_big_int
           (bv_extract n bit Big_int_Z.unit_big_int (Obj.magic bv_x)))
         Big_int_Z.zero_big_int
    then false
    else true); Data.bv_mul = (fun n bv_x bv_y ->
    Obj.magic bv_mul n bv_x bv_y); Data.bv_divu = (fun n bv_x bv_y ->
    Obj.magic bv_divu n bv_x bv_y); Data.bv_modu = (fun n bv_x bv_y ->
    Obj.magic bv_modu n bv_x bv_y); Data.bv_quots = (fun n bv_x bv_y ->
    Obj.magic bv_quots n bv_x bv_y); Data.bv_rems = (fun n bv_x bv_y ->
    Obj.magic bv_rems n bv_x bv_y) }
