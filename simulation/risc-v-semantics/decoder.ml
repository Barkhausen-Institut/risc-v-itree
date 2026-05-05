open BinInt
open Datatypes
open Fin
open Arch
open Base
open Base_insts1
open Base_insts3
open Base_insts
open Base_insts0
open Base_insts2
open Data
open Instruction
open Numbers
open Opcodes
open Option

(** val extract_opcode : coq_BitVec -> bv -> bv **)

let extract_opcode h inst =
  h.bv_extract (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
    Big_int_Z.zero_big_int
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)) inst

(** val extract_rd : coq_BitVec -> bv -> bv **)

let extract_rd h inst =
  h.bv_extract (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)) inst

(** val extract_funct3 : coq_BitVec -> bv -> bv **)

let extract_funct3 h inst =
  h.bv_extract (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int) inst

(** val extract_rs1 : coq_BitVec -> bv -> bv **)

let extract_rs1 h inst =
  h.bv_extract (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)) inst

(** val extract_rs2 : coq_BitVec -> bv -> bv **)

let extract_rs2 h inst =
  h.bv_extract (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)) inst

(** val extract_funct7 : coq_BitVec -> bv -> bv **)

let extract_funct7 h inst =
  h.bv_extract (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)) inst

(** val extract_funct5 : coq_BitVec -> bv -> bv **)

let extract_funct5 h inst =
  h.bv_extract (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)) inst

(** val extract_aq : coq_BitVec -> bv -> bool **)

let extract_aq h inst =
  h.bv_test_bit (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) inst
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))))

(** val extract_rl : coq_BitVec -> bv -> bool **)

let extract_rl h inst =
  h.bv_test_bit (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))) inst
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))))

(** val extract_rs3 : coq_BitVec -> bv -> bv **)

let extract_rs3 h inst =
  h.bv_extract (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)) inst

(** val extract_fmt : coq_BitVec -> bv -> bv **)

let extract_fmt h inst =
  h.bv_extract (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)))) (Big_int_Z.mult_int_big_int 2
    Big_int_Z.unit_big_int) inst

(** val extract_rm : coq_BitVec -> bv -> bv **)

let extract_rm h inst =
  h.bv_extract (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int) inst

(** val reconstruct_imm_i : coq_BitVec -> bv -> bv **)

let reconstruct_imm_i h inst =
  h.bv_extract (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))) inst

(** val reconstruct_imm_s : coq_BitVec -> bv -> bv **)

let reconstruct_imm_s h inst =
  let imm_11_5 =
    h.bv_extract (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int))))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int)) inst
  in
  let imm_4_0 =
    h.bv_extract (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)) inst
  in
  h.bv_concat
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))) imm_11_5 imm_4_0

(** val reconstruct_imm_b : coq_BitVec -> bv -> bv **)

let reconstruct_imm_b h inst =
  let imm_12 =
    h.bv_extract (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int)))) Big_int_Z.unit_big_int inst
  in
  let imm_11 =
    h.bv_extract (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int)) Big_int_Z.unit_big_int inst
  in
  let imm_10_5 =
    h.bv_extract (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int)))) (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int)) inst
  in
  let imm_4_1 =
    h.bv_extract (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      Big_int_Z.unit_big_int)) inst
  in
  let imm_0 = h.coq_Z_to_bv Big_int_Z.unit_big_int Big_int_Z.zero_big_int in
  h.bv_concat (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))) Big_int_Z.unit_big_int
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int)))
    (h.bv_concat (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      Big_int_Z.unit_big_int)) (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int)))
      (h.bv_concat (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
        (Big_int_Z.mult_int_big_int 2
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        Big_int_Z.unit_big_int)) (Big_int_Z.mult_int_big_int 2
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int)))
        (h.bv_concat Big_int_Z.unit_big_int Big_int_Z.unit_big_int
          (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int) imm_12 imm_11)
        imm_10_5)
      imm_4_1)
    imm_0

(** val reconstruct_imm_u : coq_BitVec -> bv -> bv **)

let reconstruct_imm_u h inst =
  h.bv_extract (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))) (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))) inst

(** val reconstruct_imm_j : coq_BitVec -> bv -> bv **)

let reconstruct_imm_j h inst =
  let imm_20 =
    h.bv_extract (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int)))) Big_int_Z.unit_big_int inst
  in
  let imm_19_12 =
    h.bv_extract (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int))) (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      Big_int_Z.unit_big_int))) inst
  in
  let imm_11 =
    h.bv_extract (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))
      Big_int_Z.unit_big_int inst
  in
  let imm_10_1 =
    h.bv_extract (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))
      (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))) inst
  in
  let imm_0 = h.coq_Z_to_bv Big_int_Z.unit_big_int Big_int_Z.zero_big_int in
  h.bv_concat (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))
    Big_int_Z.unit_big_int
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))
    (h.bv_concat (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))
      (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))
      (h.bv_concat
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
        Big_int_Z.unit_big_int))) Big_int_Z.unit_big_int
        (Big_int_Z.mult_int_big_int 2
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))
        (h.bv_concat Big_int_Z.unit_big_int (Big_int_Z.mult_int_big_int 2
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          Big_int_Z.unit_big_int)))
          ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
          (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
          Big_int_Z.unit_big_int))) imm_20 imm_19_12)
        imm_11)
      imm_10_1)
    imm_0

(** val bv5_to_reg_id : coq_BitVec -> int -> bv -> reg_id option **)

let bv5_to_reg_id h nregs r =
  let n =
    BinInt.Z.to_nat
      (h.bv_to_Z
        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
        (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)) r)
  in
  if decide (decide_rel Nat.lt_dec n nregs)
  then Some (of_nat_lt n nregs)
  else None

(** val bv_eq_const :
    coq_BitVec -> Big_int_Z.big_int -> bv -> Big_int_Z.big_int -> bool **)

let bv_eq_const h n v c =
  h.bv_equal n v (h.coq_Z_to_bv n c)

(** val decode_rtype : coq_BitVec -> int -> bv -> reg_id instr option **)

let decode_rtype h n inst =
  let funct3 = extract_funct3 h inst in
  let funct7 = extract_funct7 h inst in
  mbind (Obj.magic (fun _ _ -> option_bind)) (fun rs1 ->
    mbind (Obj.magic (fun _ _ -> option_bind)) (fun rs2 ->
      mbind (Obj.magic (fun _ _ -> option_bind)) (fun rd ->
        if bv_eq_const h
             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
             Big_int_Z.unit_big_int) funct3 coq_F3_ADD
        then if bv_eq_const h
                  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                  Big_int_Z.unit_big_int)) funct7 coq_F7_NORM
             then Some (RTYPE (rs1, rs2, rd, ADD))
             else if bv_eq_const h
                       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                       Big_int_Z.unit_big_int)) funct7 coq_F7_ALT
                  then Some (RTYPE (rs1, rs2, rd, SUB))
                  else None
        else if bv_eq_const h
                  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                  Big_int_Z.unit_big_int) funct3 coq_F3_SLT
             then Some (RTYPE (rs1, rs2, rd, SLT))
             else if bv_eq_const h
                       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                       Big_int_Z.unit_big_int) funct3 coq_F3_SLTU
                  then Some (RTYPE (rs1, rs2, rd, SLTU))
                  else if bv_eq_const h
                            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                            Big_int_Z.unit_big_int) funct3 coq_F3_AND
                       then Some (RTYPE (rs1, rs2, rd, AND))
                       else if bv_eq_const h
                                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                 Big_int_Z.unit_big_int) funct3 coq_F3_OR
                            then Some (RTYPE (rs1, rs2, rd, OR))
                            else if bv_eq_const h
                                      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                      Big_int_Z.unit_big_int) funct3
                                      coq_F3_XOR
                                 then Some (RTYPE (rs1, rs2, rd, XOR))
                                 else if bv_eq_const h
                                           ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                           Big_int_Z.unit_big_int) funct3
                                           coq_F3_SLL
                                      then Some (RTYPE (rs1, rs2, rd, SLL))
                                      else if bv_eq_const h
                                                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                Big_int_Z.unit_big_int)
                                                funct3 coq_F3_SR
                                           then if bv_eq_const h
                                                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                     Big_int_Z.unit_big_int))
                                                     funct7 coq_F7_NORM
                                                then Some (RTYPE (rs1, rs2,
                                                       rd, SRL))
                                                else if bv_eq_const h
                                                          ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                          ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                          Big_int_Z.unit_big_int))
                                                          funct7 coq_F7_ALT
                                                     then Some (RTYPE (rs1,
                                                            rs2, rd, SRA))
                                                     else None
                                           else None)
        (Obj.magic bv5_to_reg_id h n (extract_rd h inst)))
      (Obj.magic bv5_to_reg_id h n (extract_rs2 h inst)))
    (Obj.magic bv5_to_reg_id h n (extract_rs1 h inst))

(** val decode_itype : coq_BitVec -> int -> bv -> reg_id instr option **)

let decode_itype h n inst =
  let funct3 = extract_funct3 h inst in
  let imm = reconstruct_imm_i h inst in
  mbind (Obj.magic (fun _ _ -> option_bind)) (fun rs1 ->
    mbind (Obj.magic (fun _ _ -> option_bind)) (fun rd ->
      if bv_eq_const h
           ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
           Big_int_Z.unit_big_int) funct3 coq_F3_ADD
      then Some (ITYPE (imm, rs1, rd, ADDI))
      else if bv_eq_const h
                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                Big_int_Z.unit_big_int) funct3 coq_F3_SLT
           then Some (ITYPE (imm, rs1, rd, SLTI))
           else if bv_eq_const h
                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                     Big_int_Z.unit_big_int) funct3 coq_F3_SLTU
                then Some (ITYPE (imm, rs1, rd, SLTIU))
                else if bv_eq_const h
                          ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                          Big_int_Z.unit_big_int) funct3 coq_F3_AND
                     then Some (ITYPE (imm, rs1, rd, ANDI))
                     else if bv_eq_const h
                               ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                               Big_int_Z.unit_big_int) funct3 coq_F3_OR
                          then Some (ITYPE (imm, rs1, rd, ORI))
                          else if bv_eq_const h
                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                    Big_int_Z.unit_big_int) funct3 coq_F3_XOR
                               then Some (ITYPE (imm, rs1, rd, XORI))
                               else None)
      (Obj.magic bv5_to_reg_id h n (extract_rd h inst)))
    (Obj.magic bv5_to_reg_id h n (extract_rs1 h inst))

(** val decode_shiftiop :
    coq_BitVec -> bool -> int -> bv -> reg_id instr option **)

let decode_shiftiop h is_rv64 n inst =
  let funct3 = extract_funct3 h inst in
  let shamt =
    h.bv_extract (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))
      (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int)) inst
  in
  let funct6 =
    h.bv_extract (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
      (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int)))) (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int)) inst
  in
  let shamt_bit5 =
    h.bv_extract (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)))))
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
      Big_int_Z.unit_big_int)))) Big_int_Z.unit_big_int inst
  in
  mbind (Obj.magic (fun _ _ -> option_bind)) (fun rs1 ->
    mbind (Obj.magic (fun _ _ -> option_bind)) (fun rd ->
      if (&&) (negb is_rv64)
           (negb
             (bv_eq_const h Big_int_Z.unit_big_int shamt_bit5
               Big_int_Z.zero_big_int))
      then None
      else if bv_eq_const h
                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                Big_int_Z.unit_big_int) funct3 coq_F3_SLL
           then if bv_eq_const h (Big_int_Z.mult_int_big_int 2
                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                     Big_int_Z.unit_big_int)) funct6 coq_F6_NORM
                then Some (SHIFTIOP (shamt, rs1, rd, SLLI))
                else None
           else if bv_eq_const h
                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                     Big_int_Z.unit_big_int) funct3 coq_F3_SR
                then if bv_eq_const h (Big_int_Z.mult_int_big_int 2
                          ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                          Big_int_Z.unit_big_int)) funct6 coq_F6_NORM
                     then Some (SHIFTIOP (shamt, rs1, rd, SRLI))
                     else if bv_eq_const h (Big_int_Z.mult_int_big_int 2
                               ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                               Big_int_Z.unit_big_int)) funct6 coq_F6_ALT
                          then Some (SHIFTIOP (shamt, rs1, rd, SRAI))
                          else None
                else None)
      (Obj.magic bv5_to_reg_id h n (extract_rd h inst)))
    (Obj.magic bv5_to_reg_id h n (extract_rs1 h inst))

(** val decode_btype : coq_BitVec -> int -> bv -> reg_id instr option **)

let decode_btype h n inst =
  let funct3 = extract_funct3 h inst in
  let imm = reconstruct_imm_b h inst in
  mbind (Obj.magic (fun _ _ -> option_bind)) (fun rs1 ->
    mbind (Obj.magic (fun _ _ -> option_bind)) (fun rs2 ->
      if bv_eq_const h
           ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
           Big_int_Z.unit_big_int) funct3 coq_F3_BEQ
      then Some (BTYPE (imm, rs1, rs2, BEQ))
      else if bv_eq_const h
                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                Big_int_Z.unit_big_int) funct3 coq_F3_BNE
           then Some (BTYPE (imm, rs1, rs2, BNE))
           else if bv_eq_const h
                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                     Big_int_Z.unit_big_int) funct3 coq_F3_BLT
                then Some (BTYPE (imm, rs1, rs2, BLT))
                else if bv_eq_const h
                          ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                          Big_int_Z.unit_big_int) funct3 coq_F3_BGE
                     then Some (BTYPE (imm, rs1, rs2, BGE))
                     else if bv_eq_const h
                               ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                               Big_int_Z.unit_big_int) funct3 coq_F3_BLTU
                          then Some (BTYPE (imm, rs1, rs2, BLTU))
                          else if bv_eq_const h
                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                    Big_int_Z.unit_big_int) funct3 coq_F3_BGEU
                               then Some (BTYPE (imm, rs1, rs2, BGEU))
                               else None)
      (Obj.magic bv5_to_reg_id h n (extract_rs2 h inst)))
    (Obj.magic bv5_to_reg_id h n (extract_rs1 h inst))

(** val decode_utype :
    coq_BitVec -> int -> bv -> bv -> reg_id instr option **)

let decode_utype h n inst opcode_val =
  let imm = reconstruct_imm_u h inst in
  mbind (Obj.magic (fun _ _ -> option_bind)) (fun rd ->
    if bv_eq_const h
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         Big_int_Z.unit_big_int)) opcode_val coq_LUI_OP
    then Some (UTYPE (imm, rd, LUI))
    else if bv_eq_const h
              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
              Big_int_Z.unit_big_int)) opcode_val coq_AUIPC_OP
         then Some (UTYPE (imm, rd, AUIPC))
         else None)
    (Obj.magic bv5_to_reg_id h n (extract_rd h inst))

(** val decode_jtype : coq_BitVec -> int -> bv -> reg_id instr option **)

let decode_jtype h n inst =
  let imm = reconstruct_imm_j h inst in
  mbind (Obj.magic (fun _ _ -> option_bind)) (fun rd -> Some (JALTYPE (imm,
    rd))) (Obj.magic bv5_to_reg_id h n (extract_rd h inst))

(** val decode_addiwop : coq_BitVec -> int -> bv -> reg_id instr option **)

let decode_addiwop h n inst =
  let funct3 = extract_funct3 h inst in
  let imm = reconstruct_imm_i h inst in
  mbind (Obj.magic (fun _ _ -> option_bind)) (fun rs1 ->
    mbind (Obj.magic (fun _ _ -> option_bind)) (fun rd ->
      if bv_eq_const h
           ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
           Big_int_Z.unit_big_int) funct3 coq_F3_ADD
      then Some (ADDIWOP (imm, rs1, rd))
      else None) (Obj.magic bv5_to_reg_id h n (extract_rd h inst)))
    (Obj.magic bv5_to_reg_id h n (extract_rs1 h inst))

(** val decode_rtypew : coq_BitVec -> int -> bv -> reg_id instr option **)

let decode_rtypew h n inst =
  let funct3 = extract_funct3 h inst in
  let funct7 = extract_funct7 h inst in
  mbind (Obj.magic (fun _ _ -> option_bind)) (fun rs1 ->
    mbind (Obj.magic (fun _ _ -> option_bind)) (fun rs2 ->
      mbind (Obj.magic (fun _ _ -> option_bind)) (fun rd ->
        if bv_eq_const h
             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
             Big_int_Z.unit_big_int) funct3 coq_F3_ADD
        then if bv_eq_const h
                  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                  Big_int_Z.unit_big_int)) funct7 coq_F7_NORM
             then Some (RTYPEW (rs1, rs2, rd, ADDW))
             else if bv_eq_const h
                       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                       Big_int_Z.unit_big_int)) funct7 coq_F7_ALT
                  then Some (RTYPEW (rs1, rs2, rd, SUBW))
                  else None
        else if bv_eq_const h
                  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                  Big_int_Z.unit_big_int) funct3 coq_F3_SLL
             then if bv_eq_const h
                       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                       Big_int_Z.unit_big_int)) funct7 coq_F7_NORM
                  then Some (RTYPEW (rs1, rs2, rd, SLLW))
                  else None
             else if bv_eq_const h
                       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                       Big_int_Z.unit_big_int) funct3 coq_F3_SR
                  then if bv_eq_const h
                            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                            Big_int_Z.unit_big_int)) funct7 coq_F7_NORM
                       then Some (RTYPEW (rs1, rs2, rd, SRLW))
                       else if bv_eq_const h
                                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                 Big_int_Z.unit_big_int)) funct7 coq_F7_ALT
                            then Some (RTYPEW (rs1, rs2, rd, SRAW))
                            else None
                  else None)
        (Obj.magic bv5_to_reg_id h n (extract_rd h inst)))
      (Obj.magic bv5_to_reg_id h n (extract_rs2 h inst)))
    (Obj.magic bv5_to_reg_id h n (extract_rs1 h inst))

(** val decode_load :
    coq_BitVec -> bool -> int -> bv -> reg_id instr option **)

let decode_load h is_rv64 n inst =
  let funct3 = extract_funct3 h inst in
  let imm = reconstruct_imm_i h inst in
  mbind (Obj.magic (fun _ _ -> option_bind)) (fun rs1 ->
    mbind (Obj.magic (fun _ _ -> option_bind)) (fun rd ->
      if bv_eq_const h
           ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
           Big_int_Z.unit_big_int) funct3 coq_F3_LB
      then Some (LOAD (imm, rs1, rd, false, Byte))
      else if bv_eq_const h
                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                Big_int_Z.unit_big_int) funct3 coq_F3_LH
           then Some (LOAD (imm, rs1, rd, false, Half))
           else if bv_eq_const h
                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                     Big_int_Z.unit_big_int) funct3 coq_F3_LW
                then Some (LOAD (imm, rs1, rd, false, Word))
                else if bv_eq_const h
                          ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                          Big_int_Z.unit_big_int) funct3 coq_F3_LD
                     then if is_rv64
                          then Some (LOAD (imm, rs1, rd, false, Doubleword))
                          else None
                     else if bv_eq_const h
                               ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                               Big_int_Z.unit_big_int) funct3 coq_F3_LBU
                          then Some (LOAD (imm, rs1, rd, true, Byte))
                          else if bv_eq_const h
                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                    Big_int_Z.unit_big_int) funct3 coq_F3_LHU
                               then Some (LOAD (imm, rs1, rd, true, Half))
                               else if bv_eq_const h
                                         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                         Big_int_Z.unit_big_int) funct3
                                         coq_F3_LWU
                                    then if is_rv64
                                         then Some (LOAD (imm, rs1, rd, true,
                                                Word))
                                         else None
                                    else None)
      (Obj.magic bv5_to_reg_id h n (extract_rd h inst)))
    (Obj.magic bv5_to_reg_id h n (extract_rs1 h inst))

(** val decode_store :
    coq_BitVec -> bool -> int -> bv -> reg_id instr option **)

let decode_store h is_rv64 n inst =
  let funct3 = extract_funct3 h inst in
  let imm = reconstruct_imm_s h inst in
  mbind (Obj.magic (fun _ _ -> option_bind)) (fun rs1 ->
    mbind (Obj.magic (fun _ _ -> option_bind)) (fun rs2 ->
      if bv_eq_const h
           ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
           Big_int_Z.unit_big_int) funct3 coq_F3_SB
      then Some (STORE (imm, rs1, rs2, Byte))
      else if bv_eq_const h
                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                Big_int_Z.unit_big_int) funct3 coq_F3_SH
           then Some (STORE (imm, rs1, rs2, Half))
           else if bv_eq_const h
                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                     Big_int_Z.unit_big_int) funct3 coq_F3_SW
                then Some (STORE (imm, rs1, rs2, Word))
                else if bv_eq_const h
                          ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                          Big_int_Z.unit_big_int) funct3 coq_F3_SD
                     then if is_rv64
                          then Some (STORE (imm, rs1, rs2, Doubleword))
                          else None
                     else None)
      (Obj.magic bv5_to_reg_id h n (extract_rs2 h inst)))
    (Obj.magic bv5_to_reg_id h n (extract_rs1 h inst))

(** val decode_jalr : coq_BitVec -> int -> bv -> reg_id instr option **)

let decode_jalr h n inst =
  let funct3 = extract_funct3 h inst in
  let imm = reconstruct_imm_i h inst in
  mbind (Obj.magic (fun _ _ -> option_bind)) (fun rs1 ->
    mbind (Obj.magic (fun _ _ -> option_bind)) (fun rd ->
      if bv_eq_const h
           ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
           Big_int_Z.unit_big_int) funct3 Big_int_Z.zero_big_int
      then Some (JALRTYPE (imm, rs1, rd))
      else None) (Obj.magic bv5_to_reg_id h n (extract_rd h inst)))
    (Obj.magic bv5_to_reg_id h n (extract_rs1 h inst))

(** val decode_mtype : coq_BitVec -> int -> bv -> reg_id instr option **)

let decode_mtype h n inst =
  let funct3 = extract_funct3 h inst in
  mbind (Obj.magic (fun _ _ -> option_bind)) (fun rs1 ->
    mbind (Obj.magic (fun _ _ -> option_bind)) (fun rs2 ->
      mbind (Obj.magic (fun _ _ -> option_bind)) (fun rd ->
        if bv_eq_const h
             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
             Big_int_Z.unit_big_int) funct3 coq_F3_MUL
        then Some (MTYPE (rs1, rs2, rd, MUL))
        else if bv_eq_const h
                  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                  Big_int_Z.unit_big_int) funct3 coq_F3_MULH
             then Some (MTYPE (rs1, rs2, rd, MULH))
             else if bv_eq_const h
                       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                       Big_int_Z.unit_big_int) funct3 coq_F3_MULHSU
                  then Some (MTYPE (rs1, rs2, rd, MULHSU))
                  else if bv_eq_const h
                            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                            Big_int_Z.unit_big_int) funct3 coq_F3_MULHU
                       then Some (MTYPE (rs1, rs2, rd, MULHU))
                       else if bv_eq_const h
                                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                 Big_int_Z.unit_big_int) funct3 coq_F3_DIV
                            then Some (MTYPE (rs1, rs2, rd, DIV))
                            else if bv_eq_const h
                                      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                      Big_int_Z.unit_big_int) funct3
                                      coq_F3_DIVU
                                 then Some (MTYPE (rs1, rs2, rd, DIVU))
                                 else if bv_eq_const h
                                           ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                           Big_int_Z.unit_big_int) funct3
                                           coq_F3_REM
                                      then Some (MTYPE (rs1, rs2, rd, REM))
                                      else if bv_eq_const h
                                                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                Big_int_Z.unit_big_int)
                                                funct3 coq_F3_REMU
                                           then Some (MTYPE (rs1, rs2, rd,
                                                  REMU))
                                           else None)
        (Obj.magic bv5_to_reg_id h n (extract_rd h inst)))
      (Obj.magic bv5_to_reg_id h n (extract_rs2 h inst)))
    (Obj.magic bv5_to_reg_id h n (extract_rs1 h inst))

(** val decode_mtypew : coq_BitVec -> int -> bv -> reg_id instr option **)

let decode_mtypew h n inst =
  let funct3 = extract_funct3 h inst in
  mbind (Obj.magic (fun _ _ -> option_bind)) (fun rs1 ->
    mbind (Obj.magic (fun _ _ -> option_bind)) (fun rs2 ->
      mbind (Obj.magic (fun _ _ -> option_bind)) (fun rd ->
        if bv_eq_const h
             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
             Big_int_Z.unit_big_int) funct3 coq_F3_MUL
        then Some (MTYPEW (rs1, rs2, rd, MULW))
        else if bv_eq_const h
                  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                  Big_int_Z.unit_big_int) funct3 coq_F3_DIV
             then Some (MTYPEW (rs1, rs2, rd, DIVW))
             else if bv_eq_const h
                       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                       Big_int_Z.unit_big_int) funct3 coq_F3_DIVU
                  then Some (MTYPEW (rs1, rs2, rd, DIVUW))
                  else if bv_eq_const h
                            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                            Big_int_Z.unit_big_int) funct3 coq_F3_REM
                       then Some (MTYPEW (rs1, rs2, rd, REMW))
                       else if bv_eq_const h
                                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                 Big_int_Z.unit_big_int) funct3 coq_F3_REMU
                            then Some (MTYPEW (rs1, rs2, rd, REMUW))
                            else None)
        (Obj.magic bv5_to_reg_id h n (extract_rd h inst)))
      (Obj.magic bv5_to_reg_id h n (extract_rs2 h inst)))
    (Obj.magic bv5_to_reg_id h n (extract_rs1 h inst))

(** val decode_atype :
    coq_BitVec -> bool -> int -> bv -> reg_id instr option **)

let decode_atype h is_rv64 n inst =
  let funct3 = extract_funct3 h inst in
  let funct5 = extract_funct5 h inst in
  let aq = extract_aq h inst in
  let rl = extract_rl h inst in
  mbind (Obj.magic (fun _ _ -> option_bind)) (fun rs1 ->
    mbind (Obj.magic (fun _ _ -> option_bind)) (fun rs2 ->
      mbind (Obj.magic (fun _ _ -> option_bind)) (fun rd ->
        let width_opt =
          if bv_eq_const h
               ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
               Big_int_Z.unit_big_int) funct3 coq_F3_AMO_W
          then Some Word
          else if bv_eq_const h
                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                    Big_int_Z.unit_big_int) funct3 coq_F3_AMO_D
               then if is_rv64 then Some Doubleword else None
               else None
        in
        mbind (Obj.magic (fun _ _ -> option_bind)) (fun width ->
          if bv_eq_const h
               ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
               (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)) funct5
               coq_F5_LR
          then Some (ATYPE (rs1, rs2, rd, width, aq, rl, LR))
          else if bv_eq_const h
                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))
                    funct5 coq_F5_SC
               then Some (ATYPE (rs1, rs2, rd, width, aq, rl, SC))
               else if bv_eq_const h
                         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                         (Big_int_Z.mult_int_big_int 2
                         Big_int_Z.unit_big_int)) funct5 coq_F5_AMOSWAP
                    then Some (ATYPE (rs1, rs2, rd, width, aq, rl, AMOSWAP))
                    else if bv_eq_const h
                              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                              (Big_int_Z.mult_int_big_int 2
                              Big_int_Z.unit_big_int)) funct5 coq_F5_AMOADD
                         then Some (ATYPE (rs1, rs2, rd, width, aq, rl,
                                AMOADD))
                         else if bv_eq_const h
                                   ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                   (Big_int_Z.mult_int_big_int 2
                                   Big_int_Z.unit_big_int)) funct5
                                   coq_F5_AMOXOR
                              then Some (ATYPE (rs1, rs2, rd, width, aq, rl,
                                     AMOXOR))
                              else if bv_eq_const h
                                        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                        (Big_int_Z.mult_int_big_int 2
                                        Big_int_Z.unit_big_int)) funct5
                                        coq_F5_AMOAND
                                   then Some (ATYPE (rs1, rs2, rd, width, aq,
                                          rl, AMOAND))
                                   else if bv_eq_const h
                                             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                             (Big_int_Z.mult_int_big_int 2
                                             Big_int_Z.unit_big_int)) funct5
                                             coq_F5_AMOOR
                                        then Some (ATYPE (rs1, rs2, rd,
                                               width, aq, rl, AMOOR))
                                        else if bv_eq_const h
                                                  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                  (Big_int_Z.mult_int_big_int 2
                                                  Big_int_Z.unit_big_int))
                                                  funct5 coq_F5_AMOMIN
                                             then Some (ATYPE (rs1, rs2, rd,
                                                    width, aq, rl, AMOMIN))
                                             else if bv_eq_const h
                                                       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                       (Big_int_Z.mult_int_big_int 2
                                                       Big_int_Z.unit_big_int))
                                                       funct5 coq_F5_AMOMAX
                                                  then Some (ATYPE (rs1, rs2,
                                                         rd, width, aq, rl,
                                                         AMOMAX))
                                                  else if bv_eq_const h
                                                            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                            (Big_int_Z.mult_int_big_int 2
                                                            Big_int_Z.unit_big_int))
                                                            funct5
                                                            coq_F5_AMOMINU
                                                       then Some (ATYPE (rs1,
                                                              rs2, rd, width,
                                                              aq, rl,
                                                              AMOMINU))
                                                       else if bv_eq_const h
                                                                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                 (Big_int_Z.mult_int_big_int 2
                                                                 Big_int_Z.unit_big_int))
                                                                 funct5
                                                                 coq_F5_AMOMAXU
                                                            then Some (ATYPE
                                                                   (rs1, rs2,
                                                                   rd, width,
                                                                   aq, rl,
                                                                   AMOMAXU))
                                                            else None)
          (Obj.magic width_opt))
        (Obj.magic bv5_to_reg_id h n (extract_rd h inst)))
      (Obj.magic bv5_to_reg_id h n (extract_rs2 h inst)))
    (Obj.magic bv5_to_reg_id h n (extract_rs1 h inst))

(** val decode_priv : coq_BitVec -> int -> bv -> reg_id instr option **)

let decode_priv h _ inst =
  let funct12 = reconstruct_imm_i h inst in
  let rs1 = extract_rs1 h inst in
  let rd = extract_rd h inst in
  if bv_eq_const h (Big_int_Z.mult_int_big_int 2
       (Big_int_Z.mult_int_big_int 2
       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
       Big_int_Z.unit_big_int))) funct12 coq_F12_MRET
  then if bv_eq_const h
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)) rs1
            Big_int_Z.zero_big_int
       then if bv_eq_const h
                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                 (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)) rd
                 Big_int_Z.zero_big_int
            then Some MRET
            else None
       else None
  else None

(** val decode_fence : coq_BitVec -> int -> bv -> reg_id instr option **)

let decode_fence h _ inst =
  let funct3 = extract_funct3 h inst in
  let rs1 = extract_rs1 h inst in
  let rd = extract_rd h inst in
  if bv_eq_const h
       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
       Big_int_Z.unit_big_int) funct3 coq_F3_FENCE
  then if bv_eq_const h
            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
            (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)) rs1
            Big_int_Z.zero_big_int
       then if bv_eq_const h
                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                 (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)) rd
                 Big_int_Z.zero_big_int
            then let pred =
                   h.bv_extract (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     Big_int_Z.unit_big_int)))))
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                     Big_int_Z.unit_big_int)))) (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))
                     inst
                 in
                 let succ =
                   h.bv_extract (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     Big_int_Z.unit_big_int)))))
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2
                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                     (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))))
                     (Big_int_Z.mult_int_big_int 2
                     (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int))
                     inst
                 in
                 Some (FENCE (pred, succ))
            else None
       else None
  else None

(** val decode_csrtype : coq_BitVec -> int -> bv -> reg_id instr option **)

let decode_csrtype h n inst =
  let funct3 = extract_funct3 h inst in
  let csr = reconstruct_imm_i h inst in
  if bv_eq_const h
       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
       Big_int_Z.unit_big_int) funct3 coq_F3_PRIV
  then decode_priv h n inst
  else mbind (Obj.magic (fun _ _ -> option_bind)) (fun rd ->
         if bv_eq_const h
              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
              Big_int_Z.unit_big_int) funct3 coq_F3_CSRRW
         then mbind (Obj.magic (fun _ _ -> option_bind)) (fun rs1 -> Some
                (CSRTYPE (csr, rs1, rd, CSRRW)))
                (Obj.magic bv5_to_reg_id h n (extract_rs1 h inst))
         else if bv_eq_const h
                   ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                   Big_int_Z.unit_big_int) funct3 coq_F3_CSRRS
              then mbind (Obj.magic (fun _ _ -> option_bind)) (fun rs1 ->
                     Some (CSRTYPE (csr, rs1, rd, CSRRS)))
                     (Obj.magic bv5_to_reg_id h n (extract_rs1 h inst))
              else if bv_eq_const h
                        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                        Big_int_Z.unit_big_int) funct3 coq_F3_CSRRC
                   then mbind (Obj.magic (fun _ _ -> option_bind))
                          (fun rs1 -> Some (CSRTYPE (csr, rs1, rd, CSRRC)))
                          (Obj.magic bv5_to_reg_id h n (extract_rs1 h inst))
                   else if bv_eq_const h
                             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                             Big_int_Z.unit_big_int) funct3 coq_F3_CSRRWI
                        then let uimm = extract_rs1 h inst in
                             Some (CSRITYPE (csr, uimm, rd, CSRRWI))
                        else if bv_eq_const h
                                  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                  Big_int_Z.unit_big_int) funct3 coq_F3_CSRRSI
                             then let uimm = extract_rs1 h inst in
                                  Some (CSRITYPE (csr, uimm, rd, CSRRSI))
                             else if bv_eq_const h
                                       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                       Big_int_Z.unit_big_int) funct3
                                       coq_F3_CSRRCI
                                  then let uimm = extract_rs1 h inst in
                                       Some (CSRITYPE (csr, uimm, rd, CSRRCI))
                                  else None)
         (Obj.magic bv5_to_reg_id h n (extract_rd h inst))

(** val decode_fload : coq_BitVec -> int -> bv -> reg_id instr option **)

let decode_fload h n inst =
  let funct3 = extract_funct3 h inst in
  let imm = reconstruct_imm_i h inst in
  mbind (Obj.magic (fun _ _ -> option_bind)) (fun rs1 ->
    mbind (Obj.magic (fun _ _ -> option_bind)) (fun fd ->
      if bv_eq_const h
           ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
           Big_int_Z.unit_big_int) funct3 coq_F3_FLW
      then Some (FLOAD (imm, rs1, fd))
      else None) (Obj.magic bv5_to_reg_id h n (extract_rd h inst)))
    (Obj.magic bv5_to_reg_id h n (extract_rs1 h inst))

(** val decode_fstore : coq_BitVec -> int -> bv -> reg_id instr option **)

let decode_fstore h n inst =
  let funct3 = extract_funct3 h inst in
  let imm = reconstruct_imm_s h inst in
  mbind (Obj.magic (fun _ _ -> option_bind)) (fun rs1 ->
    mbind (Obj.magic (fun _ _ -> option_bind)) (fun fs2 ->
      if bv_eq_const h
           ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
           Big_int_Z.unit_big_int) funct3 coq_F3_FSW
      then Some (FSTORE (imm, rs1, fs2))
      else None) (Obj.magic bv5_to_reg_id h n (extract_rs2 h inst)))
    (Obj.magic bv5_to_reg_id h n (extract_rs1 h inst))

(** val decode_ffma : coq_BitVec -> int -> bv -> bv -> reg_id instr option **)

let decode_ffma h n inst opcode =
  let fmt = extract_fmt h inst in
  let rm = extract_rm h inst in
  mbind (Obj.magic (fun _ _ -> option_bind)) (fun fs1 ->
    mbind (Obj.magic (fun _ _ -> option_bind)) (fun fs2 ->
      mbind (Obj.magic (fun _ _ -> option_bind)) (fun fs3 ->
        mbind (Obj.magic (fun _ _ -> option_bind)) (fun fd ->
          if bv_eq_const h (Big_int_Z.mult_int_big_int 2
               Big_int_Z.unit_big_int) fmt coq_FMT_S
          then if bv_eq_const h
                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                    Big_int_Z.unit_big_int)) opcode coq_MADD
               then Some (FFMA (fs1, fs2, fs3, fd, rm, FMADD_S))
               else if bv_eq_const h
                         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                         Big_int_Z.unit_big_int)) opcode coq_MSUB
                    then Some (FFMA (fs1, fs2, fs3, fd, rm, FMSUB_S))
                    else if bv_eq_const h
                              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                              Big_int_Z.unit_big_int)) opcode coq_NMADD
                         then Some (FFMA (fs1, fs2, fs3, fd, rm, FNMADD_S))
                         else if bv_eq_const h
                                   ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                   ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                   Big_int_Z.unit_big_int)) opcode coq_NMSUB
                              then Some (FFMA (fs1, fs2, fs3, fd, rm,
                                     FNMSUB_S))
                              else None
          else None) (Obj.magic bv5_to_reg_id h n (extract_rd h inst)))
        (Obj.magic bv5_to_reg_id h n (extract_rs3 h inst)))
      (Obj.magic bv5_to_reg_id h n (extract_rs2 h inst)))
    (Obj.magic bv5_to_reg_id h n (extract_rs1 h inst))

(** val decode_op_fp : coq_BitVec -> int -> bv -> reg_id instr option **)

let decode_op_fp h n inst =
  let funct7 = extract_funct7 h inst in
  let funct3 = extract_funct3 h inst in
  let rm = extract_rm h inst in
  let rs2_bv = extract_rs2 h inst in
  mbind (Obj.magic (fun _ _ -> option_bind)) (fun fs1 ->
    mbind (Obj.magic (fun _ _ -> option_bind)) (fun fd ->
      if bv_eq_const h
           ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
           ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
           Big_int_Z.unit_big_int)) funct7 coq_F7_FADD_S
      then mbind (Obj.magic (fun _ _ -> option_bind)) (fun fs2 -> Some
             (FARITH (fs1, fs2, fd, rm, FADD_S)))
             (Obj.magic bv5_to_reg_id h n rs2_bv)
      else if bv_eq_const h
                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                Big_int_Z.unit_big_int)) funct7 coq_F7_FSUB_S
           then mbind (Obj.magic (fun _ _ -> option_bind)) (fun fs2 -> Some
                  (FARITH (fs1, fs2, fd, rm, FSUB_S)))
                  (Obj.magic bv5_to_reg_id h n rs2_bv)
           else if bv_eq_const h
                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                     Big_int_Z.unit_big_int)) funct7 coq_F7_FMUL_S
                then mbind (Obj.magic (fun _ _ -> option_bind)) (fun fs2 ->
                       Some (FARITH (fs1, fs2, fd, rm, FMUL_S)))
                       (Obj.magic bv5_to_reg_id h n rs2_bv)
                else if bv_eq_const h
                          ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                          ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                          Big_int_Z.unit_big_int)) funct7 coq_F7_FDIV_S
                     then mbind (Obj.magic (fun _ _ -> option_bind))
                            (fun fs2 -> Some (FARITH (fs1, fs2, fd, rm,
                            FDIV_S))) (Obj.magic bv5_to_reg_id h n rs2_bv)
                     else if bv_eq_const h
                               ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                               ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                               Big_int_Z.unit_big_int)) funct7 coq_F7_FSQRT_S
                          then if bv_eq_const h
                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                    (Big_int_Z.mult_int_big_int 2
                                    Big_int_Z.unit_big_int)) rs2_bv
                                    Big_int_Z.zero_big_int
                               then Some (FSQRT (fs1, fd, rm))
                               else None
                          else if bv_eq_const h
                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                    Big_int_Z.unit_big_int)) funct7
                                    coq_F7_FSGNJ_S
                               then mbind
                                      (Obj.magic (fun _ _ -> option_bind))
                                      (fun fs2 ->
                                      if bv_eq_const h
                                           ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                           Big_int_Z.unit_big_int) funct3
                                           coq_F3_FSGNJ_S
                                      then Some (FSGNJ (fs1, fs2, fd,
                                             FSGNJ_S))
                                      else if bv_eq_const h
                                                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                Big_int_Z.unit_big_int)
                                                funct3 coq_F3_FSGNJN_S
                                           then Some (FSGNJ (fs1, fs2, fd,
                                                  FSGNJN_S))
                                           else if bv_eq_const h
                                                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                     Big_int_Z.unit_big_int)
                                                     funct3 coq_F3_FSGNJX_S
                                                then Some (FSGNJ (fs1, fs2,
                                                       fd, FSGNJX_S))
                                                else None)
                                      (Obj.magic bv5_to_reg_id h n rs2_bv)
                               else if bv_eq_const h
                                         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                         Big_int_Z.unit_big_int)) funct7
                                         coq_F7_FMINMAX_S
                                    then mbind
                                           (Obj.magic (fun _ _ ->
                                             option_bind))
                                           (fun fs2 ->
                                           if bv_eq_const h
                                                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                Big_int_Z.unit_big_int)
                                                funct3 coq_F3_FMIN_S
                                           then Some (FMINMAX (fs1, fs2, fd,
                                                  FMIN_S))
                                           else if bv_eq_const h
                                                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                     Big_int_Z.unit_big_int)
                                                     funct3 coq_F3_FMAX_S
                                                then Some (FMINMAX (fs1, fs2,
                                                       fd, FMAX_S))
                                                else None)
                                           (Obj.magic bv5_to_reg_id h n
                                             rs2_bv)
                                    else if bv_eq_const h
                                              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                              Big_int_Z.unit_big_int)) funct7
                                              coq_F7_FCMP_S
                                         then mbind
                                                (Obj.magic (fun _ _ ->
                                                  option_bind))
                                                (fun fs2 ->
                                                if bv_eq_const h
                                                     ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                     Big_int_Z.unit_big_int)
                                                     funct3 coq_F3_FEQ_S
                                                then Some (FCMP (fs1, fs2,
                                                       fd, FEQ_S))
                                                else if bv_eq_const h
                                                          ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                          Big_int_Z.unit_big_int)
                                                          funct3 coq_F3_FLT_S
                                                     then Some (FCMP (fs1,
                                                            fs2, fd, FLT_S))
                                                     else if bv_eq_const h
                                                               ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                               Big_int_Z.unit_big_int)
                                                               funct3
                                                               coq_F3_FLE_S
                                                          then Some (FCMP
                                                                 (fs1, fs2,
                                                                 fd, FLE_S))
                                                          else None)
                                                (Obj.magic bv5_to_reg_id h n
                                                  rs2_bv)
                                         else if bv_eq_const h
                                                   ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                   ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                   Big_int_Z.unit_big_int))
                                                   funct7 coq_F7_FCVT_W_S
                                              then if bv_eq_const h
                                                        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                        (Big_int_Z.mult_int_big_int 2
                                                        Big_int_Z.unit_big_int))
                                                        rs2_bv coq_RS2_FCVT_W
                                                   then Some (FCVT_F2I (fs1,
                                                          fd, rm, FCVT_W_S))
                                                   else if bv_eq_const h
                                                             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                             (Big_int_Z.mult_int_big_int 2
                                                             Big_int_Z.unit_big_int))
                                                             rs2_bv
                                                             coq_RS2_FCVT_WU
                                                        then Some (FCVT_F2I
                                                               (fs1, fd, rm,
                                                               FCVT_WU_S))
                                                        else if bv_eq_const h
                                                                  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                  (Big_int_Z.mult_int_big_int 2
                                                                  Big_int_Z.unit_big_int))
                                                                  rs2_bv
                                                                  coq_RS2_FCVT_L
                                                             then Some
                                                                    (FCVT_F2I64
                                                                    (fs1, fd,
                                                                    rm,
                                                                    FCVT_L_S))
                                                             else if 
                                                                    bv_eq_const
                                                                    h
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    Big_int_Z.unit_big_int))
                                                                    rs2_bv
                                                                    coq_RS2_FCVT_LU
                                                                  then 
                                                                    Some
                                                                    (FCVT_F2I64
                                                                    (fs1, fd,
                                                                    rm,
                                                                    FCVT_LU_S))
                                                                  else None
                                              else if bv_eq_const h
                                                        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                        Big_int_Z.unit_big_int))
                                                        funct7 coq_F7_FCVT_S_W
                                                   then if bv_eq_const h
                                                             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                             (Big_int_Z.mult_int_big_int 2
                                                             Big_int_Z.unit_big_int))
                                                             rs2_bv
                                                             coq_RS2_FCVT_W
                                                        then Some (FCVT_I2F
                                                               (fs1, fd, rm,
                                                               FCVT_S_W))
                                                        else if bv_eq_const h
                                                                  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                  (Big_int_Z.mult_int_big_int 2
                                                                  Big_int_Z.unit_big_int))
                                                                  rs2_bv
                                                                  coq_RS2_FCVT_WU
                                                             then Some
                                                                    (FCVT_I2F
                                                                    (fs1, fd,
                                                                    rm,
                                                                    FCVT_S_WU))
                                                             else if 
                                                                    bv_eq_const
                                                                    h
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    Big_int_Z.unit_big_int))
                                                                    rs2_bv
                                                                    coq_RS2_FCVT_L
                                                                  then 
                                                                    Some
                                                                    (FCVT_I642F
                                                                    (fs1, fd,
                                                                    rm,
                                                                    FCVT_S_L))
                                                                  else 
                                                                    if 
                                                                    bv_eq_const
                                                                    h
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    Big_int_Z.unit_big_int))
                                                                    rs2_bv
                                                                    coq_RS2_FCVT_LU
                                                                    then 
                                                                    Some
                                                                    (FCVT_I642F
                                                                    (fs1, fd,
                                                                    rm,
                                                                    FCVT_S_LU))
                                                                    else None
                                                   else if bv_eq_const h
                                                             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                             Big_int_Z.unit_big_int))
                                                             funct7
                                                             coq_F7_FMV_X_W
                                                        then if bv_eq_const h
                                                                  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                  (Big_int_Z.mult_int_big_int 2
                                                                  Big_int_Z.unit_big_int))
                                                                  rs2_bv
                                                                  Big_int_Z.zero_big_int
                                                             then if 
                                                                    bv_eq_const
                                                                    h
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    Big_int_Z.unit_big_int)
                                                                    funct3
                                                                    coq_F3_FMV_X_W
                                                                  then 
                                                                    Some
                                                                    (FMV_X_W
                                                                    (fs1, fd))
                                                                  else 
                                                                    if 
                                                                    bv_eq_const
                                                                    h
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    Big_int_Z.unit_big_int)
                                                                    funct3
                                                                    coq_F3_FCLASS_S
                                                                    then 
                                                                    Some
                                                                    (FCLASS
                                                                    (fs1, fd))
                                                                    else None
                                                             else None
                                                        else if bv_eq_const h
                                                                  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                  Big_int_Z.unit_big_int))
                                                                  funct7
                                                                  coq_F7_FMV_W_X
                                                             then if 
                                                                    bv_eq_const
                                                                    h
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    (Big_int_Z.mult_int_big_int 2
                                                                    Big_int_Z.unit_big_int))
                                                                    rs2_bv
                                                                    Big_int_Z.zero_big_int
                                                                  then 
                                                                    Some
                                                                    (FMV_W_X
                                                                    (fs1, fd))
                                                                  else None
                                                             else None)
      (Obj.magic bv5_to_reg_id h n (extract_rd h inst)))
    (Obj.magic bv5_to_reg_id h n (extract_rs1 h inst))

(** val option_to_instr :
    coq_BitVec -> int -> reg_id instr option -> reg_id instr **)

let option_to_instr _ _ = function
| Some i -> i
| None -> ILLEGAL

(** val decode : coq_BitVec -> bool -> int -> bv -> reg_id instr option **)

let decode h is_rv64 n inst =
  let opcode = extract_opcode h inst in
  let result =
    if bv_eq_const h
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
         Big_int_Z.unit_big_int)) opcode coq_OP
    then let funct7 = extract_funct7 h inst in
         if bv_eq_const h
              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
              Big_int_Z.unit_big_int)) funct7 coq_F7_MULDIV
         then decode_mtype h n inst
         else decode_rtype h n inst
    else if bv_eq_const h
              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
              ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
              Big_int_Z.unit_big_int)) opcode coq_OP_IMM
         then let funct3 = extract_funct3 h inst in
              if bv_eq_const h
                   ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                   Big_int_Z.unit_big_int) funct3 coq_F3_SLL
              then decode_shiftiop h is_rv64 n inst
              else if bv_eq_const h
                        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                        Big_int_Z.unit_big_int) funct3 coq_F3_SR
                   then decode_shiftiop h is_rv64 n inst
                   else decode_itype h n inst
         else if bv_eq_const h
                   ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                   ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                   Big_int_Z.unit_big_int)) opcode coq_BRANCH
              then decode_btype h n inst
              else if bv_eq_const h
                        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                        ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                        Big_int_Z.unit_big_int)) opcode coq_LUI_OP
                   then decode_utype h n inst opcode
                   else if bv_eq_const h
                             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                             ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                             Big_int_Z.unit_big_int)) opcode coq_AUIPC_OP
                        then decode_utype h n inst opcode
                        else if bv_eq_const h
                                  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                  ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                  Big_int_Z.unit_big_int)) opcode coq_JAL_OP
                             then decode_jtype h n inst
                             else if bv_eq_const h
                                       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                       ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                       Big_int_Z.unit_big_int)) opcode
                                       coq_OP_32
                                  then let funct7 = extract_funct7 h inst in
                                       if bv_eq_const h
                                            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                            Big_int_Z.unit_big_int)) funct7
                                            coq_F7_MULDIV
                                       then decode_mtypew h n inst
                                       else decode_rtypew h n inst
                                  else if bv_eq_const h
                                            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                            ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                            Big_int_Z.unit_big_int)) opcode
                                            coq_OP_IMM_32
                                       then decode_addiwop h n inst
                                       else if bv_eq_const h
                                                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                 ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                 Big_int_Z.unit_big_int))
                                                 opcode coq_LOAD_OP
                                            then decode_load h is_rv64 n inst
                                            else if bv_eq_const h
                                                      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                      ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                      Big_int_Z.unit_big_int))
                                                      opcode coq_STORE_OP
                                                 then decode_store h is_rv64
                                                        n inst
                                                 else if bv_eq_const h
                                                           ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                           ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                           Big_int_Z.unit_big_int))
                                                           opcode coq_JALR_OP
                                                      then decode_jalr h n
                                                             inst
                                                      else if bv_eq_const h
                                                                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                Big_int_Z.unit_big_int))
                                                                opcode
                                                                coq_AMO_OP
                                                           then decode_atype
                                                                  h is_rv64 n
                                                                  inst
                                                           else if bv_eq_const
                                                                    h
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    Big_int_Z.unit_big_int))
                                                                    opcode
                                                                    coq_SYSTEM_OP
                                                                then 
                                                                  decode_csrtype
                                                                    h n inst
                                                                else 
                                                                  if 
                                                                    bv_eq_const
                                                                    h
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    Big_int_Z.unit_big_int))
                                                                    opcode
                                                                    coq_MISC_MEM
                                                                  then 
                                                                    decode_fence
                                                                    h n inst
                                                                  else 
                                                                    if 
                                                                    bv_eq_const
                                                                    h
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    Big_int_Z.unit_big_int))
                                                                    opcode
                                                                    coq_LOAD_FP
                                                                    then 
                                                                    decode_fload
                                                                    h n inst
                                                                    else 
                                                                    if 
                                                                    bv_eq_const
                                                                    h
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    Big_int_Z.unit_big_int))
                                                                    opcode
                                                                    coq_STORE_FP
                                                                    then 
                                                                    decode_fstore
                                                                    h n inst
                                                                    else 
                                                                    if 
                                                                    bv_eq_const
                                                                    h
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    Big_int_Z.unit_big_int))
                                                                    opcode
                                                                    coq_OP_FP
                                                                    then 
                                                                    decode_op_fp
                                                                    h n inst
                                                                    else 
                                                                    if 
                                                                    bv_eq_const
                                                                    h
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    Big_int_Z.unit_big_int))
                                                                    opcode
                                                                    coq_MADD
                                                                    then 
                                                                    decode_ffma
                                                                    h n inst
                                                                    opcode
                                                                    else 
                                                                    if 
                                                                    bv_eq_const
                                                                    h
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    Big_int_Z.unit_big_int))
                                                                    opcode
                                                                    coq_MSUB
                                                                    then 
                                                                    decode_ffma
                                                                    h n inst
                                                                    opcode
                                                                    else 
                                                                    if 
                                                                    bv_eq_const
                                                                    h
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    Big_int_Z.unit_big_int))
                                                                    opcode
                                                                    coq_NMADD
                                                                    then 
                                                                    decode_ffma
                                                                    h n inst
                                                                    opcode
                                                                    else 
                                                                    if 
                                                                    bv_eq_const
                                                                    h
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
                                                                    Big_int_Z.unit_big_int))
                                                                    opcode
                                                                    coq_NMSUB
                                                                    then 
                                                                    decode_ffma
                                                                    h n inst
                                                                    opcode
                                                                    else None
  in
  Some (option_to_instr h n result)
