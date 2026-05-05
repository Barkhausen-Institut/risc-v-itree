open Address
open Datatypes
open VMConfig
open Data

type coq_PTEFlags = { flag_V : bool; flag_R : bool; flag_W : bool;
                      flag_X : bool; flag_U : bool; flag_G : bool;
                      flag_A : bool; flag_D : bool }

type coq_PTE = bv
  (* singleton inductive, whose constructor was Build_PTE *)

val extract_ppn : coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PTE -> coq_PPN

val extract_flags :
  coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PTE -> coq_PTEFlags

val extract_rsw : coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PTE -> bv

val pte_is_valid : coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PTE -> bool

val pte_is_leaf : coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PTE -> bool

val bool_to_bv_bit : coq_BitVec -> bool -> bv

val flags_to_bv : coq_BitVec -> coq_PTEFlags -> bv

val make_pte :
  coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PPN -> coq_PTEFlags -> bv ->
  coq_PTE
