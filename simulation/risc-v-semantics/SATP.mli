open Address
open VMConfig
open Data

type coq_SatpMode =
| Bare
| Sv32_mode
| Sv39_mode
| Sv48_mode
| Sv57_mode

val satp_reg_size : vm_mode -> Big_int_Z.big_int

type coq_SATP = bv
  (* singleton inductive, whose constructor was Build_SATP *)

val extract_satp_mode :
  coq_BitVec -> vm_mode -> coq_VMConfig -> coq_SATP -> coq_SatpMode

val extract_satp_ppn :
  coq_BitVec -> vm_mode -> coq_VMConfig -> coq_SATP -> coq_PPN
