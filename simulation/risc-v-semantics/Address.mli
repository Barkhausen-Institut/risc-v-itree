open BinInt
open BinNat
open VMConfig
open Data

type coq_VirtAddr =
  bv
  (* singleton inductive, whose constructor was Build_VirtAddr *)

type coq_PhysAddr =
  bv
  (* singleton inductive, whose constructor was Build_PhysAddr *)

type coq_VPN = bv
  (* singleton inductive, whose constructor was Build_VPN *)

type coq_PPN = bv
  (* singleton inductive, whose constructor was Build_PPN *)

type coq_PageOffset = bv

val extract_vpn :
  coq_BitVec -> vm_mode -> coq_VMConfig -> coq_VirtAddr -> coq_VPN

val extract_offset :
  coq_BitVec -> vm_mode -> coq_VMConfig -> coq_VirtAddr -> coq_PageOffset

val construct_paddr :
  coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PPN -> coq_PageOffset ->
  coq_PhysAddr

val ppn_is_superpage_aligned :
  coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PPN -> Big_int_Z.big_int ->
  bool
