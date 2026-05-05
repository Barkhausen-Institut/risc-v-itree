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

(** val extract_vpn :
    coq_BitVec -> vm_mode -> coq_VMConfig -> coq_VirtAddr -> coq_VPN **)

let extract_vpn h _ h0 va =
  h.bv_extract h0.vaddr_width (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))) h0.vpn_width va

(** val extract_offset :
    coq_BitVec -> vm_mode -> coq_VMConfig -> coq_VirtAddr -> coq_PageOffset **)

let extract_offset h _ h0 va =
  h.bv_extract h0.vaddr_width Big_int_Z.zero_big_int
    (Big_int_Z.mult_int_big_int 2 (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))) va

(** val construct_paddr :
    coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PPN -> coq_PageOffset ->
    coq_PhysAddr **)

let construct_paddr h _ h0 ppn offset =
  h.bv_concat h0.ppn_width (Big_int_Z.mult_int_big_int 2
    (Big_int_Z.mult_int_big_int 2
    ((fun x -> Big_int_Z.succ_big_int (Big_int_Z.mult_int_big_int 2 x))
    Big_int_Z.unit_big_int))) h0.paddr_width ppn offset

(** val ppn_is_superpage_aligned :
    coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PPN -> Big_int_Z.big_int ->
    bool **)

let ppn_is_superpage_aligned h _ h0 ppn level =
  if N.eqb level Big_int_Z.zero_big_int
  then true
  else let lower_bits = N.mul level h0.vpn_bits_per_level in
       Z.eqb
         (h.bv_to_Z lower_bits
           (h.bv_extract h0.ppn_width Big_int_Z.zero_big_int lower_bits ppn))
         Big_int_Z.zero_big_int
