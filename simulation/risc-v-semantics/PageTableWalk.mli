open Address
open BinNat
open Datatypes
open ITreeDefinition
open PTE
open PTEAccess
open VMConfig
open Data

type __ = Obj.t

type coq_Privilege =
| User
| Supervisor
| Machine

type coq_PTWError =
| PTW_Invalid_PTE
| PTW_Access_Fault
| PTW_Permission_Fault
| PTW_Misaligned
| PTW_Invalid_Address
| PTW_PTE_Update

val extract_vpn_level :
  coq_BitVec -> vm_mode -> coq_VMConfig -> coq_VPN -> Big_int_Z.big_int -> bv

val compute_pte_address :
  coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PPN -> bv -> coq_PhysAddr

val check_permissions :
  coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PTE -> Events.coq_AccessType
  -> coq_Privilege -> bool -> bool -> bool

val handle_superpage :
  coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PPN -> coq_VPN ->
  Big_int_Z.big_int -> coq_PPN

val update_PTE_Bits :
  coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PTE -> Events.coq_AccessType
  -> coq_PTE option

type coq_PTWResult = { ptw_ppn : coq_PPN; ptw_pte : coq_PTE;
                       ptw_level : Big_int_Z.big_int;
                       ptw_pte_addr : coq_PhysAddr }

val pt_walk :
  coq_BitVec -> vm_mode -> coq_VMConfig -> int -> coq_VPN -> coq_PPN ->
  Events.coq_AccessType -> coq_Privilege -> bool -> bool -> bool -> (__
  Events.coq_PMemE, (coq_PTWResult option, coq_PTWError) sum) itree
