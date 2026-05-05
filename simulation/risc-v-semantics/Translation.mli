open Address
open BinInt
open BinNat
open Datatypes
open ITreeDefinition
open PageTableWalk
open SATP
open VMConfig
open Data

type __ = Obj.t

type coq_TranslationError =
| TE_InvalidAddress
| TE_PageFault
| TE_AccessFault
| TE_PermissionFault
| TE_PTE_Update

val ptw_error_to_trans_error : coq_PTWError -> coq_TranslationError

val check_canonical :
  coq_BitVec -> vm_mode -> coq_VMConfig -> coq_VirtAddr -> bool

val translate :
  coq_BitVec -> vm_mode -> coq_VMConfig -> coq_VirtAddr ->
  Events.coq_AccessType -> coq_Privilege -> coq_SATP -> bool -> bool -> bool
  -> (__ Events.coq_PMemE, (coq_PhysAddr, coq_TranslationError) sum) itree
