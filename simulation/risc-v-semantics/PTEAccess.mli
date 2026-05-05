open Address
open BinNat
open CategoryOps
open Function
open ITreeDefinition
open PTE
open Subevent
open VMConfig
open Arch
open Data

type __ = Obj.t

val read_pte :
  coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PhysAddr -> (__
  Events.coq_PMemE, coq_PTE option) itree

val write_pte :
  coq_BitVec -> vm_mode -> coq_VMConfig -> coq_PhysAddr -> coq_PTE -> (__
  Events.coq_PMemE, unit option) itree
