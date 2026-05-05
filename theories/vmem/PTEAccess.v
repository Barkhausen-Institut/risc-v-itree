(* ******************************************************************* *)
(*                                                                     *)
(*   PTEAccess.v                                                       *)
(*   Monadic PTE access using physical memory events                  *)
(*                                                                     *)
(* ******************************************************************* *)

From ITree Require Import
     ITree
     Basics.Monad
     Core.ITreeDefinition.

From Stdlib Require Import NArith.NArith.
From RiscVITree.vmem Require Import VMConfig Address PTE.
From RiscVITree Require Import data events arch.

Local Open Scope itree_scope.
Import ITreeNotations.

Section PTEAccess.
  Context `{BitVec}.

  (** Read a PTE from physical memory using PMemE event
      Correspondence to Sail: read_pte -> mem_read_priv *)
  Definition read_pte {mode : vm_mode} `{HC: VMConfig mode}
      (pa : PhysAddr) : itree (PMemE paddr_width) (option (@PTE _ mode HC)) :=
    (* Trigger PMemRead event for doubleword (64-bit PTE for Sv39+, 32-bit for Sv32) *)
    let paddr_bv := paddr_bits pa in
    let width := if (pte_size =? 32)%N then Word else Doubleword in
    result <- trigger (PMemRead paddr_width paddr_bv width false);;
    match result with
    | Ok data =>
        (* Data is bv (width_to_bits width), zero-extend to pte_size if needed *)
        let pte_bits_ext := zero_extend pte_size data in
        Ret (Some {| pte_bits := pte_bits_ext |})
    | Err _ =>
        (* Memory read failed *)
        Ret None
    end.

  (** Write a PTE to physical memory using PMemE event
      Correspondence to Sail: write_pte -> mem_write_priv
      Used to update A/D bits in PTEs during page table walk *)
  Definition write_pte {mode : vm_mode} `{HC: VMConfig mode}
      (pa : PhysAddr) (pte : @PTE _ mode HC) : itree (PMemE paddr_width) (option unit) :=
    (* Trigger PMemWrite event *)
    let paddr_bv := paddr_bits pa in
    let width := if (pte_size =? 32)%N then Word else Doubleword in
    (* Extract exactly width_to_bits width bits from pte_bits
       By construction, pte_size equals width_to_bits width, so this extracts all bits *)
    let pte_data := bv_extract 0 (width_to_bits width) (pte_bits pte) in
    result <- trigger (PMemWrite paddr_width paddr_bv width pte_data false);;
    match result with
    | Ok _ => Ret (Some tt)
    | Err _ => Ret None
    end.

  (** Check if a physical address is valid for PTE access
      For now, we assume all page-aligned addresses are valid *)
  Definition valid_pte_addr {mode : vm_mode} `{HC: VMConfig mode}
      (pa : PhysAddr) : bool :=
    paddr_is_page_aligned pa.

End PTEAccess.
