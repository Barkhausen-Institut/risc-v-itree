(* ******************************************************************* *)
(*                                                                     *)
(*   Translation.v                                                     *)
(*   Top-level virtual-to-physical address translation                *)
(*   Combines SATP register handling with page table walk             *)
(*                                                                     *)
(* ******************************************************************* *)

From ITree Require Import
     ITree
     Basics.Monad
     Core.ITreeDefinition.
From RiscVITree.vmem Require Import VMConfig Address PTE SATP PTEAccess PageTableWalk.
From RiscVITree Require Import data events.
From Stdlib Require Import ZArith.ZArith.

Local Open Scope itree_scope.
Import ITreeNotations.

(* ================================================================== *)
(** * Translation Errors *)
(** High-level errors that can occur during address translation *)
(* ================================================================== *)

Inductive TranslationError :=
  | TE_InvalidAddress    (* VA not canonical *)
  | TE_PageFault         (* Page table walk failed *)
  | TE_AccessFault       (* Memory access error *)
  | TE_PermissionFault   (* Access not permitted *)
  | TE_PTE_Update.       (* A/D bit update needed but disabled *)

(* ================================================================== *)
(** * Convert PTW Error to Translation Error *)
(* ================================================================== *)

Definition ptw_error_to_trans_error (e : PTWError) : TranslationError :=
  match e with
  | PTW_Invalid_PTE => TE_PageFault
  | PTW_Access_Fault => TE_AccessFault
  | PTW_Permission_Fault => TE_PermissionFault
  | PTW_Misaligned => TE_PageFault
  | PTW_Invalid_Address => TE_InvalidAddress
  | PTW_PTE_Update => TE_PTE_Update
  end.

(* ================================================================== *)
(** * Canonical Address Checking *)
(** For Sv39+: bits [63:vaddr_width] must all equal bit [vaddr_width-1] *)
(** For Sv32: always true (full 32-bit space is canonical) *)
(* ================================================================== *)

Definition check_canonical `{BitVec} {mode : vm_mode} `{HC: VMConfig mode}
  (va : @VirtAddr _ mode HC) : bool :=
  match mode with
  | Sv32 =>
      (* Sv32: all 32-bit addresses are canonical *)
      true
  | Sv39 =>
      (* Sv39: bits [63:39] must equal bit 38 (sign extension) *)
      let va_bv := vaddr_bits va in
      let sign_bit := bv_test_bit va_bv 38 in
      let upper_bits := bv_extract 39 25 va_bv in  (* bits [63:39] *)
      (* All upper bits must equal the sign bit *)
      if sign_bit then
        (* Sign bit is 1, upper bits should be all 1s (2^25 - 1) *)
        bv_equal upper_bits (Z_to_bv 25 (Z.ones 25))
      else
        (* Sign bit is 0, upper bits should be all 0s *)
        bv_equal upper_bits (Z_to_bv 25 0)
  | Sv48 =>
      (* Sv48: bits [63:48] must equal bit 47 *)
      let va_bv := vaddr_bits va in
      let sign_bit := bv_test_bit va_bv 47 in
      let upper_bits := bv_extract 48 16 va_bv in
      if sign_bit then
        bv_equal upper_bits (Z_to_bv 16 (Z.ones 16))
      else
        bv_equal upper_bits (Z_to_bv 16 0)
  | Sv57 =>
      (* Sv57: bits [63:57] must equal bit 56 *)
      let va_bv := vaddr_bits va in
      let sign_bit := bv_test_bit va_bv 56 in
      let upper_bits := bv_extract 57 7 va_bv in
      if sign_bit then
        bv_equal upper_bits (Z_to_bv 7 (Z.ones 7))
      else
        bv_equal upper_bits (Z_to_bv 7 0)
  end.

(* ================================================================== *)
(** * Top-Level Address Translation *)
(** Main entry point for virtual-to-physical address translation *)
(** Performs page table walk directly without TLB caching *)
(* ================================================================== *)

Definition translate `{BitVec} {mode : vm_mode} `{HC: VMConfig mode}
  (va : @VirtAddr _ mode HC)       (* Virtual address to translate *)
  (access : AccessType)             (* Type of access (R/W/X) *)
  (priv : Privilege)                (* Current privilege level *)
  (satp : @SATP _ mode HC)          (* SATP register value *)
  (mxr sum : bool)                  (* mstatus.MXR and mstatus.SUM flags *)
  (plat_enable : bool)              (* Platform supports A/D bit updates *)
  : itree (PMemE paddr_width) (@PhysAddr _ mode HC + TranslationError) :=

  (* Step 1: Determine translation mode from SATP *)
  let trans_mode := extract_satp_mode satp in

  match trans_mode with
  | Bare =>
      (* Bare mode: virtual = physical (identity mapping) *)
      (* Zero-extend virtual address to physical address width *)
      Ret (inl {| paddr_bits := zero_extend paddr_width (vaddr_bits va) |})

  | _ =>
      (* Translation enabled *)

      (* Step 2: Check canonical addressing for Sv39+ *)
      if negb (check_canonical va) then
        Ret (inr TE_InvalidAddress)
      else
        (* Step 3: Extract VPN and offset from virtual address *)
        let vpn := extract_vpn va in
        let offset := extract_offset va in

        (* Step 4: Extract page table base PPN from SATP *)
        let base_ppn := extract_satp_ppn satp in

        (* Step 5: Perform page table walk *)
        let start_level := N.to_nat (page_levels - 1) in
        walk_result <- pt_walk start_level vpn base_ppn access priv mxr sum plat_enable;;
        match walk_result with
        | inr err =>
            (* Page table walk failed *)
            Ret (inr (ptw_error_to_trans_error err))

        | inl None =>
            (* Should not happen - walk returned no result *)
            Ret (inr TE_PageFault)

        | inl (Some result) =>
            (* Page table walk succeeded *)
            (* A/D bits already updated in pt_walk if needed *)

            (* Step 6: Construct final physical address *)
            (* PA = PPN @ offset *)
            let final_ppn := ptw_ppn result in
            let pa := construct_paddr final_ppn offset in
            Ret (inl pa)
        end
  end.

(* ================================================================== *)
(** * Helper: Check if Translation is Enabled *)
(* ================================================================== *)

Definition translation_enabled `{BitVec} {mode : vm_mode} `{HC: VMConfig mode}
  (satp : @SATP _ mode HC) : bool :=
  match extract_satp_mode satp with
  | Bare => false
  | _ => true
  end.

