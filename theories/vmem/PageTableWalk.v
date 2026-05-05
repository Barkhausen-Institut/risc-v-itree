(* ******************************************************************* *)
(*                                                                     *)
(*   PageTableWalk.v                                                   *)
(*   Page table walk algorithm for virtual memory translation         *)
(*                                                                     *)
(* ******************************************************************* *)

From ITree Require Import
     ITree
     Basics.Monad
     Core.ITreeDefinition.
From RiscVITree.vmem Require Import VMConfig Address PTE PTEAccess SATP.
From RiscVITree Require Import data events.
From Stdlib Require Import NArith.NArith ZArith.ZArith.

Local Open Scope itree_scope.
Import ITreeNotations.

Section PageTableWalk.
  Context `{BitVec}.

(* AccessType is now defined in events.v outside the Events module *)

(* RISC-V privilege levels *)
Inductive Privilege :=
  | User           (* U-mode *)
  | Supervisor     (* S-mode *)
  | Machine.       (* M-mode *)

(* ================================================================== *)
(** * Page Table Walk Errors *)
(* ================================================================== *)

(* Errors that can occur during page table walk *)
Inductive PTWError :=
  | PTW_Invalid_PTE      (* Invalid PTE encountered *)
  | PTW_Access_Fault     (* Cannot read PTE from memory *)
  | PTW_Permission_Fault (* Access not allowed by PTE permissions *)
  | PTW_Misaligned       (* Misaligned superpage *)
  | PTW_Invalid_Address  (* Virtual address not canonical *)
  | PTW_PTE_Update.      (* PTE A/D bits need update but platform disabled *)

(* ================================================================== *)
(** * VPN Extraction *)
(* ================================================================== *)

(* Extract VPN[level] from full VPN *)
(* Level 0 = lowest bits, level (page_levels-1) = highest bits *)
(* For Sv32: level 1 extracts bits [19:10], level 0 extracts [9:0] *)
(* For Sv39: level 2 extracts bits [26:18], level 1 extracts [17:9], level 0 extracts [8:0] *)
Definition extract_vpn_level {mode} `{H: VMConfig mode}
    (vpn : @VPN _ mode H) (level : N) : bv vpn_bits_per_level :=
  (* Calculate bit positions for this level *)
  let low_bit := (level * vpn_bits_per_level)%N in
  (* Extract bits starting from low_bit for vpn_bits_per_level bits *)
  bv_extract low_bit vpn_bits_per_level (vpn_bits vpn).

(* ================================================================== *)
(** * PTE Address Computation *)
(* ================================================================== *)

(* Compute PTE address: base_ppn * 4096 + vpn_i * pte_size_bytes *)
(* This gives the physical address of the PTE in the page table *)
(* For Sv32: pte_size_bytes = 4 (2^2), for Sv39+: pte_size_bytes = 8 (2^3) *)
Definition compute_pte_address {mode} `{H: VMConfig mode}
    (base_ppn : @PPN _ mode H) (vpn_i : bv vpn_bits_per_level) : @PhysAddr _ mode H :=
  match mode with
  | Sv32 =>
      (* log2(4) = 2, so shift vpn_i left by 2 bits *)
      (* Address = base_ppn @ 12'b0 + vpn_i @ 2'b0 *)
      (* Simplified: base_ppn @ vpn_i @ 2'b0 *)
      let zeros := Z_to_bv 2 0 in
      let offset := bv_concat 12 vpn_i zeros in  (* vpn_i @ 2'b0, 10+2=12 bits *)
      let addr_bits := bv_concat paddr_width (ppn_bits base_ppn) offset in (* ppn @ offset, 22+12=34 bits *)
      {| paddr_bits := addr_bits |}
  | Sv39 | Sv48 | Sv57 =>
      (* log2(8) = 3, so shift vpn_i left by 3 bits *)
      (* Address = base_ppn @ 12'b0 + vpn_i @ 3'b0 *)
      (* Simplified: base_ppn @ vpn_i @ 3'b0 *)
      let zeros := Z_to_bv 3 0 in
      let offset := bv_concat 12 vpn_i zeros in  (* vpn_i @ 3'b0, 9+3=12 bits *)
      let addr_bits := bv_concat paddr_width (ppn_bits base_ppn) offset in (* ppn @ offset, 44+12=56 bits *)
      {| paddr_bits := addr_bits |}
  end.

(* ================================================================== *)
(** * Permission Checking *)
(* ================================================================== *)

(* Check if access is permitted by PTE flags *)
(* Checks R/W/X bits and privilege level *)
(* Also considers mstatus.MXR (make executable readable) and mstatus.SUM *)
Definition check_permissions {mode} `{H: VMConfig mode}
    (pte : @PTE _ mode H) (access : AccessType) (priv : Privilege)
    (mxr sum : bool) : bool :=
  let flags := extract_flags pte in
  (* Check privilege: U bit vs current privilege *)
  let priv_ok :=
    match priv with
    | User => flag_U flags  (* User can only access U=1 pages *)
    | Supervisor =>
        (* S-mode can access S-pages (U=0) *)
        (* S-mode can access U-pages if SUM=1 and not execute *)
        orb (negb (flag_U flags))
            (andb sum (negb (match access with Execute => true | _ => false end)))
    | Machine => true  (* M-mode can access everything *)
    end in
  (* Check access type permissions *)
  let access_ok :=
    match access with
    | Read => orb (flag_R flags) (andb (flag_X flags) mxr)  (* R=1 or (X=1 and MXR) *)
    | Write => flag_W flags  (* W=1 *)
    | Execute => flag_X flags  (* X=1 *)
    | ReadWrite => andb (flag_W flags)
                     (orb (flag_R flags) (andb (flag_X flags) mxr))  (* W=1 and (R=1 or X=1+MXR) *)
    end in
  (* Both must be satisfied *)
  andb priv_ok access_ok.

(* ================================================================== *)
(** * Superpage Handling *)
(* ================================================================== *)

(* Handle superpage: construct final PPN from PTE PPN and lower VPN bits *)
(* For level > 0, lower bits of VPN are used as part of PPN *)
(* Example Sv32 superpage (level 1): final_ppn = PTE.PPN[21:10] @ VPN[9:0] *)
Definition handle_superpage {mode} `{H: VMConfig mode}
    (pte_ppn : @PPN _ mode H) (vpn : @VPN _ mode H) (level : N) : @PPN _ mode H :=
  match level with
  | 0%N =>
      (* Level 0: normal 4KB page, use PTE PPN directly *)
      pte_ppn
  | _ =>
      (* Superpage: combine upper PPN bits with lower VPN bits *)
      let low_bits := (level * vpn_bits_per_level)%N in  (* Number of VPN bits to use *)
      (* Extract upper bits of PPN (starting from bit low_bits) *)
      let ppn_high_width := (ppn_width - low_bits)%N in
      let ppn_upper := bv_extract low_bits ppn_high_width (ppn_bits pte_ppn) in
      (* Extract lower bits of VPN (bits [low_bits-1:0]) *)
      let vpn_lower := bv_extract 0 low_bits (vpn_bits vpn) in
      (* Concatenate: PPN_upper @ VPN_lower *)
      {| ppn_bits := bv_concat ppn_width ppn_upper vpn_lower |}
  end.

(* ================================================================== *)
(** * A/D Bit Update Logic *)
(* ================================================================== *)

(* Check if PTE A/D bits need updating; return updated PTE if needed *)
(* Step 9 of RISC-V VATP: Update accessed and dirty bits *)
Definition update_PTE_Bits {mode} `{H: VMConfig mode}
    (pte : @PTE _ mode H) (access : AccessType) : option (@PTE _ mode H) :=
  let flags := extract_flags pte in

  (* Need to set D (dirty) bit? Only for writes *)
  let update_d : bool :=
    andb (negb (flag_D flags))
         (match access with
          | Write => true
          | ReadWrite => true
          | _ => false
          end) in

  (* Need to set A (accessed) bit? Always set on any access *)
  let update_a : bool := negb (flag_A flags) in

  if orb update_d update_a then
    (* Need to update - create new flags with A=1, D=1 if write *)
    let new_flags := {| flag_V := flag_V flags;
                        flag_R := flag_R flags;
                        flag_W := flag_W flags;
                        flag_X := flag_X flags;
                        flag_U := flag_U flags;
                        flag_G := flag_G flags;
                        flag_A := true;  (* Always set A on access *)
                        flag_D := orb (flag_D flags) update_d;  (* Set D if write *)
                     |} in
    (* Reconstruct PTE with updated flags *)
    Some (make_pte (extract_ppn pte) new_flags (extract_rsw pte))
  else
    None.  (* No update needed - A and D already set appropriately *)

(* ================================================================== *)
(** * Page Table Walk Result *)
(* ================================================================== *)

(* Page table walk result *)
(* Contains final PPN, the PTE, and the level where leaf was found *)
Record PTWResult {mode : vm_mode} `{H: VMConfig mode} := {
  ptw_ppn : @PPN _ mode H;        (* Final physical page number *)
  ptw_pte : @PTE _ mode H;        (* The leaf PTE *)
  ptw_level : N;        (* Level where leaf was found (for superpages) *)
  ptw_pte_addr : @PhysAddr _ mode H;  (* Physical address of the PTE (for A/D bit writeback) *)
}.

Arguments PTWResult : clear implicits.
Arguments Build_PTWResult {mode} {_} _ _ _ _.

(* ================================================================== *)
(** * Page Table Walk Algorithm *)
(* ================================================================== *)

(* Page table walk - recursive implementation *)
(* Structural recursion on level (nat) ensures termination *)
Fixpoint pt_walk {mode} `{H: VMConfig mode}
    (level : nat)          (* Current level (page_levels-1 down to 0) *)
    (vpn : VPN)  (* Virtual page number being translated *)
    (base_ppn : PPN)  (* Base PPN of current page table *)
    (access : AccessType)  (* Type of memory access *)
    (priv : Privilege)     (* Current privilege level *)
    (mxr sum : bool)       (* mstatus.MXR and mstatus.SUM flags *)
    (plat_enable_dirty_update : bool)  (* Platform supports A/D bit updates *)
    : itree (PMemE paddr_width) (option (PTWResult mode H) + PTWError) :=
  (* Step 1: Extract VPN[level] *)
  let level_N := N.of_nat level in
  let vpn_i := extract_vpn_level vpn level_N in

  (* Step 2: Compute PTE address *)
  let pte_addr := compute_pte_address base_ppn vpn_i in

  (* Step 3: Read PTE from memory *)
  pte_opt <- read_pte pte_addr;;
  match pte_opt with
  | None =>
      Ret (inr PTW_Access_Fault)  (* Memory read failed *)

  | Some pte =>
      (* Step 4: Validate PTE *)
      if negb (pte_is_valid pte) then
        Ret (inr PTW_Invalid_PTE)  (* Invalid PTE *)
      else
        (* Step 5: Check if leaf or pointer *)
        if pte_is_leaf pte then
          (* Leaf PTE - check permissions and return *)
          if negb (check_permissions pte access priv mxr sum) then
            Ret (inr PTW_Permission_Fault)  (* Access not allowed *)
          else
            (* Check for misaligned superpage *)
            (* Lower bits of PPN must be zero for superpages at level > 0 *)
            if negb (ppn_is_superpage_aligned (extract_ppn pte) level_N) then
              Ret (inr PTW_Misaligned)  (* Misaligned superpage *)
            else
              (* Success - construct final PPN *)
              let final_ppn := handle_superpage (extract_ppn pte) vpn level_N in

              (* Step 9 of VATP: Check if A/D bits need updating *)
              match update_PTE_Bits pte access with
              | None =>
                  (* No update needed - A and D bits already set *)
                  Ret (inl (Some {| ptw_ppn := final_ppn;
                                    ptw_pte := pte;
                                    ptw_level := level_N;
                                    ptw_pte_addr := pte_addr;
                                 |}))
              | Some pte' =>
                  (* A/D bits need updating *)
                  if negb plat_enable_dirty_update then
                    (* Platform doesn't support A/D bit updates *)
                    Ret (inr PTW_PTE_Update)
                  else
                    (* Write back updated PTE to memory *)
                    write_result <- write_pte pte_addr pte';;
                    match write_result with
                    | None =>
                        Ret (inr PTW_Access_Fault)  (* Writeback failed *)
                    | Some _ =>
                        (* Return with updated PTE *)
                        Ret (inl (Some {| ptw_ppn := final_ppn;
                                          ptw_pte := pte';  (* Use updated PTE *)
                                          ptw_level := level_N;
                                          ptw_pte_addr := pte_addr;
                                       |}))
                    end
              end
        else
          (* Non-leaf PTE (pointer to next level) *)
          match level with
          | O =>
              Ret (inr PTW_Invalid_PTE)  (* Pointer at level 0 is invalid *)
          | S level' =>
              (* Recurse to next level - structurally decreasing *)
              let next_ppn := extract_ppn pte in
              pt_walk level' vpn next_ppn access priv mxr sum plat_enable_dirty_update
          end
  end.

(* Top-level page table walk entry point *)
(* Starts at highest level (page_levels - 1) *)
Definition do_page_table_walk {mode} `{H: VMConfig mode}
    (vpn : VPN)
    (satp : SATP)
    (access : AccessType)
    (priv : Privilege)
    (mxr sum : bool)
    (plat_enable_dirty_update : bool)  (* Platform supports A/D bit updates *)
    : itree (PMemE paddr_width) (option (PTWResult mode H) + PTWError) :=
  (* Extract page table base from SATP *)
  let base_ppn := extract_satp_ppn satp in
  (* Start at highest level (page_levels - 1) *)
  let start_level := N.to_nat (page_levels - 1) in
  pt_walk start_level vpn base_ppn access priv mxr sum plat_enable_dirty_update.

End PageTableWalk.
