(* ******************************************************************* *)
(*                                                                     *)
(*   Address.v                                                         *)
(*   Virtual and physical address types parameterized by VM mode      *)
(*                                                                     *)
(* ******************************************************************* *)

From Stdlib Require Import Numbers.BinNums.
From RiscVITree Require Import data.
From RiscVITree.vmem Require Import VMConfig.
From stdpp Require Import prelude.

Open Scope N_scope.

(* ================================================================== *)
(** * Address Type Definitions *)
(* ================================================================== *)

Section AddressTypes.
  Context `{BitVec}.

  (** Virtual address - parameterized by VM mode.
      Contains the full virtual address as a bitvector. *)
  Record VirtAddr {mode : vm_mode} `{VMConfig mode} := {
    vaddr_bits : bv vaddr_width;  (* The actual address bits *)
  }.

  (** Physical address - parameterized by VM mode.
      Contains the full physical address as a bitvector. *)
  Record PhysAddr {mode : vm_mode} `{VMConfig mode} := {
    paddr_bits : bv paddr_width;  (* The actual address bits *)
  }.

  (** Virtual Page Number - extracted from virtual address.
      Represents VA[vaddr_width-1:12] *)
  Record VPN {mode : vm_mode} `{VMConfig mode} := {
    vpn_bits : bv vpn_width;  (* VPN = virtual address without offset *)
  }.

  (** Physical Page Number - extracted from physical address or PTE.
      Represents the page-aligned physical address. *)
  Record PPN {mode : vm_mode} `{VMConfig mode} := {
    ppn_bits : bv ppn_width;  (* PPN identifies a 4KB-aligned page *)
  }.

  (** Page offset - the lower 12 bits of any address.
      Always 12 bits regardless of VM mode (4KB pages). *)
  Definition PageOffset : Type := bv 12.

  (* ================================================================== *)
  (** * Address Extraction Operations *)
  (* ================================================================== *)

  (** Extract VPN from virtual address: VA[vaddr_width-1:12].
      Takes the upper bits of the virtual address, excluding the 12-bit page offset. *)
  Definition extract_vpn {mode} `{VMConfig mode} (va : VirtAddr) : VPN :=
    {| vpn_bits := bv_extract 12 vpn_width (vaddr_bits va) |}.

  (** Extract page offset from virtual address: VA[11:0].
      Takes the lower 12 bits of the virtual address. *)
  Definition extract_offset {mode} `{VMConfig mode} (va : VirtAddr) : PageOffset :=
    bv_extract 0 12 (vaddr_bits va).

  (** Extract PPN from physical address: PA[paddr_width-1:12].
      Takes the upper bits of the physical address, excluding the 12-bit page offset. *)
  Definition extract_ppn_from_paddr {mode} `{VMConfig mode} (pa : PhysAddr) : PPN :=
    {| ppn_bits := bv_extract 12 ppn_width (paddr_bits pa) |}.

  (* ================================================================== *)
  (** * Address Construction Operations *)
  (* ================================================================== *)

  (** Construct physical address from PPN and offset: PA = PPN @ offset.
      This is the final step of address translation.
      Concatenates the physical page number with the page offset. *)
  Definition construct_paddr {mode} `{VMConfig mode}
      (ppn : PPN) (offset : PageOffset) : PhysAddr :=
    {| paddr_bits := bv_concat paddr_width (ppn_bits ppn) offset |}.

  (** Construct virtual address from VPN and offset: VA = VPN @ offset.
      Concatenates the virtual page number with the page offset. *)
  Definition construct_vaddr {mode} `{VMConfig mode}
      (vpn : VPN) (offset : PageOffset) : VirtAddr :=
    {| vaddr_bits := bv_concat vaddr_width (vpn_bits vpn) offset |}.

  (** Convert virtual address to physical (for Bare mode).
      In Bare mode, virtual address = physical address (identity mapping).
      Zero-extends the virtual address to physical address width. *)
  Definition vaddr_to_paddr {mode} `{VMConfig mode} (va : VirtAddr) : PhysAddr :=
    {| paddr_bits := zero_extend paddr_width (vaddr_bits va) |}.

  (* ================================================================== *)
  (** * Address Alignment and Validation *)
  (* ================================================================== *)

  (** Check if a physical address is page-aligned (lower 12 bits are zero). *)
  Definition paddr_is_page_aligned {mode} `{VMConfig mode} (pa : PhysAddr) : bool :=
    Z.eqb (bv_to_Z (bv_extract 0 12 (paddr_bits pa))) 0.

  (** Check if a virtual address is page-aligned (lower 12 bits are zero). *)
  Definition vaddr_is_page_aligned {mode} `{VMConfig mode} (va : VirtAddr) : bool :=
    Z.eqb (bv_to_Z (bv_extract 0 12 (vaddr_bits va))) 0.

  (** Check if a PPN is aligned to a superpage boundary at a given level.
      For level 0 (4KB page), always aligned.
      For level > 0, lower level*vpn_bits_per_level bits must be zero. *)
  Definition ppn_is_superpage_aligned {mode} `{VMConfig mode}
      (ppn : PPN) (level : N) : bool :=
    if (level =? 0)%N then
      true
    else
      let lower_bits := (level * vpn_bits_per_level)%N in
      Z.eqb (bv_to_Z (bv_extract 0 lower_bits (ppn_bits ppn))) 0.

  (* ================================================================== *)
  (** * Conversion to Natural Numbers *)
  (* ================================================================== *)

  (** Convert VirtAddr to Z (for debugging/display) *)
  Definition vaddr_to_Z {mode} `{VMConfig mode} (va : VirtAddr) : Z :=
    bv_to_Z (vaddr_bits va).

  (** Convert PhysAddr to Z (for debugging/display) *)
  Definition paddr_to_Z {mode} `{VMConfig mode} (pa : PhysAddr) : Z :=
    bv_to_Z (paddr_bits pa).

  (** Convert VPN to Z (for debugging/display) *)
  Definition vpn_to_Z {mode} `{VMConfig mode} (vpn : VPN) : Z :=
    bv_to_Z (vpn_bits vpn).

  (** Convert PPN to Z (for debugging/display) *)
  Definition ppn_to_Z {mode} `{VMConfig mode} (ppn : PPN) : Z :=
    bv_to_Z (ppn_bits ppn).

  (** Convert PageOffset to Z *)
  Definition page_offset_to_Z (offset : PageOffset) : Z :=
    bv_to_Z offset.

  (* ================================================================== *)
  (** * Construction from Natural Numbers *)
  (* ================================================================== *)

  (** Construct VirtAddr from Z *)
  Definition Z_to_vaddr {mode} `{VMConfig mode} (z : Z) : VirtAddr :=
    {| vaddr_bits := Z_to_bv vaddr_width z |}.

  (** Construct PhysAddr from Z *)
  Definition Z_to_paddr {mode} `{VMConfig mode} (z : Z) : PhysAddr :=
    {| paddr_bits := Z_to_bv paddr_width z |}.

  (** Construct VPN from Z *)
  Definition Z_to_vpn {mode} `{VMConfig mode} (z : Z) : VPN :=
    {| vpn_bits := Z_to_bv vpn_width z |}.

  (** Construct PPN from Z *)
  Definition Z_to_ppn {mode} `{VMConfig mode} (z : Z) : PPN :=
    {| ppn_bits := Z_to_bv ppn_width z |}.

  (** Construct PageOffset from Z *)
  Definition Z_to_page_offset (z : Z) : PageOffset :=
    Z_to_bv 12 z.

End AddressTypes.
