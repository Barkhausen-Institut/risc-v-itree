(* ******************************************************************* *)
(*                                                                     *)
(*   VMConfig.v                                                        *)
(*   VM mode configuration (Sv32/39/48/57) via type class             *)
(*                                                                     *)
(* ******************************************************************* *)

From Stdlib Require Import Numbers.BinNums Strings.String.
From RiscVITree Require Import data.
From stdpp Require Import prelude.

Open Scope N_scope.
(* ================================================================== *)
(** * VM Mode Enumeration *)
(* ================================================================== *)

(** Enumerate all supported VM modes for RISC-V *)
Inductive vm_mode : Type :=
  | Sv32   (* RV32 only: 32-bit VA, 2-level page table, 34-bit PA *)
  | Sv39   (* RV64: 39-bit VA, 3-level page table, 56-bit PA *)
  | Sv48   (* RV64: 48-bit VA, 4-level page table, 56-bit PA *)
  | Sv57.  (* RV64: 57-bit VA, 5-level page table, 56-bit PA *)

(* Equality and decidability for vm_mode *)
Global Instance vm_mode_eq_dec : EqDecision vm_mode.
Proof. solve_decision. Defined.

(* ================================================================== *)
(** * VM Configuration Type Class *)
(* ================================================================== *)

(** Type class capturing all mode-specific parameters.
    This allows generic programming over different VM modes while
    maintaining type safety and compile-time configuration. *)
Class VMConfig (mode : vm_mode) := {
  (* ---------------------------------------------------------------- *)
  (* Address widths *)
  (* ---------------------------------------------------------------- *)

  (** Virtual address width in bits *)
  vaddr_width : N;

  (** Physical address width in bits *)
  paddr_width : N;

  (* ---------------------------------------------------------------- *)
  (* PTE configuration *)
  (* ---------------------------------------------------------------- *)

  (** Page table entry size in bits (32 for Sv32, 64 for others) *)
  pte_size : N;

  (** Physical page number field width in bits *)
  ppn_width : N;

  (** Virtual page number field width in bits (= vaddr_width - 12) *)
  vpn_width : N;

  (* ---------------------------------------------------------------- *)
  (* Page table structure *)
  (* ---------------------------------------------------------------- *)

  (** Number of page table levels (2, 3, 4, or 5) *)
  page_levels : N;

  (** VPN bits consumed per level (10 for Sv32, 9 for others) *)
  vpn_bits_per_level : N;

  (* ---------------------------------------------------------------- *)
  (* ASID configuration *)
  (* ---------------------------------------------------------------- *)

  (** Address Space ID width in bits (9 for Sv32, 16 for others) *)
  asid_width : N;

  (* ---------------------------------------------------------------- *)
  (* Consistency constraints *)
  (* ---------------------------------------------------------------- *)

  (** VPN width must equal VAddr width minus page offset (12 bits) *)
  vpn_width_constraint : vpn_width = vaddr_width - 12;

  (** Total VPN width must equal levels times bits per level *)
  vpn_levels_constraint : vpn_width = page_levels * vpn_bits_per_level;

  (** PTE size must be either 32 or 64 bits *)
  pte_size_constraint : pte_size = 32 \/ pte_size = 64;

  (** Page levels must be between 2 and 5 *)
  page_levels_constraint : 2 <= page_levels <= 5;
}.

(* ================================================================== *)
(** * Sv32 Instance (RV32) *)
(* ================================================================== *)

(** Sv32 configuration for RV32 systems:
    - 32-bit virtual addresses
    - 34-bit physical addresses
    - 2-level page table (10 bits per level)
    - 32-bit PTEs
    - 9-bit ASID *)
#[export] Instance Sv32Config : VMConfig Sv32.
Proof.
  refine {|
    (* Address widths *)
    vaddr_width := 32;
    paddr_width := 34;

    (* PTE configuration *)
    pte_size := 32;
    ppn_width := 22;   (* PA[33:12] *)
    vpn_width := 20;   (* VA[31:12] *)

    (* Page table structure *)
    page_levels := 2;
    vpn_bits_per_level := 10;

    (* ASID configuration *)
    asid_width := 9;
  |}.
  - (* vpn_width_constraint: 20 = 32 - 12 *)
    simpl. reflexivity.
  - (* vpn_levels_constraint: 20 = 2 * 10 *)
    simpl. reflexivity.
  - (* pte_size_constraint: 32 = 32 \/ 32 = 64 *)
    left. reflexivity.
  - (* page_levels_constraint: 2 <= 2 <= 5 *)
    split; lia.
Defined.

(* ================================================================== *)
(** * Sv39 Instance (RV64) *)
(* ================================================================== *)

(** Sv39 configuration for RV64 systems:
    - 39-bit virtual addresses
    - 56-bit physical addresses
    - 3-level page table (9 bits per level)
    - 64-bit PTEs
    - 16-bit ASID *)
#[export] Instance Sv39Config : VMConfig Sv39.
Proof.
  refine {|
    (* Address widths *)
    vaddr_width := 39;
    paddr_width := 56;

    (* PTE configuration *)
    pte_size := 64;
    ppn_width := 44;   (* PA[55:12] *)
    vpn_width := 27;   (* VA[38:12] *)

    (* Page table structure *)
    page_levels := 3;
    vpn_bits_per_level := 9;

    (* ASID configuration *)
    asid_width := 16;
  |}.
  - (* vpn_width_constraint: 27 = 39 - 12 *)
    simpl. reflexivity.
  - (* vpn_levels_constraint: 27 = 3 * 9 *)
    simpl. reflexivity.
  - (* pte_size_constraint: 64 = 32 \/ 64 = 64 *)
    right. reflexivity.
  - (* page_levels_constraint: 2 <= 3 <= 5 *)
    split; lia.
Defined.

(* ================================================================== *)
(** * Sv48 Instance (RV64) *)
(* ================================================================== *)

(** Sv48 configuration for RV64 systems:
    - 48-bit virtual addresses
    - 56-bit physical addresses
    - 4-level page table (9 bits per level)
    - 64-bit PTEs
    - 16-bit ASID *)
#[export] Instance Sv48Config : VMConfig Sv48.
Proof.
  refine {|
    (* Address widths *)
    vaddr_width := 48;
    paddr_width := 56;

    (* PTE configuration *)
    pte_size := 64;
    ppn_width := 44;   (* PA[55:12] *)
    vpn_width := 36;   (* VA[47:12] *)

    (* Page table structure *)
    page_levels := 4;
    vpn_bits_per_level := 9;

    (* ASID configuration *)
    asid_width := 16;
  |}.
  - (* vpn_width_constraint: 36 = 48 - 12 *)
    simpl. reflexivity.
  - (* vpn_levels_constraint: 36 = 4 * 9 *)
    simpl. reflexivity.
  - (* pte_size_constraint: 64 = 32 \/ 64 = 64 *)
    right. reflexivity.
  - (* page_levels_constraint: 2 <= 4 <= 5 *)
    split; lia.
Defined.

(* ================================================================== *)
(** * Sv57 Instance (RV64) *)
(* ================================================================== *)

(** Sv57 configuration for RV64 systems:
    - 57-bit virtual addresses
    - 56-bit physical addresses
    - 5-level page table (9 bits per level)
    - 64-bit PTEs
    - 16-bit ASID *)
#[export] Instance Sv57Config : VMConfig Sv57.
Proof.
  refine {|
    (* Address widths *)
    vaddr_width := 57;
    paddr_width := 56;

    (* PTE configuration *)
    pte_size := 64;
    ppn_width := 44;   (* PA[55:12] *)
    vpn_width := 45;   (* VA[56:12] *)

    (* Page table structure *)
    page_levels := 5;
    vpn_bits_per_level := 9;

    (* ASID configuration *)
    asid_width := 16;
  |}.
  - (* vpn_width_constraint: 45 = 57 - 12 *)
    simpl. reflexivity.
  - (* vpn_levels_constraint: 45 = 5 * 9 *)
    simpl. reflexivity.
  - (* pte_size_constraint: 64 = 32 \/ 64 = 64 *)
    right. reflexivity.
  - (* page_levels_constraint: 2 <= 5 <= 5 *)
    split; lia.
Defined.

(* ================================================================== *)
(** * Utility Functions *)
(* ================================================================== *)

(** Get the page offset bits (always 12 for 4KB pages) *)
Definition page_offset_bits : N := 12.

(** Get the page size in bytes (always 4096 for 4KB pages) *)
Definition page_size : N := 4096.

(** Convert mode to string for debugging *)
Definition vm_mode_to_string (mode : vm_mode) : string :=
  match mode with
  | Sv32 => "Sv32"
  | Sv39 => "Sv39"
  | Sv48 => "Sv48"
  | Sv57 => "Sv57"
  end.
