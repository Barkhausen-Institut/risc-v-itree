(* ******************************************************************* *)
(*                                                                     *)
(*   Examples.v                                                        *)
(*   Concrete instantiations and test cases for RISC-V VM system      *)
(*   Demonstrates usage of the translation system                     *)
(*                                                                     *)
(* ******************************************************************* *)

From ITree Require Import
     ITree
     Events.State
     Basics.Monad
     Core.ITreeDefinition
     Basics.Category
     Interp.Interp.

From RiscVITree.vmem Require Import VMConfig Address PTE SATP PTEAccess PageTableWalk Translation.
From RiscVITree Require Import data events arch interpreter.
From RiscVITree.data Require Import stdpp_impl bitvector_tactics.
From RiscVITree.arch Require Import RV32I RV64I.
From RiscVITree.interpreters Require Import vmem_interpreter.
From stdpp Require Import prelude numbers gmap.
From stdpp.bitvector Require Import definitions.

Open Scope N_scope.

Module Import sv32_interp := VMem_Interpreter RISCV32.
Import sv32_interp.state_mod.
Import sv32_interp.events.
Import sv32_interp.vec_interp.
Import arch.

Local Open Scope Z_scope.

(* ================================================================== *)
(** * Example 1: Sv32 Simple Translation *)
(** Basic example with a single-level page table walk *)
(* ================================================================== *)

Section Sv32Example.
  Existing Instance StdppBV.
  Existing Instance Sv32Config.

  (** Example: Create a simple PTE *)
  Definition example_pte_flags : PTEFlags := {|
    flag_V := true;   (* Valid *)
    flag_R := true;   (* Readable *)
    flag_W := true;   (* Writable *)
    flag_X := false;  (* Not executable *)
    flag_U := true;   (* User accessible *)
    flag_G := false;  (* Not global *)
    flag_A := true;   (* Accessed *)
    flag_D := false;  (* Not dirty *)
  |}.

  (** Create a leaf PTE pointing to physical page 0x80001

      Sv32 PTE Layout (32 bits):
      ┌─────────────────────────┬─────┬─┬─┬─┬─┬─┬─┬─┬─┐
      │       PPN[21:0]         │ RSW │D│A│G│U│X│W│R│V│
      │        (22 bits)        │(2b) │ │ │ │ │ │ │ │ │
      └─────────────────────────┴─────┴─┴─┴─┴─┴─┴─┴─┴─┘
       31                    10  9  8  7 6 5 4 3 2 1 0

      This PTE:
      - PPN = 0x80001 (physical page number)
      - RSW = 0b00 (reserved for software)
      - D = 0 (not dirty)
      - A = 1 (accessed)
      - G = 0 (not global)
      - U = 1 (user accessible)
      - X = 0 (not executable)
      - W = 1 (writable)
      - R = 1 (readable)
      - V = 1 (valid)

      Binary: 0x80001 << 10 | 0b00 << 8 | 0b01010111
            = 0x20000400 | 0x00 | 0x57
            = 0x20000457
  *)
  Definition example_leaf_pte : @PTE _ Sv32 _ :=
    let ppn := {| ppn_bits := Z_to_bv ppn_width (Z.of_N 0x80001) |} in
    let rsw := Z_to_bv 2 0 in
    make_pte ppn example_pte_flags rsw.

  (** Example SATP: Sv32 mode, ASID=1, page table at PPN=0x80000

      Sv32 SATP Layout (32 bits):
      ┌──────┬───────────┬──────────────────────┐
      │ MODE │   ASID    │        PPN           │
      │ (1b) │  (9 bits) │      (22 bits)       │
      └──────┴───────────┴──────────────────────┘
        31    30       22 21                    0

      This SATP:
      - MODE = 1 (Sv32 enabled)
      - ASID = 1 (Address Space ID)
      - PPN = 0x80000 (root page table physical page number)

      Binary: 1 << 31 | 1 << 22 | 0x80000
            = 0x80000000 | 0x00400000 | 0x80000
            = 0x80480000
  *)
  Definition example_satp : @SATP _ Sv32 _ :=
    let asid := Z_to_bv asid_width 1 in
    let ppn := {| ppn_bits := Z_to_bv ppn_width (Z.of_N 0x80000) |} in
    make_satp Sv32_mode asid ppn.

  (** Example virtual address: 0x00001000 (VPN=1, offset=0) *)
  Definition example_va : @VirtAddr _ Sv32 _ :=
    {| vaddr_bits := Z_to_bv vaddr_width (Z.of_N 0x00001000) |}.

  (** SATP with Bare mode for identity translation test *)
  Definition bare_satp : @SATP _ Sv32 _ :=
    make_satp Bare (Z_to_bv asid_width 0) {| ppn_bits := Z_to_bv ppn_width 0 |}.

  (** Test: Bare mode translation performs identity mapping (VA = PA)
      For VA = 0x00001000, PA should be 0x00001000 *)
  Definition translate_bare_result : itree (PMemE paddr_width) (@PhysAddr _ Sv32 _ + TranslationError) :=
    translate example_va Read Supervisor bare_satp false false true.

  Example test_translate_bare :
    match observe translate_bare_result with
    | RetF (inl pa) => bv_unsigned (paddr_bits pa) = Z.of_N 0x00001000
    | _ => False
    end.
  Proof.
    unfold translate_bare_result, translate, example_va, bare_satp.
    unfold extract_satp_mode, make_satp, satp_mode_to_bv, satp_bits.
    simpl.
    simplify_bv_extract.
    rewrite definitions.Z_to_bv_unsigned.
    simpl.
    reflexivity.
  Qed.

  (** ------------------------------------------------------------ *)
  (** Sv32 Translation Test with Page Table Walk                   *)
  (** ------------------------------------------------------------ *)

  (** Test setup:
      - VA = 0x00001000 (VPN[1]=0, VPN[0]=1, offset=0x000)
      - SATP.PPN = 0x80000 (root page table at PA 0x80000000)
      - Use superpage mapping at level 1 for simplicity

      Sv32 2-level page table walk:
      - Level 1 PTE address: 0x80000000 + VPN[1]*4 = 0x80000000 + 0*4 = 0x80000000
      - Level 1 PTE is a leaf (superpage), maps 4MB region
      - PA = PTE.PPN[21:10] @ VPN[0] @ offset = 0x200 @ 0x001 @ 0x000 = 0x80001000
  *)

  (** Superpage PTE flags: V=1, R=1, W=0, X=0, U=0, G=0, A=1, D=0 *)
  Definition superpage_pte_flags : PTEFlags := {|
    flag_V := true;
    flag_R := true;
    flag_W := false;
    flag_X := false;
    flag_U := false;
    flag_G := false;
    flag_A := true;   (* Set A to avoid A/D update *)
    flag_D := false;
  |}.

  (** Superpage PTE: PPN = 0x80000 (for superpage, lower 10 bits must be 0) *)
  Definition superpage_pte : @PTE _ Sv32 _ :=
    make_pte {| ppn_bits := Z_to_bv ppn_width (Z.of_N 0x80000) |}
             superpage_pte_flags (Z_to_bv 2 0).

  (** SATP for Sv32 test: mode=Sv32, ASID=0, PPN=0x80000 *)
  Definition sv32_test_satp : @SATP _ Sv32 _ :=
    make_satp Sv32_mode (Z_to_bv asid_width 0)
              {| ppn_bits := Z_to_bv ppn_width (Z.of_N 0x80000) |}.

  (** Translation ITree for VA 0x00001000 with Sv32 mode *)
  Definition translate_sv32_itree : itree (PMemE paddr_width) (@PhysAddr _ Sv32 _ + TranslationError) :=
    translate example_va Read Supervisor sv32_test_satp false false true.

  (** ------------------------------------------------------------ *)
  (** Full Sv32 Translation Test with Memory and Handler           *)
  (** ------------------------------------------------------------ *)

  Definition zero32 : bv 32 := Z_to_bv 32 0.


  (** State with:
      - SATP: mode=Sv32, ASID=0, PPN=0x80000 (root PT at PA 0x80000000)
      - Superpage PTE at address 0x80000000
      - Data 0xDEADBEEF at PA 0x80001000 *)
  Definition sv32_translation_test_state : state :=
    let satp_val := Z_to_bv 32 (Z.of_N 0x80080000) in  (* MODE=1, ASID=0, PPN=0x80000 *)
    let s := initial_regs zero32 zero32 (fun _ => zero32) zero32
                          satp_val zero32 1%N in  (* priv = Supervisor *)
    (* Write superpage PTE at 0x80000000 *)
    let s := write_word (Z.of_N 0x80000000) (pte_bits superpage_pte) s in
    (* Write test data at PA 0x80001000 *)
    let s := write_word (Z.of_N 0x80001000) (Z_to_bv 32 0xDEADBEEF) s in
    s.

  (** VMemRead from VA 0x00001000 *)
  Definition sv32_test_va : bv 32 := Z_to_bv 32 (Z.of_N 0x00001000).

  Definition sv32_vmem_read : itree VMemE (Result (bv 32)) :=
    trigger (VMemRead sv32_test_va zero32 Word false).

  Definition run_sv32_translation : option (state * Result (bv 32)) :=
    run_itree 200 (run_risc_program (@combined_vmem_handler Sv32 Sv32Config) _ sv32_vmem_read sv32_translation_test_state).

  (** Test: Sv32 translates VA 0x00001000 to PA 0x80001000 and reads 0xDEADBEEF *)
  Example test_sv32_translation :
    match run_sv32_translation with
    | Some (_, Ok v) => bv_unsigned v = 0xDEADBEEF
    | _ => False
    end.
  Proof.
    vm_compute.
    reflexivity.
  Qed.

  (** ------------------------------------------------------------ *)
  (** Sv32 VMemWrite Test                                          *)
  (** ------------------------------------------------------------ *)

  (** Superpage PTE flags with write permission: V=1, R=1, W=1, X=0, U=0, G=0, A=1, D=1 *)
  Definition writable_superpage_pte_flags : PTEFlags := {|
    flag_V := true;
    flag_R := true;
    flag_W := true;   (* Writable *)
    flag_X := false;
    flag_U := false;
    flag_G := false;
    flag_A := true;   (* Set A to avoid A/D update *)
    flag_D := true;   (* Set D for write permission *)
  |}.

  (** Writable superpage PTE: PPN = 0x80000 *)
  Definition writable_superpage_pte : @PTE _ Sv32 _ :=
    make_pte {| ppn_bits := Z_to_bv ppn_width (Z.of_N 0x80000) |}
             writable_superpage_pte_flags (Z_to_bv 2 0).

  (** State for write test with writable PTE *)
  Definition sv32_write_test_state : state :=
    let satp_val := Z_to_bv 32 (Z.of_N 0x80080000) in  (* MODE=1, ASID=0, PPN=0x80000 *)
    let s := initial_regs zero32 zero32 (fun _ => zero32) zero32
                          satp_val zero32 1%N in  (* priv = Supervisor *)
    (* Write writable superpage PTE at 0x80000000 *)
    let s := write_word (Z.of_N 0x80000000) (pte_bits writable_superpage_pte) s in
    s.

  (** VMemWrite to VA 0x00001000, then read back to verify *)
  Definition sv32_write_va : bv 32 := Z_to_bv 32 (Z.of_N 0x00001000).
  Definition sv32_write_data : bv 32 := Z_to_bv 32 0xCAFEBABE.

  (** Write followed by read to verify the write succeeded *)
  Definition sv32_vmem_write_then_read : itree VMemE (Result (bv 32)) :=
    ITree.bind (trigger (VMemWrite sv32_write_va zero32 Word sv32_write_data false))
      (fun write_result =>
        match write_result with
        | Ok _ => trigger (VMemRead sv32_write_va zero32 Word false)
        | Err e => Ret (Err e)
        end).

  Definition run_sv32_write_then_read : option (state * Result (bv 32)) :=
    run_itree 800 (run_risc_program (@combined_vmem_handler Sv32 Sv32Config) _ sv32_vmem_write_then_read sv32_write_test_state).

  (** Test: Sv32 write to VA 0x00001000 then read back 0xCAFEBABE *)
  Example test_sv32_write_then_read :
    match run_sv32_write_then_read with
    | Some (_, Ok v) => bv_unsigned v = 0xCAFEBABE
    | _ => False
    end.
  Proof.
    vm_compute.
    reflexivity.
  Qed.

  (** ------------------------------------------------------------ *)
  (** Sv32 Two-Level Page Table Walk Test                          *)
  (** ------------------------------------------------------------ *)

  (**
      Two-level page table structure for Sv32:

      VA 0x00401000 breakdown:
      - VPN[1] = 1 (bits 31:22) -> index into root page table
      - VPN[0] = 1 (bits 21:12) -> index into level-0 page table
      - Offset = 0x000 (bits 11:0)

      Page table layout:
      - Root PT at PA 0x80000000 (SATP.PPN = 0x80000)
        - Entry[1] at 0x80000004: non-leaf PTE pointing to L0 PT at PPN 0x80001
      - L0 PT at PA 0x80001000
        - Entry[1] at 0x80001004: leaf PTE pointing to data page at PPN 0x80002

      Final mapping: VA 0x00401000 -> PA 0x80002000
  *)

  (** Non-leaf PTE flags: V=1, R=0, W=0, X=0 (pointer to next level) *)
  Definition nonleaf_pte_flags : PTEFlags := {|
    flag_V := true;
    flag_R := false;
    flag_W := false;
    flag_X := false;
    flag_U := false;
    flag_G := false;
    flag_A := false;
    flag_D := false;
  |}.

  (** Leaf PTE flags: V=1, R=1, W=1, X=0, A=1, D=1 *)
  Definition leaf_pte_flags : PTEFlags := {|
    flag_V := true;
    flag_R := true;
    flag_W := true;
    flag_X := false;
    flag_U := false;
    flag_G := false;
    flag_A := true;
    flag_D := true;
  |}.

  (** Non-leaf PTE at root[1]: points to L0 PT at PPN 0x80001 *)
  Definition twolevel_root_pte : @PTE _ Sv32 _ :=
    make_pte {| ppn_bits := Z_to_bv ppn_width (Z.of_N 0x80001) |}
             nonleaf_pte_flags (Z_to_bv 2 0).

  (** Leaf PTE at L0[1]: points to data page at PPN 0x80002 *)
  Definition twolevel_leaf_pte : @PTE _ Sv32 _ :=
    make_pte {| ppn_bits := Z_to_bv ppn_width (Z.of_N 0x80002) |}
             leaf_pte_flags (Z_to_bv 2 0).

  (** State for two-level page table walk test *)
  Definition sv32_twolevel_test_state : state :=
    let satp_val := Z_to_bv 32 (Z.of_N 0x80080000) in  (* MODE=1, ASID=0, PPN=0x80000 *)
    let s := initial_regs zero32 zero32 (fun _ => zero32) zero32
                          satp_val zero32 1%N in  (* priv = Supervisor *)
    (* Root PT at 0x80000000, entry[1] at offset 4 *)
    let s := write_word (Z.of_N 0x80000004) (pte_bits twolevel_root_pte) s in
    (* L0 PT at 0x80001000, entry[1] at offset 4 *)
    let s := write_word (Z.of_N 0x80001004) (pte_bits twolevel_leaf_pte) s in
    s.

  (** VA for two-level test: 0x00401000
      VPN[1] = 1, VPN[0] = 1, offset = 0 *)
  Definition sv32_twolevel_va : bv 32 := Z_to_bv 32 (Z.of_N 0x00401000).
  Definition sv32_twolevel_data : bv 32 := Z_to_bv 32 0xDEADC0DE.

  (** Write then read test for two-level page table *)
  Definition sv32_twolevel_write_then_read : itree VMemE (Result (bv 32)) :=
    ITree.bind (trigger (VMemWrite sv32_twolevel_va zero32 Word sv32_twolevel_data false))
      (fun write_result =>
        match write_result with
        | Ok _ => trigger (VMemRead sv32_twolevel_va zero32 Word false)
        | Err e => Ret (Err e)
        end).

  Definition run_sv32_twolevel_test : option (state * Result (bv 32)) :=
    run_itree 1000 (run_risc_program (@combined_vmem_handler Sv32 Sv32Config) _ sv32_twolevel_write_then_read sv32_twolevel_test_state).

  (** Test: Sv32 two-level page table walk: write then read back 0xDEADC0DE *)
  Example test_sv32_twolevel :
    match run_sv32_twolevel_test with
    | Some (_, Ok v) => bv_unsigned v = 0xDEADC0DE
    | _ => False
    end.
  Proof.
    vm_compute.
    reflexivity.
  Qed.

End Sv32Example.

(* ================================================================== *)
(** * Examples 2-4: Sv39/Sv48/Sv57 Translation (64-bit)               *)
(** For 64-bit systems with 3/4/5-level page tables                  *)
(* ================================================================== *)

Module Import sv32plus_interp := VMem_Interpreter RISCV64.
Import sv32plus_interp.state_mod.
Import sv32plus_interp.events.
Import sv32plus_interp.vec_interp.

Definition zero64 : bv 64 := Z_to_bv 64 0.

Section Sv39Example.
  Existing Instance StdppBV.
  Existing Instance Sv39Config.

  (** Example virtual address: 0x00001000 *)
  Definition sv39_example_va : @VirtAddr _ Sv39 _ :=
    {| vaddr_bits := Z_to_bv vaddr_width (Z.of_N 0x00001000) |}.

  (** SATP with Bare mode for identity translation *)
  Definition sv39_bare_satp : @SATP _ Sv39 _ :=
    make_satp Bare (Z_to_bv asid_width 0) {| ppn_bits := Z_to_bv ppn_width 0 |}.

  (** Test: Bare mode translation performs identity mapping *)
  Definition sv39_translate_bare_result : itree (PMemE paddr_width) (@PhysAddr _ Sv39 _ + TranslationError) :=
    translate sv39_example_va Read Supervisor sv39_bare_satp false false true.

  Example test_sv39_translate_bare :
    match observe sv39_translate_bare_result with
    | RetF (inl pa) => bv_unsigned (paddr_bits pa) = Z.of_N 0x00001000
    | _ => False
    end.
  Proof.
    unfold sv39_translate_bare_result, translate, sv39_example_va, sv39_bare_satp.
    unfold extract_satp_mode, make_satp, satp_mode_to_bv, satp_bits.
    simpl.
    simplify_bv_extract.
    rewrite definitions.Z_to_bv_unsigned.
    simpl.
    reflexivity.
  Qed.

  (** ------------------------------------------------------------ *)
  (** Sv39 Translation Test with Full 3-Level Page Table Walk      *)
  (** ------------------------------------------------------------ *)

  (** For VA = 0x00001000:
      - VPN[2] = VA[38:30] = 0
      - VPN[1] = VA[29:21] = 0
      - VPN[0] = VA[20:12] = 1
      - offset = VA[11:0] = 0

      Page table structure:
      - Level 2 PT at 0x80000000 (from SATP.PPN = 0x80000)
      - Level 1 PT at 0x81000000 (from L2 PTE)
      - Level 0 PT at 0x82000000 (from L1 PTE)
      - Final page at 0x83001000 (from L0 PTE, PPN=0x83001)
  *)

  (** Non-leaf PTE flags: V=1, R=0, W=0, X=0 (pointer to next level) *)
  Definition sv39_nonleaf_pte_flags : PTEFlags := {|
    flag_V := true;
    flag_R := false;  (* R=W=X=0 means non-leaf *)
    flag_W := false;
    flag_X := false;
    flag_U := false;
    flag_G := false;
    flag_A := false;
    flag_D := false;
  |}.

  (** Leaf PTE flags: V=1, R=1, W=0, X=0, A=1 *)
  Definition sv39_leaf_pte_flags : PTEFlags := {|
    flag_V := true;
    flag_R := true;   (* R=1 means leaf *)
    flag_W := false;
    flag_X := false;
    flag_U := false;
    flag_G := false;
    flag_A := true;   (* Accessed bit set *)
    flag_D := false;
  |}.

  (** Level 2 PTE: points to level 1 PT at PPN=0x81000 (PA=0x81000000) *)
  Definition sv39_l2_pte : @PTE _ Sv39 _ :=
    make_pte {| ppn_bits := Z_to_bv ppn_width (Z.of_N 0x81000) |}
             sv39_nonleaf_pte_flags (Z_to_bv 2 0).

  (** Level 1 PTE: points to level 0 PT at PPN=0x82000 (PA=0x82000000) *)
  Definition sv39_l1_pte : @PTE _ Sv39 _ :=
    make_pte {| ppn_bits := Z_to_bv ppn_width (Z.of_N 0x82000) |}
             sv39_nonleaf_pte_flags (Z_to_bv 2 0).

  (** Level 0 PTE: leaf, maps to final page at PPN=0x83001 (PA=0x83001000) *)
  Definition sv39_l0_pte : @PTE _ Sv39 _ :=
    make_pte {| ppn_bits := Z_to_bv ppn_width (Z.of_N 0x83001) |}
             sv39_leaf_pte_flags (Z_to_bv 2 0).

  (** SATP for Sv39 test: mode=Sv39, ASID=0, PPN=0x80000 (root PT at PA 0x80000000) *)
  Definition sv39_test_satp : @SATP _ Sv39 _ :=
    make_satp Sv39_mode (Z_to_bv asid_width 0)
              {| ppn_bits := Z_to_bv ppn_width (Z.of_N 0x80000) |}.

  (** State with Sv39 mode and full 3-level page table

      Page table walk for VA = 0x00001000:
      1. Level 2: PTE addr = 0x80000000 + VPN[2]*8 = 0x80000000 + 0*8 = 0x80000000
         Read sv39_l2_pte -> PPN=0x81000, non-leaf, continue
      2. Level 1: PTE addr = 0x81000000 + VPN[1]*8 = 0x81000000 + 0*8 = 0x81000000
         Read sv39_l1_pte -> PPN=0x82000, non-leaf, continue
      3. Level 0: PTE addr = 0x82000000 + VPN[0]*8 = 0x82000000 + 1*8 = 0x82000008
         Read sv39_l0_pte -> PPN=0x83001, leaf, done
      4. Final PA = PPN << 12 | offset = 0x83001 << 12 | 0 = 0x83001000
  *)
  Definition sv39_translation_test_state : sv32plus_interp.state_mod.state :=
    let satp_val := Z_to_bv 64 (Z.of_N 0x8000000000080000) in  (* MODE=8(Sv39), ASID=0, PPN=0x80000 *)
    let s := initial_regs zero64 zero64 (fun _ => zero64) zero64
                          satp_val zero64 1%N in  (* priv = Supervisor *)
    (* Level 2 PT at 0x80000000: entry 0 points to level 1 PT *)
    let s := write_doubleword (Z.of_N 0x80000000) (pte_bits sv39_l2_pte) s in
    (* Level 1 PT at 0x81000000: entry 0 points to level 0 PT *)
    let s := write_doubleword (Z.of_N 0x81000000) (pte_bits sv39_l1_pte) s in
    (* Level 0 PT at 0x82000000: entry 1 (VPN[0]=1) is the leaf *)
    let s := write_doubleword (Z.of_N 0x82000008) (pte_bits sv39_l0_pte) s in
    (* Test data at final PA 0x83001000 *)
    let s := write_doubleword (Z.of_N 0x83001000) (Z_to_bv 64 0xDEADBEEFCAFEBABE) s in
    s.

  (** VMemRead from VA 0x00001000 *)
  Definition sv39_test_va : bv 64 := Z_to_bv 64 (Z.of_N 0x00001000).

  Definition sv39_vmem_read : itree VMemE (Result (bv 64)) :=
    trigger (VMemRead sv39_test_va zero64 Doubleword false).

  Definition run_sv39_translation : option (sv32plus_interp.state_mod.state * Result (bv 64)) :=
    run_itree 200 (run_risc_program (@sv32plus_interp.combined_vmem_handler Sv39 Sv39Config) _ sv39_vmem_read sv39_translation_test_state).

  (** Test: Sv39 translates VA 0x00001000 to PA 0x83001000 and reads 0xDEADBEEFCAFEBABE *)
  Example test_sv39_translation :
    match run_sv39_translation with
    | Some (_, Ok v) => bv_unsigned v = 0xDEADBEEFCAFEBABE
    | _ => False
    end.
  Proof.
    vm_compute.
    reflexivity.
  Qed.

End Sv39Example.

Section Sv48Example.
  Existing Instance StdppBV.
  Existing Instance Sv48Config.

  (** Example virtual address: 0x00001000 *)
  Definition sv48_example_va : @VirtAddr _ Sv48 _ :=
    {| vaddr_bits := Z_to_bv vaddr_width (Z.of_N 0x00001000) |}.

  (** SATP with Bare mode for identity translation *)
  Definition sv48_bare_satp : @SATP _ Sv48 _ :=
    make_satp Bare (Z_to_bv asid_width 0) {| ppn_bits := Z_to_bv ppn_width 0 |}.

  (** Test: Bare mode translation performs identity mapping *)
  Definition sv48_translate_bare_result : itree (PMemE paddr_width) (@PhysAddr _ Sv48 _ + TranslationError) :=
    translate sv48_example_va Read Supervisor sv48_bare_satp false false true.

  Example test_sv48_translate_bare :
    match observe sv48_translate_bare_result with
    | RetF (inl pa) => bv_unsigned (paddr_bits pa) = Z.of_N 0x00001000
    | _ => False
    end.
  Proof.
    unfold sv48_translate_bare_result, translate, sv48_example_va, sv48_bare_satp.
    unfold extract_satp_mode, make_satp, satp_mode_to_bv, satp_bits.
    simpl.
    simplify_bv_extract.
    rewrite definitions.Z_to_bv_unsigned.
    simpl.
    reflexivity.
  Qed.

  (** ------------------------------------------------------------ *)
  (** Sv48 Translation Test with Full 4-Level Page Table Walk      *)
  (** ------------------------------------------------------------ *)

  (** For VA = 0x00001000:
      - VPN[3] = VA[47:39] = 0
      - VPN[2] = VA[38:30] = 0
      - VPN[1] = VA[29:21] = 0
      - VPN[0] = VA[20:12] = 1
      - offset = VA[11:0] = 0

      Page table structure:
      - Level 3 PT at 0x80000000 (from SATP.PPN = 0x80000)
      - Level 2 PT at 0x81000000 (from L3 PTE)
      - Level 1 PT at 0x82000000 (from L2 PTE)
      - Level 0 PT at 0x83000000 (from L1 PTE)
      - Final page at 0x84001000 (from L0 PTE, PPN=0x84001)
  *)

  (** Non-leaf PTE flags: V=1, R=0, W=0, X=0 (pointer to next level) *)
  Definition sv48_nonleaf_pte_flags : PTEFlags := {|
    flag_V := true;
    flag_R := false;  (* R=W=X=0 means non-leaf *)
    flag_W := false;
    flag_X := false;
    flag_U := false;
    flag_G := false;
    flag_A := false;
    flag_D := false;
  |}.

  (** Leaf PTE flags: V=1, R=1, W=0, X=0, A=1 *)
  Definition sv48_leaf_pte_flags : PTEFlags := {|
    flag_V := true;
    flag_R := true;   (* R=1 means leaf *)
    flag_W := false;
    flag_X := false;
    flag_U := false;
    flag_G := false;
    flag_A := true;   (* Accessed bit set *)
    flag_D := false;
  |}.

  (** Level 3 PTE: points to level 2 PT at PPN=0x81000 (PA=0x81000000) *)
  Definition sv48_l3_pte : @PTE _ Sv48 _ :=
    make_pte {| ppn_bits := Z_to_bv ppn_width (Z.of_N 0x81000) |}
             sv48_nonleaf_pte_flags (Z_to_bv 2 0).

  (** Level 2 PTE: points to level 1 PT at PPN=0x82000 (PA=0x82000000) *)
  Definition sv48_l2_pte : @PTE _ Sv48 _ :=
    make_pte {| ppn_bits := Z_to_bv ppn_width (Z.of_N 0x82000) |}
             sv48_nonleaf_pte_flags (Z_to_bv 2 0).

  (** Level 1 PTE: points to level 0 PT at PPN=0x83000 (PA=0x83000000) *)
  Definition sv48_l1_pte : @PTE _ Sv48 _ :=
    make_pte {| ppn_bits := Z_to_bv ppn_width (Z.of_N 0x83000) |}
             sv48_nonleaf_pte_flags (Z_to_bv 2 0).

  (** Level 0 PTE: leaf, maps to final page at PPN=0x84001 (PA=0x84001000) *)
  Definition sv48_l0_pte : @PTE _ Sv48 _ :=
    make_pte {| ppn_bits := Z_to_bv ppn_width (Z.of_N 0x84001) |}
             sv48_leaf_pte_flags (Z_to_bv 2 0).

  (** SATP for Sv48 test: mode=Sv48, ASID=0, PPN=0x80000 (root PT at PA 0x80000000) *)
  Definition sv48_test_satp : @SATP _ Sv48 _ :=
    make_satp Sv48_mode (Z_to_bv asid_width 0)
              {| ppn_bits := Z_to_bv ppn_width (Z.of_N 0x80000) |}.

  (** State with Sv48 mode and full 4-level page table

      Page table walk for VA = 0x00001000:
      1. Level 3: PTE addr = 0x80000000 + VPN[3]*8 = 0x80000000 + 0*8 = 0x80000000
         Read sv48_l3_pte -> PPN=0x81000, non-leaf, continue
      2. Level 2: PTE addr = 0x81000000 + VPN[2]*8 = 0x81000000 + 0*8 = 0x81000000
         Read sv48_l2_pte -> PPN=0x82000, non-leaf, continue
      3. Level 1: PTE addr = 0x82000000 + VPN[1]*8 = 0x82000000 + 0*8 = 0x82000000
         Read sv48_l1_pte -> PPN=0x83000, non-leaf, continue
      4. Level 0: PTE addr = 0x83000000 + VPN[0]*8 = 0x83000000 + 1*8 = 0x83000008
         Read sv48_l0_pte -> PPN=0x84001, leaf, done
      5. Final PA = PPN << 12 | offset = 0x84001 << 12 | 0 = 0x84001000
  *)
  Definition sv48_translation_test_state : sv32plus_interp.state_mod.state :=
    let satp_val := Z_to_bv 64 (Z.of_N 0x9000000000080000) in  (* MODE=9(Sv48), ASID=0, PPN=0x80000 *)
    let s := initial_regs zero64 zero64 (fun _ => zero64) zero64
                          satp_val zero64 1%N in
    (* Level 3 PT at 0x80000000: entry 0 points to level 2 PT *)
    let s := write_doubleword (Z.of_N 0x80000000) (pte_bits sv48_l3_pte) s in
    (* Level 2 PT at 0x81000000: entry 0 points to level 1 PT *)
    let s := write_doubleword (Z.of_N 0x81000000) (pte_bits sv48_l2_pte) s in
    (* Level 1 PT at 0x82000000: entry 0 points to level 0 PT *)
    let s := write_doubleword (Z.of_N 0x82000000) (pte_bits sv48_l1_pte) s in
    (* Level 0 PT at 0x83000000: entry 1 (VPN[0]=1) is the leaf *)
    let s := write_doubleword (Z.of_N 0x83000008) (pte_bits sv48_l0_pte) s in
    (* Test data at final PA 0x84001000 *)
    let s := write_doubleword (Z.of_N 0x84001000) (Z_to_bv 64 0xCAFEBABEDEADBEEF) s in
    s.

  Definition sv48_test_va : bv 64 := Z_to_bv 64 (Z.of_N 0x00001000).

  Definition sv48_vmem_read : itree VMemE (Result (bv 64)) :=
    trigger (VMemRead sv48_test_va zero64 Doubleword false).

  Definition run_sv48_translation : option (sv32plus_interp.state_mod.state * Result (bv 64)) :=
    run_itree 200 (run_risc_program (@sv32plus_interp.combined_vmem_handler Sv48 Sv48Config) _ sv48_vmem_read sv48_translation_test_state).

  Example test_sv48_translation :
    match run_sv48_translation with
    | Some (_, Ok v) => bv_unsigned v = 0xCAFEBABEDEADBEEF
    | _ => False
    end.
  Proof.
    vm_compute.
    reflexivity.
  Qed.

End Sv48Example.

Section Sv57Example.
  Existing Instance StdppBV.
  Existing Instance Sv57Config.

  (** Example virtual address: 0x00001000 *)
  Definition sv57_example_va : @VirtAddr _ Sv57 _ :=
    {| vaddr_bits := Z_to_bv vaddr_width (Z.of_N 0x00001000) |}.

  (** SATP with Bare mode for identity translation *)
  Definition sv57_bare_satp : @SATP _ Sv57 _ :=
    make_satp Bare (Z_to_bv asid_width 0) {| ppn_bits := Z_to_bv ppn_width 0 |}.

  (** Test: Bare mode translation performs identity mapping *)
  Definition sv57_translate_bare_result : itree (PMemE paddr_width) (@PhysAddr _ Sv57 _ + TranslationError) :=
    translate sv57_example_va Read Supervisor sv57_bare_satp false false true.

  Example test_sv57_translate_bare :
    match observe sv57_translate_bare_result with
    | RetF (inl pa) => bv_unsigned (paddr_bits pa) = Z.of_N 0x00001000
    | _ => False
    end.
  Proof.
    unfold sv57_translate_bare_result, translate, sv57_example_va, sv57_bare_satp.
    unfold extract_satp_mode, make_satp, satp_mode_to_bv, satp_bits.
    simpl.
    simplify_bv_extract.
    rewrite definitions.Z_to_bv_unsigned.
    simpl.
    reflexivity.
  Qed.

  (** ------------------------------------------------------------ *)
  (** Sv57 Translation Test with Page Table Walk                   *)
  (** ------------------------------------------------------------ *)

  (** Petapage PTE flags: V=1, R=1, W=0, X=0, U=0, G=0, A=1, D=0 *)
  Definition sv57_petapage_pte_flags : PTEFlags := {|
    flag_V := true;
    flag_R := true;
    flag_W := false;
    flag_X := false;
    flag_U := false;
    flag_G := false;
    flag_A := true;
    flag_D := false;
  |}.

  (** Petapage PTE: PPN = 0x1000000000 (must be 36-bit aligned for level-4 superpage)
      For level 4: lower 36 bits must be 0, so PPN must be multiple of 2^36 = 0x1000000000 *)
  Definition sv57_petapage_pte : @PTE _ Sv57 _ :=
    make_pte {| ppn_bits := Z_to_bv ppn_width (Z.of_N 0x1000000000) |}
             sv57_petapage_pte_flags (Z_to_bv 2 0).

  (** SATP for Sv57 test: mode=Sv57, ASID=0, PPN=0x80000 (root PT at PA 0x80000000) *)
  Definition sv57_test_satp : @SATP _ Sv57 _ :=
    make_satp Sv57_mode (Z_to_bv asid_width 0)
              {| ppn_bits := Z_to_bv ppn_width (Z.of_N 0x80000) |}.

  (** State with Sv57 mode
      For level-4 superpage:
      - VPN = VA[56:12] = 0x1, VPN[35:0] = 0x1
      - Final PPN = PTE.PPN[43:36] @ VPN[35:0] = (0x1000000000 >> 36) << 36 | 0x1 = 0x1000000001
      - PA = Final_PPN << 12 | offset = 0x1000000001 << 12 | 0x0 = 0x1000000001000 *)
  Definition sv57_translation_test_state : sv32plus_interp.state_mod.state :=
    let satp_val := Z_to_bv 64 (Z.of_N 0xA000000000080000) in  (* MODE=10(Sv57), ASID=0, PPN=0x80000 *)
    let s := initial_regs zero64 zero64 (fun _ => zero64) zero64
                          satp_val zero64 1%N in
    let s := write_doubleword (Z.of_N 0x80000000) (pte_bits sv57_petapage_pte) s in
    let s := write_doubleword (Z.of_N 0x1000000001000) (Z_to_bv 64 0xBEEFCAFEBABEDEAD) s in
    s.

  Definition sv57_test_va : bv 64 := Z_to_bv 64 (Z.of_N 0x00001000).

  Definition sv57_vmem_read : itree VMemE (Result (bv 64)) :=
    trigger (VMemRead sv57_test_va zero64 Doubleword false).

  Definition run_sv57_translation : option (sv32plus_interp.state_mod.state * Result (bv 64)) :=
    run_itree 200 (run_risc_program (@sv32plus_interp.combined_vmem_handler Sv57 Sv57Config) _ sv57_vmem_read sv57_translation_test_state).

  Example test_sv57_translation :
    match run_sv57_translation with
    | Some (_, Ok v) => bv_unsigned v = 0xBEEFCAFEBABEDEAD
    | _ => False
    end.
  Proof.
    vm_compute.
    reflexivity.
  Qed.

End Sv57Example.
