(* ******************************************************************* *)
(*                                                                     *)
(*   PTE.v                                                             *)
(*   Page Table Entry structure and operations                        *)
(*                                                                     *)
(* ******************************************************************* *)

From RiscVITree.vmem Require Import VMConfig Address.
From RiscVITree Require Import data.
From stdpp Require Import prelude.

Section PTETypes.
  Context `{BitVec}.

(* PTE flags - same for all VM modes (lower 8 bits of PTE) *)
Record PTEFlags := {
  flag_V : bool;  (* Bit 0: Valid - PTE is valid if set *)
  flag_R : bool;  (* Bit 1: Read - page is readable *)
  flag_W : bool;  (* Bit 2: Write - page is writable *)
  flag_X : bool;  (* Bit 3: Execute - page is executable *)
  flag_U : bool;  (* Bit 4: User - user mode can access *)
  flag_G : bool;  (* Bit 5: Global - mapping valid for all ASIDs *)
  flag_A : bool;  (* Bit 6: Accessed - page has been accessed *)
  flag_D : bool;  (* Bit 7: Dirty - page has been written to *)
}.

(* Extension bits for Sv39/48/57 only *)
(* Bits 63:54 in 64-bit PTEs *)
Record PTEExt := {
  ext_N : bool;          (* Bit 63: NAPOT (Naturally Aligned Power-of-Two) *)
  ext_PBMT : bv 2;       (* Bits 62:61: Page-Based Memory Type *)
  ext_reserved : bv 7;   (* Bits 60:54: Reserved, must be zero *)
}.

(* Page Table Entry - raw bitvector representation *)
(* Size depends on VM mode: 32 bits for Sv32, 64 bits for others *)
Record PTE {mode : vm_mode} `{VMConfig mode} := {
  pte_bits : bv pte_size;  (* Raw PTE value from memory *)
}.

Arguments PTE : clear implicits.
Arguments Build_PTE {mode} {_} _.

(* Extract PPN from PTE *)
(* Sv32: bits [31:10], Sv39+: bits [53:10] *)
(* Note: PPN extraction is same for all modes - always starts at bit 10 *)
Definition extract_ppn {mode} `{H: VMConfig mode} (pte : @PTE mode H) : PPN :=
  {| ppn_bits := bv_extract 10 ppn_width (pte_bits pte) |}.


(* Extract flags from PTE (bits [7:0]) *)
(* Same for all VM modes *)
Definition extract_flags {mode} `{H: VMConfig mode} (pte : @PTE mode H) : PTEFlags :=
  let flags_bv := bv_extract 0 8 (pte_bits pte) in
  {| flag_V := bv_test_bit flags_bv 0;  (* Test bit 0 for valid *)
     flag_R := bv_test_bit flags_bv 1;  (* Test bit 1 for read *)
     flag_W := bv_test_bit flags_bv 2;  (* Test bit 2 for write *)
     flag_X := bv_test_bit flags_bv 3;  (* Test bit 3 for execute *)
     flag_U := bv_test_bit flags_bv 4;  (* Test bit 4 for user *)
     flag_G := bv_test_bit flags_bv 5;  (* Test bit 5 for global *)
     flag_A := bv_test_bit flags_bv 6;  (* Test bit 6 for accessed *)
     flag_D := bv_test_bit flags_bv 7;  (* Test bit 7 for dirty *)
  |}.

(* Extract RSW (Reserved for Software) bits [9:8] *)
Definition extract_rsw {mode} `{H: VMConfig mode} (pte : @PTE mode H) : bv 2 :=
  bv_extract 8 2 (pte_bits pte).

(* Extract extension bits for Sv39+ *)
(* Returns None for Sv32 (no extension bits) *)
Definition extract_ext {mode} `{H: VMConfig mode} (pte : @PTE mode H) : option PTEExt :=
  match mode with
  | Sv32 => None  (* Sv32 has no extension bits *)
  | Sv39 | Sv48 | Sv57 =>
      let ext_bv := bv_extract 54 10 (pte_bits pte) in
      Some {| ext_N := bv_test_bit ext_bv 9;           (* Bit 63: ext_bv[9] *)
              ext_PBMT := bv_extract 7 2 ext_bv;        (* Bits 62:61: ext_bv[8:7] *)
              ext_reserved := bv_extract 0 7 ext_bv;    (* Bits 60:54: ext_bv[6:0] *)
           |}
  end.

(* Check if PTE is valid: V=1 and not reserved encoding *)
Definition pte_is_valid {mode} `{H: VMConfig mode} (pte : @PTE mode H) : bool :=
  let flags := extract_flags pte in
  (* V bit must be 1 *)
  andb (flag_V flags)
       (* W=1, R=0 is reserved (invalid) *)
       (negb (andb (flag_W flags) (negb (flag_R flags)))).

(* Check if PTE is a leaf (points to data page) *)
(* Leaf if any of R, W, X is set *)
(* Non-leaf (pointer) if R=W=X=0 *)
Definition pte_is_leaf {mode} `{H: VMConfig mode} (pte : @PTE mode H) : bool :=
  let flags := extract_flags pte in
  orb (flag_R flags) (orb (flag_W flags) (flag_X flags)).


(* Check if PTE is a pointer to next level *)
(* Pointer if R=W=X=0 *)
Definition pte_is_pointer {mode} `{H: VMConfig mode} (pte : @PTE mode H) : bool :=
  negb (pte_is_leaf pte).

(* Helper: convert bool to bitvector bit *)
Definition bool_to_bv_bit (b : bool) : bv 1 :=
  if b then Z_to_bv 1 1 else Z_to_bv 1 0.

(* Helper: construct 8-bit flags bitvector from PTEFlags record *)
Definition flags_to_bv (flags : PTEFlags) : bv 8 :=
  let b0 := bool_to_bv_bit (flag_V flags) in
  let b1 := bool_to_bv_bit (flag_R flags) in
  let b2 := bool_to_bv_bit (flag_W flags) in
  let b3 := bool_to_bv_bit (flag_X flags) in
  let b4 := bool_to_bv_bit (flag_U flags) in
  let b5 := bool_to_bv_bit (flag_G flags) in
  let b6 := bool_to_bv_bit (flag_A flags) in
  let b7 := bool_to_bv_bit (flag_D flags) in
  bv_concat 8 b7 (bv_concat 7 b6 (bv_concat 6 b5 (bv_concat 5 b4
    (bv_concat 4 b3 (bv_concat 3 b2 (bv_concat 2 b1 b0)))))).

(* Construct PTE from fields *)
(* Combines PPN, flags, and RSW bits *)
Definition make_pte {mode} `{H: VMConfig mode}
    (ppn : PPN) (flags : PTEFlags) (rsw : bv 2) : @PTE mode H :=
  let flags_bv := flags_to_bv flags in
  let lower_10 := bv_concat 10 rsw flags_bv in
  match mode with
  | Sv32 =>
      (* PPN[21:0] @ RSW[1:0] @ FLAGS[7:0] *)
      (* Total: 22 + 2 + 8 = 32 bits *)
      {| pte_bits := bv_concat pte_size (ppn_bits ppn) lower_10 |}
  | Sv39 | Sv48 | Sv57 =>
      (* EXT[9:0] @ PPN[43:0] @ RSW[1:0] @ FLAGS[7:0] *)
      (* Total: 10 + 44 + 2 + 8 = 64 bits *)
      (* For simplicity, set EXT to zeros *)
      let ppn_and_lower := bv_concat 54 (ppn_bits ppn) lower_10 in
      {| pte_bits := bv_concat pte_size (Z_to_bv 10 0) ppn_and_lower |}
  end.

(* Update A and D bits in PTE *)
(* Used during page table walk to set accessed/dirty flags *)
Definition update_ad_bits {mode} `{H: VMConfig mode}
    (pte : @PTE mode H) (set_a set_d : bool) : @PTE mode H :=
  (* Extract current flags *)
  let flags := extract_flags pte in
  (* Create updated flags *)
  let new_flags := {| flag_V := flag_V flags;
                      flag_R := flag_R flags;
                      flag_W := flag_W flags;
                      flag_X := flag_X flags;
                      flag_U := flag_U flags;
                      flag_G := flag_G flags;
                      flag_A := orb (flag_A flags) set_a;  (* Set A if needed *)
                      flag_D := orb (flag_D flags) set_d;  (* Set D if needed *)
                   |} in
  (* Reconstruct PTE with updated flags *)
  make_pte (extract_ppn pte) new_flags (extract_rsw pte).

(* Note: ppn_is_superpage_aligned is defined in Address.v *)

End PTETypes.
