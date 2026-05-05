(* ******************************************************************* *)
(*                                                                     *)
(*   SATP.v                                                            *)
(*   Supervisor Address Translation and Protection register           *)
(*                                                                     *)
(* ******************************************************************* *)

From RiscVITree.vmem Require Import VMConfig Address.
From RiscVITree Require Import data.
From stdpp Require Import prelude.

Section SATPTypes.
  Context `{BitVec}.

(* SATP mode values *)
Inductive SatpMode :=
  | Bare       (* No translation - physical addressing *)
  | Sv32_mode  (* Sv32 mode (RV32 only) *)
  | Sv39_mode  (* Sv39 mode (RV64) *)
  | Sv48_mode  (* Sv48 mode (RV64) *)
  | Sv57_mode. (* Sv57 mode (RV64) *)

(* SATP register size depends on VM mode *)
Definition satp_reg_size (mode : vm_mode) : N :=
  match mode with
  | Sv32 => 32
  | Sv39 | Sv48 | Sv57 => 64
  end.

(* SATP register - parameterized by VM mode *)
(* Size: 32 bits for RV32 (Sv32), 64 bits for RV64 (Sv39/48/57) *)
Record SATP {mode : vm_mode} `{VMConfig mode} := {
  satp_bits : bv (satp_reg_size mode);  (* Raw SATP value *)
}.

Arguments SATP : clear implicits.
Arguments Build_SATP {mode} {_} _.

(* Extract mode field from SATP *)
(* Sv32: bit 31, Sv39+: bits 63:60 *)
Definition extract_satp_mode {mode} `{H: VMConfig mode} (satp : @SATP mode H) : SatpMode :=
  match mode with
  | Sv32 =>
      (* Sv32: mode is bit 31 (0=Bare, 1=Sv32) *)
      if bv_test_bit (satp_bits satp) 31
      then Sv32_mode
      else Bare
  | Sv39 | Sv48 | Sv57 =>
      (* Sv39+: mode is bits 63:60 *)
      let mode_bits := bv_to_Z (bv_extract 60 4 (satp_bits satp)) in
      match mode_bits with
      | 0%Z => Bare
      | 8%Z => Sv39_mode
      | 9%Z => Sv48_mode
      | 10%Z => Sv57_mode
      | _ => Bare  (* Invalid mode defaults to Bare *)
      end
  end.

(* Extract ASID from SATP *)
(* Sv32: bits 30:22 (9 bits), Sv39+: bits 59:44 (16 bits) *)
Definition extract_satp_asid {mode} `{H: VMConfig mode} (satp : @SATP mode H) : bv asid_width :=
  match mode with
  | Sv32 => bv_extract 22 asid_width (satp_bits satp)  (* Bits 30:22, 9 bits *)
  | Sv39 | Sv48 | Sv57 => bv_extract 44 asid_width (satp_bits satp)  (* Bits 59:44, 16 bits *)
  end.

(* Extract PPN (page table base) from SATP *)
(* Sv32: bits 21:0 (22 bits), Sv39+: bits 43:0 (44 bits) *)
Definition extract_satp_ppn {mode} `{H: VMConfig mode} (satp : @SATP mode H) : PPN :=
  {| ppn_bits :=
       match mode with
       | Sv32 => bv_extract 0 ppn_width (satp_bits satp)   (* Bits 21:0, 22 bits *)
       | Sv39 | Sv48 | Sv57 => bv_extract 0 ppn_width (satp_bits satp)   (* Bits 43:0, 44 bits *)
       end
  |}.

(* Helper: Mode field size depends on VM mode *)
Definition satp_mode_field_size (mode : vm_mode) : N :=
  match mode with
  | Sv32 => 1
  | Sv39 | Sv48 | Sv57 => 4
  end.

(* Helper: convert SatpMode to bitvector for the mode field *)
Definition satp_mode_to_bv {mode} `{H: VMConfig mode} (m : SatpMode) : bv (satp_mode_field_size mode) :=
  match mode with
  | Sv32 =>
      (* Sv32: 1 bit mode field *)
      match m with
      | Bare => Z_to_bv 1 0
      | Sv32_mode => Z_to_bv 1 1
      | _ => Z_to_bv 1 0  (* Invalid for Sv32 *)
      end
  | Sv39 | Sv48 | Sv57 =>
      (* Sv39+: 4 bit mode field *)
      match m with
      | Bare => Z_to_bv 4 0
      | Sv39_mode => Z_to_bv 4 8
      | Sv48_mode => Z_to_bv 4 9
      | Sv57_mode => Z_to_bv 4 10
      | _ => Z_to_bv 4 0  (* Sv32_mode invalid for RV64 *)
      end
  end.

(* Construct SATP from fields *)
Definition make_satp {mode} `{H: VMConfig mode}
    (m : SatpMode) (asid : bv asid_width) (ppn : PPN) : @SATP mode H :=
  let mode_bv := satp_mode_to_bv m in
  {| satp_bits :=
       match mode with
       | Sv32 =>
           (* MODE[31] @ ASID[30:22] @ PPN[21:0] *)
           (* Total: 1 + 9 + 22 = 32 bits *)
           bv_concat 32 mode_bv (bv_concat 31 asid (ppn_bits ppn))
       | Sv39 | Sv48 | Sv57 =>
           (* MODE[63:60] @ ASID[59:44] @ PPN[43:0] *)
           (* Total: 4 + 16 + 44 = 64 bits *)
           bv_concat 64 mode_bv (bv_concat 60 asid (ppn_bits ppn))
       end
  |}.

End SATPTypes.
