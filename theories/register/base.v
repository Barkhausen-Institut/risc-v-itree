Require Import RiscVITree.arch.
Require Import RiscVITree.register.
Require Import RiscVITree.events.

Require Import stdpp.prelude.
Require Import stdpp.fin.
Require Import stdpp.gmap.
Require Import RiscVITree.data.
Require Import RiscVITree.data.stdpp_impl.

From RecordUpdate Require Import RecordUpdate.

(** Import CSR addresses from the centralized definition *)
From RiscVITree.extensions.Zicsr Require Export csr_addrs.

(** * SAIL reference:
      https://github.com/riscv/sail-riscv/blob/master/model/core/regs.sail

      This definition is polymorph over
      - the number of general-purpose registers [num_regs] and
      - the size of the registers [word_length].
 *)

Module State (Import a: config).
  Definition regidx := fin num_regs.

  Section StateSec.
    Existing Instance StdppBV.

    (** Memory is represented as a finite map from addresses (as Z) to bytes.
        We use Z for addresses because:
        - stdpp's gmap requires keys with EqDecision and Countable instances
        - bv XLEN can be converted to/from Z
        - Simpler than defining Countable instance for bv
    *)
    (** CSR addresses are imported from RiscVITree.extensions.Zicsr.csr_addrs *)

    Record state :=
    { pc : bv XLEN
    ; next_pc : bv XLEN
    ; gp_regs: vec (bv XLEN) num_regs
    ; fp_regs: gmap regidx (bv 32)  (** F extension: floating-point registers f0-f31 *)
    ; zero : bv XLEN
    ; memory : gmap Z (bv 8)  (** byte-addressable memory: address -> byte *)
    ; satp : bv XLEN          (** SATP register for virtual memory translation *)
    ; mstatus : bv XLEN       (** mstatus CSR (contains MXR, SUM, and other flags) *)
    ; priv : N                (** Current privilege level: 0=U-mode, 1=S-mode, 3=M-mode *)
    (* TODO: reservation should use bv paddr_width instead of Z for type safety *)
    ; reservation : option (Z * WIDTH)  (** LR/SC reservation: (physical address, width) or None *)
    ; csrs : gmap Z (bv XLEN) (** CSR storage: address -> value *)
    }.

    #[export] Instance RiscVBaseRegs : BaseRegisters regidx state (bv XLEN) :=
      { get_gp i s := (gp_regs s) !!! i
      ; get_pc s := pc s
      ; get_next_pc s := next_pc s
      ; get_zero s := zero s
      ; set_gp i v s := set gp_regs (fun gps => vinsert i v gps) s
      ; set_pc v s := set pc (fun _ => v) s
      ; set_next_pc v s := set next_pc (fun _ => v) s
      ; set_zero v s := set zero (fun _ => v) s
      ; get_mem_byte addr s := (memory s) !! addr  (** gmap lookup notation *)
      ; set_mem_byte addr byte s := set memory (fun m => <[addr := byte]> m) s  (** gmap insert notation *)
      }.

    Definition initial_regs pc_init_val next_pc_init_val gp_init_val zero_init_val
                           satp_init_val mstatus_init_val priv_init_val : state :=
      {| pc := pc_init_val
       ; next_pc := next_pc_init_val
       ; gp_regs := stdpp.vector.fun_to_vec gp_init_val
       ; fp_regs := ∅  (** empty FP registers initially (default to 0) *)
       ; zero := zero_init_val
       ; memory := ∅  (** empty memory *)
       ; satp := satp_init_val
       ; mstatus := mstatus_init_val
       ; priv := priv_init_val
       ; reservation := None  (** no reservation initially *)
       ; csrs := ∅  (** empty CSR storage initially *)
      |}.

    (** Helper: Read a CSR value from the CSR map *)
    Definition csr_read (addr : Z) (s : state) : option (bv XLEN) :=
      (csrs s) !! addr.

    (** Helper: Write a CSR value to the CSR map *)
    Definition csr_write (addr : Z) (val : bv XLEN) (s : state) : state :=
      set csrs (fun m => <[addr := val]> m) s.

    (** F Extension: Read a floating-point register - returns 0 if not initialized *)
    Definition get_fp (i : regidx) (s : state) : bv 32 :=
      match (fp_regs s) !! i with
      | Some v => v
      | None => Z_to_bv 32 0
      end.

    (** F Extension: Write a floating-point register *)
    Definition set_fp (i : regidx) (v : bv 32) (s : state) : state :=
      set fp_regs (fun m => <[i := v]> m) s.

    (** Helper: Check CSR privilege level from address bits [9:8] *)
    Definition csr_min_priv (addr : Z) : N :=
      Z.to_N ((addr / 256) mod 4).

    (** Helper: Check if CSR is read-only (address bits [11:10] = 0b11) *)
    Definition csr_is_readonly (addr : Z) : bool :=
      Z.eqb ((addr / 1024) mod 4) 3.

    Definition reg' (n:nat) {H:n < num_regs} : regidx := @nat_to_fin n num_regs H.

    (** Helper: Extract MXR bit from mstatus (bit 19) *)
    Definition get_mxr (s : state) : bool :=
      bv_test_bit (mstatus s) 19.

    (** Helper: Extract SUM bit from mstatus (bit 18) *)
    Definition get_sum (s : state) : bool :=
      bv_test_bit (mstatus s) 18.

    (** Helper: Get current SATP register *)
    Definition get_satp (s : state) : bv XLEN :=
      satp s.

    (** Helper: Get current privilege level *)
    Definition get_priv (s : state) : N :=
      priv s.

    (** Helper: Extract VM mode from SATP register
        For RV32: bit 31 determines mode (0=Bare, 1=Sv32)
        For RV64: bits [63:60] determine mode (0=Bare, 8=Sv39, 9=Sv48, 10=Sv57)
    *)
    Definition get_vm_mode (s : state) : N :=
      if (XLEN =? 32)%N then
        (* RV32: mode is satp[31] *)
        if bv_test_bit (satp s) 31 then 1%N  (* Sv32 *)
        else 0%N  (* Bare *)
      else
        (* RV64: mode is satp[63:60] *)
        let mode_bits := bv_extract 60 4 (satp s) in
        Z.to_N (bv_to_Z mode_bits).

    (** Helper: Get current reservation (for LR/SC) *)
    Definition get_reservation (s : state) : option (Z * WIDTH) :=
      reservation s.

    (** Helper: Set reservation (for LR instruction)
        TODO: addr should be bv paddr_width for type safety *)
    Definition set_reservation (addr : Z) (width : WIDTH) (s : state) : state :=
      set reservation (fun _ => Some (addr, width)) s.

    (** Helper: Clear reservation (for SC, stores, context switches) *)
    Definition clear_reservation (s : state) : state :=
      set reservation (fun _ => None) s.

    (** Helper: Check if address and width match current reservation
        TODO: addr should be bv paddr_width for type safety *)
    Definition check_reservation (addr : Z) (width : WIDTH) (s : state) : bool :=
      match reservation s with
      | None => false
      | Some (res_addr, res_width) =>
          andb (Z.eqb addr res_addr)
               (match width, res_width with
                | arch.Word, arch.Word => true
                | arch.Doubleword, arch.Doubleword => true
                | _, _ => false
                end)
      end.

  End StateSec.

  Ltac reg n := refine (reg' n); simpl; unfold num_regs; lia.

  (* Re-exporting this here because of the notation clash
     of [stdpp] and [ItreeNotations]. *)
  Definition fin_eq {n} (a b : fin n) : bool := bool_decide (a=b).

End State.
