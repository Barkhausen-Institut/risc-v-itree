(** CSR Address Definitions

    This file contains well-known CSR (Control and Status Register) addresses
    used by various RISC-V extensions.

    Separated from register/base.v to allow extensions to import CSR addresses
    without importing the full State module, avoiding type inference issues.
*)

From Stdlib Require Import ZArith.

Local Open Scope Z_scope.

(** * Machine-level CSRs *)
Definition CSR_MSTATUS  : Z := 0x300.  (** Machine status register *)
Definition CSR_MISA     : Z := 0x301.  (** Machine ISA and extensions *)
Definition CSR_MIE      : Z := 0x304.  (** Machine interrupt-enable register *)
Definition CSR_MTVEC    : Z := 0x305.  (** Machine trap-handler base address *)
Definition CSR_MSCRATCH : Z := 0x340.  (** Scratch register for machine trap handlers *)
Definition CSR_MEPC     : Z := 0x341.  (** Machine exception program counter *)
Definition CSR_MCAUSE   : Z := 0x342.  (** Machine trap cause *)
Definition CSR_MTVAL    : Z := 0x343.  (** Machine bad address or instruction *)
Definition CSR_MIP      : Z := 0x344.  (** Machine interrupt pending *)

(** * Supervisor-level CSRs *)
Definition CSR_SATP     : Z := 0x180.  (** Supervisor address translation and protection *)

(** * F Extension: Floating-point CSRs *)
Definition CSR_FFLAGS : Z := 0x001.  (** Floating-point exception flags *)
Definition CSR_FRM    : Z := 0x002.  (** Floating-point rounding mode *)
Definition CSR_FCSR   : Z := 0x003.  (** Floating-point control and status (fflags + frm) *)
