Require Import RiscVITree.arch.
Require Import RiscVITree.data.
Require Import Stdlib.NArith.NArith.
Require Import stdpp.fin.

Local Open Scope N_scope.

(** Memory access types - corresponds to Sail's Read/Write/Execute access types.
    Used by memory operations to specify the type of access for permission checking.
    Moved outside Events module so it can be used independently by vmem code.
*)
Inductive AccessType :=
| Read           (* Load operation *)
| Write          (* Store operation *)
| Execute        (* Instruction fetch *)
| ReadWrite.     (* Atomic read-modify-write: LR/SC, AMO *)

Module Events (Import c : config).

  Definition regidx : Type := fin num_regs.

  Section event.
    Context `{BitVec}.

  Variant ProcessorE : Type -> Type :=
  | RegRead (r : regidx) : ProcessorE (bv XLEN)
  | RegWrite (r : regidx) (d : bv XLEN) : ProcessorE unit
  (** F extension: floating-point register operations *)
  | FPRegRead (r : regidx) : ProcessorE (bv 32)
  | FPRegWrite (r : regidx) (d : bv 32) : ProcessorE unit
  | NextPCWrite (i_addr : bv XLEN) : ProcessorE unit
  | NextPCRead : ProcessorE (bv XLEN)
  | PCRead : ProcessorE (bv XLEN)
  | PCWrite (addr : bv XLEN) : ProcessorE unit
  (** CSR operations for Zicsr extension *)
  | CSRRead (addr : bv 12) : ProcessorE (Result (bv XLEN))
  | CSRWrite (addr : bv 12) (val : bv XLEN) : ProcessorE (Result unit)
  (** Privilege level operations (for MRET, SRET, trap handling) *)
  | PrivRead : ProcessorE N
  | PrivWrite (priv : N) : ProcessorE unit.

  (*
      Layered Memory Event Architecture:

      Level 1: VMemE (Simple Virtual Memory)
      - vmem_read/vmem_write in Sail
      - Simplified interface with aq=rl=res=false
      - Used by most instructions

      Level 2: VMemAddrE (Full Virtual Memory)
      - vmem_read_addr/vmem_write_addr in Sail
      - Full parameters including atomics (aq, rl, res)
      - Performs virtual-to-physical address translation

      Level 3: PMemE (Physical Memory)
      - mem_read/mem_write in Sail
      - Direct physical memory access (no translation)
      - Used by page table walk and final memory operations

      Handler composition:
        VMemE ~> itree VMemAddrE     (read register, add default parameters)
        VMemAddrE ~> itree PMemE     (perform translation)
        PMemE ~> stateT state itree  (access actual memory)
  *)

  (** Level 1: Simple Virtual Memory Events
      Correspondence to Sail: vmem_read/vmem_write
      Takes virtual address directly, with default atomic parameters
      res: reservation flag for LR/SC operations (true = reservation operation) *)
  Variant VMemE : Type -> Type :=
  | VMemRead (vaddr : bv XLEN) (offset : bv XLEN) (width : WIDTH) (res : bool)
      : VMemE (Result (bv XLEN))
  | VMemWrite (vaddr : bv XLEN) (offset : bv XLEN) (width : WIDTH) (data : bv XLEN) (res : bool)
      : VMemE (Result unit)
  | VMemInstrFetch (addr : bv XLEN)
      : VMemE (Result (bv 32)).

  (** Level 2: Full Virtual Memory Events
      Correspondence to Sail: vmem_read_addr/vmem_write_addr
      Includes all parameters, performs address translation *)
  Variant VMemAddrE : Type -> Type :=
  | VMemReadAddr (vaddr : bv XLEN) (offset : bv XLEN) (width : WIDTH)
                 (access : AccessType) (aq : bool) (rl : bool) (res : bool)
      : VMemAddrE (Result (bv XLEN))
  | VMemWriteAddr (vaddr : bv XLEN) (offset : bv XLEN) (width : WIDTH) (data : bv XLEN)
                  (access : AccessType) (aq : bool) (rl : bool) (res : bool)
      : VMemAddrE (Result unit)
  | VMemAddrInstrFetch (addr : bv XLEN)
      : VMemAddrE (Result (bv 32)).

  End event.

End Events.

(** Level 3: Physical Memory Events
    Correspondence to Sail: mem_read_priv/mem_write_priv
    Direct physical memory access, no translation
    Parameterized by physical address width only
    Data width is determined by WIDTH parameter
    res: reservation flag for LR/SC operations (true = reservation operation)
    Note: width_to_bits is defined in arch.v *)
Section PMemEvents.
  Context `{BitVec}.

  Variant PMemE (paddr_width : N) : Type -> Type :=
  | PMemRead (paddr : bv paddr_width) (width : WIDTH) (res : bool)
      : PMemE paddr_width (Result (bv (width_to_bits width)))
  | PMemWrite (paddr : bv paddr_width) (width : WIDTH) (data : bv (width_to_bits width)) (res : bool)
      : PMemE paddr_width (Result unit).

End PMemEvents.
