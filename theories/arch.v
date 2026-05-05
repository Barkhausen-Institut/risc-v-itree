Require Import Stdlib.NArith.BinNat.
Require Import stdpp.fin.

Local Open Scope N_scope.

Module Type config.
  Parameter num_regs : nat.
  Parameter XLEN : N.
  Parameter ILEN : N.  (** Instruction bitwidth: 32 for standard, 16 for compressed *)
End config.

(** Parameterized register ID type used by decoder and encoder *)
Definition reg_id (n : nat) := stdpp.fin.fin n.

Inductive WIDTH :=
| Byte
| Half
| Word
| Doubleword.

(** Convert WIDTH to number of bytes *)
Definition width_to_bytes (w : WIDTH) : N :=
  match w with
  | Byte => 1
  | Half => 2
  | Word => 4
  | Doubleword => 8
  end.

(** Convert WIDTH to number of bits *)
Definition width_to_bits (w : WIDTH) : N :=
  8 * width_to_bytes w.

Inductive ExecResult :=
| Retire_Success
| Illegal_Instruction.
(** TODO: add other execution results *)

(** Result type for memory operations, corresponding to Sail's Result type.

    Memory operations (vmem_read/vmem_write) can succeed with data or fail
    with a memory exception. The error type is fixed to ExecResult since
    memory exceptions (alignment faults, access faults, page faults) are
    returned as execution results.
*)
Inductive Result (T : Type) : Type :=
| Ok : T -> Result T
| Err : ExecResult -> Result T.

Arguments Ok {T}.
Arguments Err {T}.
