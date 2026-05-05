Require Import RiscVITree.events.
Require Import RiscVITree.data.

Require Import stdpp.gmap.
From Stdlib Require Import ZArith.

Section BaseRegistersDef.
  Context `{BitVec}.

  Class BaseRegisters reg_id state word :=
    { get_gp (i:reg_id) (s:state) : word
    ; get_pc (s:state) : word
    ; get_next_pc (s:state) : word
    ; get_zero (s:state) : word
    ; set_gp (i:reg_id) (v: word) (s:state) : state
    ; set_pc (v: word) (s:state) : state
    ; set_next_pc (v: word) (s:state) : state
    ; set_zero (v: word) (s:state) : state
    ; get_mem_byte (addr: Z) (s:state) : option (bv 8)  (** read one byte from memory *)
    ; set_mem_byte (addr: Z) (byte: bv 8) (s:state) : state  (** write one byte to memory *)
    }.

End BaseRegistersDef.
