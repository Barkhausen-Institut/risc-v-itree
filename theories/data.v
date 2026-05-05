From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.NArith.

Class BitVec := {
  (** The bitvector data type. bv n: n is the bitwidth of the bitvector *)
  bv : N -> Type;

  (** The operations of bitvector. *)
  sign_extend: forall {n} m, bv n -> bv m;
  bv_add: forall {n}, bv n -> bv n -> bv n;
  bv_sub: forall {n}, bv n -> bv n -> bv n;
  bv_and: forall {n}, bv n -> bv n -> bv n;
  bv_or : forall {n}, bv n -> bv n -> bv n;
  bv_xor : forall {n}, bv n -> bv n -> bv n;
  bv_not: forall {n}, bv n -> bv n;
  zero_extend : forall {n} m, bv n -> bv m;
  bv_slt: forall {n}, bv n -> bv n -> bv 1;
  bv_sltu: forall {n}, bv n -> bv n -> bv 1;
  bv_shiftl : forall {n}, bv n -> bv n -> bv n;
  bv_shiftr : forall {n}, bv n -> bv n -> bv n;
  bv_ashiftr : forall {n}, bv n -> bv n -> bv n;
  bv_equal : forall {n}, bv n -> bv n -> bool;
  bv_lt : forall {n}, bv n -> bv n -> bool;
  bv_ltu : forall {n}, bv n -> bv n -> bool;
  bv_concat : forall {n1} {n2} n, bv n1 -> bv n2 -> bv n;
  Z_to_bv : forall n, Z -> bv n;
  bv_to_Z : forall {n}, bv n -> Z;
  bv_to_N : forall {n}, bv n -> N;
  bv_extract: forall {n}, N -> forall l : N,  bv n -> bv l;
  bv_test_bit : forall {n}, bv n -> N -> bool;

  (** M-extension operations: multiplication and division *)
  bv_mul : forall {n}, bv n -> bv n -> bv n;
  bv_divu : forall {n}, bv n -> bv n -> bv n;
  bv_modu : forall {n}, bv n -> bv n -> bv n;
  bv_quots : forall {n}, bv n -> bv n -> bv n;
  bv_rems : forall {n}, bv n -> bv n -> bv n;
}.
