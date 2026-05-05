(* ******************************************************************* *)
(*                                                                     *)
(*   AddressStdpp.v                                                    *)
(*   Concrete equality proofs for Address types with StdppBV          *)
(*                                                                     *)
(* ******************************************************************* *)

From RiscVITree.vmem Require Import VMConfig Address.
From RiscVITree.data Require Import stdpp_impl.
From stdpp Require Import bitvector.definitions prelude.

(** StdppBV is now directly available from stdpp_impl without module instantiation *)


(** Concrete equality instance for VirtAddr with StdppBV *)
#[export] Instance VirtAddr_eq_dec_stdpp {mode} `{VMConfig mode}
  : @EqDecision (@VirtAddr StdppBV mode _).
Proof.
  intros [va1] [va2].
  destruct (decide (bv_unsigned va1 = bv_unsigned va2)).
  - left. f_equal.
    apply bv_eq.
    assumption.
  - right. intro contra.
    inversion contra. subst.
    apply n. reflexivity.
Qed.

(** Concrete equality instance for PhysAddr with StdppBV *)
#[export] Instance PhysAddr_eq_dec_stdpp {mode} `{VMConfig mode}
  : @EqDecision (@PhysAddr StdppBV mode _).
Proof.
  intros [pa1] [pa2].
  destruct (decide (bv_unsigned pa1 = bv_unsigned pa2)).
  - left. f_equal.
    apply bv_eq.
    assumption.
  - right. intro contra.
    inversion contra. subst.
    apply n. reflexivity.
Qed.

(** Concrete equality instance for VPN with StdppBV *)
#[export] Instance VPN_eq_dec_stdpp {mode} `{VMConfig mode}
  : @EqDecision (@VPN StdppBV mode _).
Proof.
  intros [vpn1] [vpn2].
  destruct (decide (bv_unsigned vpn1 = bv_unsigned vpn2)).
  - left. f_equal.
    apply bv_eq.
    assumption.
  - right. intro contra.
    inversion contra. subst.
    apply n. reflexivity.
Qed.

(** Concrete equality instance for PPN with StdppBV *)
#[export] Instance PPN_eq_dec_stdpp {mode} `{VMConfig mode}
  : @EqDecision (@PPN StdppBV mode _).
Proof.
  intros [ppn1] [ppn2].
  destruct (decide (bv_unsigned ppn1 = bv_unsigned ppn2)).
  - left. f_equal.
    apply bv_eq.
    assumption.
  - right. intro contra.
    inversion contra. subst.
    apply n. reflexivity.
Qed.
