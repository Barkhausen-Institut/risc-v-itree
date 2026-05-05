(** * Bits ↔ BV Conversion

    Bridge between koika's [bits n] (LSB-first boolean vectors)
    and stdpp's [bv m] (Z-backed bitvectors).  The conversion goes
    through N/Z as intermediate representation.

    Provides:
    - [bits_to_bv] / [bv_to_bits]: conversion functions
    - [bits_bv_plus], [bits_bv_minus], ...: per-operation equivalences
*)

From Koika Require Import Frontend.
From Koika Require Import Std.
Require Import stdpp.bitvector.definitions.

From Stdlib Require Import ZArith NArith Lia.

Import BitFuns.

Open Scope N_scope.
Open Scope Z_scope.

Definition bits_to_bv {n : nat} (bs : bits n) : bv (N.of_nat n) :=
  Z_to_bv (N.of_nat n) (Z.of_N (Bits.to_N bs)).

Definition bv_to_bits (n : nat) (b : bv (N.of_nat n)) : bits n :=
  Bits.of_N n (Z.to_N (bv_unsigned b)).

Local Lemma bv_modulus_N2Z (n : nat) :
  bv_modulus (N.of_nat n) = Z.of_N (2 ^ N.of_nat n).
Proof.
  unfold bv_modulus. rewrite N2Z.inj_pow. reflexivity.
Qed.

Lemma bits_to_bv_unsigned {n : nat} (bs : bits n) :
  bv_unsigned (bits_to_bv bs) = Z.of_N (Bits.to_N bs).
Proof.
  unfold bits_to_bv.
  apply Z_to_bv_small.
  split; [lia|].
  rewrite bv_modulus_N2Z.
  apply N2Z.inj_lt.
  apply Bits.to_N_bounded.
Qed.

Lemma bv_bits_bv {n : nat} (bs : bits n) :
  bv_to_bits n (bits_to_bv bs) = bs.
Proof.
  unfold bv_to_bits.
  rewrite bits_to_bv_unsigned.
  rewrite N2Z.id.
  apply Bits.of_N_to_N.
Qed.

(* ------------------------------------------------------------------ *)
(** ** Per-operation equivalence lemmas *)
(* ------------------------------------------------------------------ *)

Section OpEquiv.
  Local Notation bv32 := (bv 32%N).
  Local Notation to_bits := (bv_to_bits 32).
  Local Notation to_bv := (@bits_to_bv 32).

  Local Lemma to_N_to_bits (b : bv32) :
    Bits.to_N (to_bits b) = Z.to_N (bv_unsigned b).
  Proof.
    unfold bv_to_bits.
    rewrite Bits.to_N_of_N_mod.
    rewrite N.mod_small; [reflexivity|].
    pose proof (bv_unsigned_in_range _ b) as [Hlo Hhi].
    apply (proj2 (N2Z.inj_lt _ _)).
    rewrite Z2N.id; [| assumption].
    rewrite <- bv_modulus_N2Z.
    exact Hhi.
  Qed.

  Lemma bits_bv_plus (a b : bv32) :
    to_bv (Bits.plus (to_bits a) (to_bits b)) = bv_add a b.
  Proof.
    apply bv_eq.
    rewrite bits_to_bv_unsigned, Bits.to_N_plus, !to_N_to_bits.
    rewrite bv_add_unsigned.
    unfold bv_wrap, bv_modulus.
    pose proof (bv_unsigned_in_range _ a) as [Ha1 Ha2].
    pose proof (bv_unsigned_in_range _ b) as [Hb1 Hb2].
    rewrite N2Z.inj_mod, N2Z.inj_add, N2Z.inj_pow.
    rewrite !Z2N.id by lia.
    reflexivity.
  Qed.

  Lemma bits_bv_minus (a b : bv32) :
    to_bv (Bits.minus (to_bits a) (to_bits b)) = bv_sub a b.
  Proof.
    apply bv_eq.
    rewrite bits_to_bv_unsigned, Bits.to_N_minus, !to_N_to_bits.
    rewrite bv_sub_unsigned.
    unfold bv_wrap, bv_modulus.
    pose proof (bv_unsigned_in_range _ a) as [Ha1 Ha2].
    pose proof (bv_unsigned_in_range _ b) as [Hb1 Hb2].
    rewrite N2Z.inj_mod, N2Z.inj_sub, N2Z.inj_add, N2Z.inj_pow.
    - rewrite !Z2N.id by lia.
      (* Goal: (2^32 + x - y) mod 2^32 = (x - y) mod 2^32 *)
      replace (Z.of_N 2 ^ Z.of_N (N.of_nat 32) + bv_unsigned a - bv_unsigned b)
        with (bv_unsigned a - bv_unsigned b + 1 * (Z.of_N 2 ^ Z.of_N (N.of_nat 32))) by ring.
      rewrite Z_mod_plus_full.
      reflexivity.
    - (* 2^32 + Z.to_N a >= Z.to_N b *)
      apply N2Z.inj_le.
      rewrite N2Z.inj_add, N2Z.inj_pow.
      rewrite !Z2N.id by lia.
      unfold bv_modulus in Ha2, Hb2.
      lia.
  Qed.

  (* Helper: Bits.to_N commutes with pointwise AND / N.land *)
  Local Lemma to_N_and {sz} (v1 v2 : bits sz) :
    Bits.to_N (Bits.and v1 v2) = N.land (Bits.to_N v1) (Bits.to_N v2).
  Proof.
    induction sz as [|n IH].
    - destruct v1, v2. reflexivity.
    - destruct v1 as [h1 t1], v2 as [h2 t2].
      unfold Bits.and in *; simpl.
      rewrite IH.
      destruct h1, h2, (Bits.to_N t1) as [|px], (Bits.to_N t2) as [|py];
      simpl; rewrite ?N.double_spec, ?N.succ_double_spec.
      (* 1. Handle all the N.land identities first *)
      rewrite ?N.land_0_l, ?N.land_0_r.

      (* 2. Force the arithmetic reductions you were doing manually.
   'replace' with 'by lia' acts like a super-powered 'change' *)
      repeat match goal with
             | |- context[ (1 + 2 * 0)%N ] => change (1 + 2 * 0)%N with 1%N
             | |- context[ (0 + 2 * ?x)%N ] => change (0 + 2 * x)%N with (2 * x)%N
             | |- context[ (1 + 2 * ?x)%N ] => change (1 + 2 * x)%N with (2 * x + 1)%N
             end.

      (* 3. Apply the bitwise lemmas *)
      rewrite ?N.land_odd_odd, ?N.land_odd_even, ?N.land_even_odd, ?N.land_even_even.

      (* 4. Finish off *)
      all: try reflexivity; try lia.
      change (1 + 2 * N.pos px)%N with ((2 * N.pos px) + 1)%N.
      change (1 + 2 * N.pos py)%N with ((2 * N.pos py) + 1)%N.
      rewrite N.land_odd_odd.
      rewrite N.add_comm.
      reflexivity.
      Qed.


  Lemma bits_bv_and (a b : bv32) :
    to_bv (Bits.and (to_bits a) (to_bits b)) = bv_and a b.
  Proof.
    apply bv_eq.
    rewrite bits_to_bv_unsigned, to_N_and, !to_N_to_bits.
    rewrite bv_and_unsigned.
    pose proof (bv_unsigned_in_range _ a) as [Ha1 Ha2].
    pose proof (bv_unsigned_in_range _ b) as [Hb1 Hb2].
    rewrite N2Z.inj_land.
    rewrite !Z2N.id by lia.
    reflexivity.
  Qed.

  Local Lemma to_N_or {sz} (v1 v2 : bits sz) :
    Bits.to_N (Bits.or v1 v2) = N.lor (Bits.to_N v1) (Bits.to_N v2).
  Proof.
    induction sz as [|n IH].
    - destruct v1, v2. reflexivity.
    - destruct v1 as [h1 t1], v2 as [h2 t2].
      unfold Bits.or in *; simpl.
      rewrite IH.
      destruct h1, h2, (Bits.to_N t1) as [|px], (Bits.to_N t2) as [|py];
        simpl; reflexivity.
  Qed.

  Lemma bits_bv_or (a b : bv32) :
    to_bv (Bits.or (to_bits a) (to_bits b)) = bv_or a b.
  Proof.
    apply bv_eq.
    rewrite bits_to_bv_unsigned, to_N_or, !to_N_to_bits.
    rewrite bv_or_unsigned.
    pose proof (bv_unsigned_in_range _ a) as [Ha1 Ha2].
    pose proof (bv_unsigned_in_range _ b) as [Hb1 Hb2].
    rewrite N2Z.inj_lor.
    rewrite !Z2N.id by lia.
    reflexivity.
  Qed.

  Local Lemma to_N_xor {sz} (v1 v2 : bits sz) :
    Bits.to_N (Bits.xor v1 v2) = N.lxor (Bits.to_N v1) (Bits.to_N v2).
  Proof.
    induction sz as [|n IH].
    - destruct v1, v2. reflexivity.
    - destruct v1 as [h1 t1], v2 as [h2 t2].
      unfold Bits.xor in *; simpl.
      rewrite IH.
      destruct h1, h2, (Bits.to_N t1) as [|px], (Bits.to_N t2) as [|py];
      simpl; rewrite ?N.double_spec, ?N.succ_double_spec, ?Pos.mul_1_r;
      try reflexivity; try lia.
      (* Remaining 2 goals: mixed odd/even cases with both tails N.pos.
         Commute 1+2*x to 2*x+1 so we can rewrite back to N.succ_double/N.double,
         then simpl computes N.lxor on the concrete bit-patterns. *)
      all: rewrite (N.add_comm 1), <- ?N.succ_double_spec,
                   ?N.add_0_l, <- ?N.double_spec;
      simpl; reflexivity.
  Qed.

  Lemma bits_bv_xor (a b : bv32) :
    to_bv (Bits.xor (to_bits a) (to_bits b)) = bv_xor a b.
  Proof.
    apply bv_eq.
    rewrite bits_to_bv_unsigned, to_N_xor, !to_N_to_bits.
    rewrite bv_xor_unsigned.
    pose proof (bv_unsigned_in_range _ a) as [Ha1 Ha2].
    pose proof (bv_unsigned_in_range _ b) as [Hb1 Hb2].
    rewrite N2Z.inj_lxor.
    rewrite !Z2N.id by lia.
    reflexivity.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** Shift helpers *)
  (* ------------------------------------------------------------------ *)

  (** The lower k bits of a (k+m)-bit vector, via the Euclidean decomposition
      [v = app (skipn) (firstn)] and [to_N_app]. *)
  Local Lemma to_N_firstn_plus k m (v : bits (k + m)) :
    Bits.to_N (vect_firstn_plus k v) = (Bits.to_N v mod 2 ^ N.of_nat k)%N.
  Proof.
    (* Strategy: prove the Euclidean decomposition of to_N v, then extract mod *)
    enough (Heq : Bits.to_N v =
      (Bits.to_N (vect_skipn_plus k v) * 2 ^ N.of_nat k +
       Bits.to_N (vect_firstn_plus k v))%N).
    { pose proof (Bits.to_N_bounded (vect_firstn_plus k v)) as Hlt.
      rewrite Heq, N.add_comm.
      rewrite N.mod_add by (apply N.pow_nonzero; lia).
      symmetry. apply N.mod_small. exact Hlt. }
    (* Prove the decomposition: to_N v = to_N skipn * 2^k + to_N firstn *)
    pose proof (Bits.to_N_app (vect_skipn_plus k v) (vect_firstn_plus k v)) as Happ.
    rewrite <- Happ.
    (* Goal: to_N v = to_N (Bits.app skipn firstn) *)
    (* Bits.app skipn firstn ≡ vect_app firstn skipn = v *)
    f_equal. symmetry.
    pose proof (vect_app_split v) as Hv.
    rewrite (vect_split_firstn_skipn v) in Hv. cbn [fst snd] in Hv.
    exact Hv.
  Qed.

  (** [Bits.slice 0 5 v] extracts the lower 5 bits. *)
  Local Lemma to_N_slice_0_5 (v : bits 32) :
    Bits.to_N (Bits.slice 0 5 v) = (Bits.to_N v mod 2 ^ 5)%N.
  Proof.
    (* Bits.slice 0 5 v ≡ vect_extend_end_firstn (vect_firstn 5 v) false
       because vect_skipn 0 v computes to v (the cast reduces to eq_refl). *)
    change (Bits.slice 0 5 v) with (vect_extend_end_firstn (vect_firstn 5 v) false).
    rewrite (vect_extend_end_firstn_simpl v 5 false eq_refl).
    rewrite Bits.to_N_rew.
    (* Goal: to_N (vect_firstn 5 v) = to_N v mod 2^5 *)
    transitivity (Bits.to_N (vect_firstn_plus 5 v)).
    - unfold vect_firstn_plus. rewrite Bits.to_N_rew. reflexivity.
    - apply to_N_firstn_plus.
  Qed.

  (** The shift amounts match: [Bits.slice 0 5 (to_bits b)] on the Koika side
      has the same numeric value as [bv_extract 0 5 b] on the stdpp side. *)
  Local Lemma slice_extract_shamt (b : bv32) :
    Z.of_N (Bits.to_N (Bits.slice 0 5 (to_bits b))) =
    bv_unsigned (bv_extract 0 5 b).
  Proof.
    rewrite to_N_slice_0_5, to_N_to_bits.
    rewrite bv_extract_unsigned.
    rewrite Z.shiftr_0_r.
    pose proof (bv_unsigned_in_range _ b) as [Hlo Hhi].
    unfold bv_wrap, bv_modulus.
    rewrite N2Z.inj_mod, N2Z.inj_pow.
    rewrite Z2N.id by lia.
    reflexivity.
  Qed.

  Lemma bits_bv_sll (a b : bv32) :
    let shamt := Bits.slice 0 5 (to_bits b) in
    to_bv (BitFuns.lsl (to_bits a) shamt) =
    bv_shiftl a (bv_zero_extend 32 (bv_extract 0 5 b)).
  Proof.
    apply bv_eq.
    rewrite bits_to_bv_unsigned, to_N_lsl, to_N_to_bits.
    rewrite bv_shiftl_unsigned.
    rewrite bv_zero_extend_unsigned by lia.
    (* LHS: Z.of_N ((Z.to_N (bv_unsigned a) * 2^(to_N shamt)) mod 2^32)
       RHS: bv_wrap 32 (Z.shiftl (bv_unsigned a) (bv_unsigned (bv_extract 0 5 b))) *)
    pose proof (bv_unsigned_in_range _ a) as [Ha1 Ha2].
    pose proof (slice_extract_shamt b) as Hshamt.
    unfold bv_wrap, bv_modulus.
    rewrite Z.shiftl_mul_pow2 by
      (pose proof (bv_unsigned_in_range _ (bv_extract 0 5 b)); lia).
    rewrite <- Hshamt.
    rewrite N2Z.inj_mod, N2Z.inj_mul, N2Z.inj_pow.
    rewrite Z2N.id by lia.
    reflexivity.
  Qed.

  (** [vect_snoc false] does not change the numeric value (appends 0 at MSB). *)
  Local Lemma to_N_vect_snoc_false {n} (v : bits n) :
    Bits.to_N (vect_snoc false v) = Bits.to_N v.
  Proof.
    induction n as [|n IH].
    - destruct v. reflexivity.
    - destruct v as [h t]. simpl. rewrite IH. reflexivity.
  Qed.

  (** A single logical right shift divides by 2. *)
  Local Lemma to_N_lsr1 {sz} (b : bits sz) :
    Bits.to_N (Bits.lsr1 b) = (Bits.to_N b / 2)%N.
  Proof.
    destruct sz as [|n].
    - destruct b. reflexivity.
    - (* change before destruct avoids record-projection reduction issues *)
      change (Bits.lsr1 b) with (vect_snoc false (vect_tl b)).
      rewrite to_N_vect_snoc_false.
      (* Goal: Bits.to_N (vect_tl b) = (Bits.to_N b / 2)%N *)
      rewrite (Bits.to_N_S b). simpl vect_hd.
      destruct (vect_hd b).
      + (* true: (1 + 2*T) / 2 = T *)
        rewrite N.add_comm, N.mul_comm, N.div_add_l by lia.
        change (1 / 2)%N with 0%N.
        lia.
      + (* false: (0 + 2*T) / 2 = T *)
        rewrite N.add_0_l, N.mul_comm, N.div_mul by lia. reflexivity.
  Qed.

  (** Iterated logical right shift divides by 2^n. *)
  Local Lemma to_N_dotimes_lsr sz n (x : bits sz) :
    Bits.to_N (vect_dotimes Bits.lsr1 n x) = (Bits.to_N x / 2 ^ N.of_nat n)%N.
  Proof.
    revert x. induction n as [|n IH]; intro x.
    - cbn [vect_dotimes N.of_nat]. rewrite N.pow_0_r, N.div_1_r. reflexivity.
    - change (vect_dotimes Bits.lsr1 (S n) x)
        with (vect_dotimes Bits.lsr1 n (Bits.lsr1 x)).
      rewrite IH, to_N_lsr1.
      rewrite Nat2N.inj_succ, N.pow_succ_r'.
      rewrite N.div_div by lia.
      f_equal.
  Qed.

  (** [BitFuns.lsr] divides by 2^(shift amount). *)
  Local Lemma to_N_lsr {sz1 sz2} (x : bits sz1) (y : bits sz2) :
    Bits.to_N (BitFuns.lsr x y) = (Bits.to_N x / 2 ^ Bits.to_N y)%N.
  Proof.
    unfold BitFuns.lsr, Bits.lsr.
    rewrite <- (N2Nat.id (Bits.to_N y)).
    apply to_N_dotimes_lsr.
  Qed.

  Lemma bits_bv_srl (a b : bv32) :
    let shamt := Bits.slice 0 5 (to_bits b) in
    to_bv (BitFuns.lsr (to_bits a) shamt) =
    bv_shiftr a (bv_zero_extend 32 (bv_extract 0 5 b)).
  Proof.
    apply bv_eq.
    rewrite bits_to_bv_unsigned, to_N_lsr, to_N_to_bits.
    rewrite bv_shiftr_unsigned.
    rewrite bv_zero_extend_unsigned by lia.
    pose proof (bv_unsigned_in_range _ a) as [Ha1 Ha2].
    pose proof (slice_extract_shamt b) as Hshamt.
    rewrite Z.shiftr_div_pow2 by
      (pose proof (bv_unsigned_in_range _ (bv_extract 0 5 b)); lia).
    rewrite <- Hshamt.
    rewrite N2Z.inj_div, N2Z.inj_pow.
    rewrite Z2N.id by lia.
    reflexivity.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** Arithmetic shift right helpers *)
  (* ------------------------------------------------------------------ *)

  (** Generic [to_N] for [vect_snoc] with any boolean. *)
  Local Lemma to_N_vect_snoc {n} (bit : bool) (v : bits n) :
    Bits.to_N (vect_snoc bit v) = ((if bit then 2 ^ N.of_nat n else 0) + Bits.to_N v)%N.
  Proof.
    destruct bit; [|apply to_N_vect_snoc_false].
    induction n as [|n IH].
    - destruct v. reflexivity.
    - destruct v as [h t]. simpl. rewrite IH. destruct h; simpl;
      rewrite Nat2N.inj_succ, N.pow_succ_r'; lia.
  Qed.

  (** [msb = false] implies the value is below half the modulus. *)
  Local Lemma msb_false_to_N {n} (b : bits (S n)) :
    Bits.msb b = false -> (Bits.to_N b < 2 ^ N.of_nat n)%N.
  Proof.
    revert b. induction n as [|n IH]; intros b Hmsb.
    - destruct b as [h t]. destruct t.
      simpl in *. destruct h; [discriminate|lia].
    - destruct b as [h t]. simpl in Hmsb.
      apply IH in Hmsb. simpl. destruct h;
      rewrite Nat2N.inj_succ, N.pow_succ_r';
      lia.
  Qed.

  (** [msb = true] implies the value is at least half the modulus. *)
  Local Lemma msb_true_to_N {n} (b : bits (S n)) :
    Bits.msb b = true -> (2 ^ N.of_nat n <= Bits.to_N b)%N.
  Proof.
    revert b. induction n as [|n IH]; intros b Hmsb.
    - destruct b as [h t]. destruct t.
      simpl in *. destruct h; [lia|discriminate].
    - destruct b as [h t]. simpl in Hmsb.
      apply IH in Hmsb. simpl. destruct h;
      rewrite Nat2N.inj_succ, N.pow_succ_r';
      lia.
  Qed.

  (** Single-step ASR: [to_N (asr1 b) = msb_contrib + to_N b / 2]. *)
  Local Lemma to_N_asr1 {n} (b : bits (S n)) :
    Bits.to_N (Bits.asr1 b) =
    ((if Bits.msb b then 2 ^ N.of_nat n else 0) + Bits.to_N b / 2)%N.
  Proof.
    change (Bits.asr1 b) with (vect_snoc (Bits.msb b) (Bits.tl b)).
    rewrite to_N_vect_snoc. f_equal.
    rewrite (Bits.to_N_S b). simpl vect_hd.
    destruct (vect_hd b).
    + rewrite N.add_comm, N.mul_comm, N.div_add_l by lia.
      change (1 / 2)%N with 0%N. lia.
    + rewrite N.add_0_l, N.mul_comm, N.div_mul by lia. reflexivity.
  Qed.

  (** [bv_wrap n (bv_swrap n z) = bv_wrap n z]. *)
  Local Lemma bv_wrap_bv_swrap n z :
    bv_wrap n (bv_swrap n z) = bv_wrap n z.
  Proof.
    unfold bv_swrap, bv_wrap.
    replace ((z + bv_half_modulus n) mod bv_modulus n - bv_half_modulus n)
      with ((z + bv_half_modulus n) mod bv_modulus n + (- bv_half_modulus n)) by ring.
    rewrite Zplus_mod_idemp_l.
    f_equal. ring.
  Qed.

  (** Single-step ASR identity at the Z level. *)
  Local Lemma to_N_asr1_Z (b : bits 32) :
    Z.of_N (Bits.to_N (Bits.asr1 b)) =
    bv_wrap 32 (Z.shiftr (bv_swrap 32 (Z.of_N (Bits.to_N b))) 1).
  Proof.
    set (V := Z.of_N (Bits.to_N b)).
    rewrite to_N_asr1. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
    pose proof (Bits.to_N_bounded b) as Hbound.
    assert (HV : 0 <= V < 2 ^ 32).
    { subst V. split; [lia|]. change (Z.of_N (Bits.to_N b) < Z.of_N (2 ^ 32)%N).
      apply N2Z.inj_lt. exact Hbound. }
    destruct (Bits.msb b) eqn:Hmsb.
    - (* msb = true: V >= 2^31 *)
      apply msb_true_to_N in Hmsb.
      assert (HVlo : 2 ^ 31 <= V).
      { subst V. change (Z.of_N (2 ^ N.of_nat 31)%N <= Z.of_N (Bits.to_N b)).
        apply N2Z.inj_le. exact Hmsb. }
      (* bv_swrap 32 V = V - 2^32 *)
      assert (Hswrap : bv_swrap 32 V = V - 2 ^ 32).
      { unfold bv_swrap, bv_wrap.
        change (bv_modulus 32) with (2 ^ 32)%Z.
        change (bv_half_modulus 32) with (2 ^ 31)%Z.
        replace (V + 2 ^ 31) with (V - 2 ^ 31 + 1 * 2 ^ 32) by lia.
        rewrite Z_mod_plus_full.
        rewrite Z.mod_small by lia. lia. }
      rewrite Hswrap.
      (* (V - 2^32) / 2 = V / 2 - 2^31 *)
      replace ((V - 2 ^ 32) / 2) with (V / 2 - 2 ^ 31).
      2:{ replace (V - 2 ^ 32) with ((-2 ^ 31) * 2 + V) by lia.
          rewrite Z.div_add_l by lia. lia. }
      (* bv_wrap 32 (V/2 - 2^31) = V/2 + 2^31 *)
      unfold bv_wrap, bv_modulus.
      change (2 ^ Z.of_N 32) with (2 ^ 32)%Z.
      replace (V / 2 - 2 ^ 31) with (V / 2 + 2 ^ 31 + (-1) * 2 ^ 32) by lia.
      rewrite Z_mod_plus_full.
      rewrite Z.mod_small.
      2:{ split.
          - enough (0 <= V / 2) by lia. apply Z.div_pos; lia.
          - enough (V / 2 < 2 ^ 31) by lia.
            apply Z.div_lt_upper_bound; lia. }
      (* Z.of_N (2^31 + to_N b / 2) *)
      rewrite N2Z.inj_add, N2Z.inj_pow, N2Z.inj_div.
      change (Z.of_N 2) with 2. change (Z.of_N (N.of_nat 31)) with 31%Z.
      fold V. lia.
    - (* msb = false: V < 2^31 *)
      apply msb_false_to_N in Hmsb.
      assert (HVhi : V < 2 ^ 31).
      { subst V. change (Z.of_N (Bits.to_N b) < Z.of_N (2 ^ N.of_nat 31)%N).
        apply N2Z.inj_lt. exact Hmsb. }
      (* bv_swrap 32 V = V *)
      rewrite bv_swrap_small by
        (change (bv_half_modulus 32) with (2 ^ 31)%Z; lia).
      (* bv_wrap 32 (V / 2) = V / 2 *)
      rewrite bv_wrap_small by
        (change (bv_modulus 32) with (2 ^ 32)%Z;
         split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; lia]).
      rewrite N2Z.inj_add, N2Z.inj_div.
      change (Z.of_N 0) with 0%Z. change (Z.of_N 2) with 2%Z.
      fold V. lia.
  Qed.

  (** Iterated ASR equals signed shift right, mod 2^32. *)
  Local Lemma to_N_asr_signed (s : nat) (b : bits 32) :
    Z.of_N (Bits.to_N (vect_dotimes Bits.asr1 s b)) =
    bv_wrap 32 (Z.shiftr (bv_swrap 32 (Z.of_N (Bits.to_N b))) (Z.of_nat s)).
  Proof.
    revert b. induction s as [|s IH]; intro b.
    - cbn [vect_dotimes]. rewrite Z.shiftr_0_r.
      rewrite bv_wrap_bv_swrap.
      pose proof (Bits.to_N_bounded b) as Hb.
      rewrite bv_wrap_small; [reflexivity|].
      unfold bv_modulus. simpl.
      split; [lia|].
      change (Z.of_N (Bits.to_N b) < Z.of_N (2 ^ 32)%N).
      apply N2Z.inj_lt. exact Hb.
    - change (vect_dotimes Bits.asr1 (S s) b)
        with (vect_dotimes Bits.asr1 s (Bits.asr1 b)).
      rewrite IH, to_N_asr1_Z, bv_swrap_wrap.
      (* bv_swrap 32 (Z.shiftr ... 1) = Z.shiftr ... 1 *)
      set (S' := bv_swrap 32 (Z.of_N (Bits.to_N b))).
      assert (HS : - bv_half_modulus 32 <= S' < bv_half_modulus 32)
        by (apply bv_swrap_in_range; lia).
      assert (HS1 : - bv_half_modulus 32 <= Z.shiftr S' 1 < bv_half_modulus 32).
      { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2.
        unfold bv_half_modulus, bv_modulus in HS |- *. simpl in HS |- *.
        split; [apply Z.div_le_lower_bound|apply Z.div_lt_upper_bound]; lia. }
      rewrite bv_swrap_small by exact HS1.
      rewrite Z.shiftr_shiftr by lia.
      f_equal. f_equal. lia.
  Qed.

  (** [BitFuns.asr] equals signed shift right, mod 2^32. *)
  Local Lemma to_N_asr (b : bits 32) (shamt : bits 5) :
    Z.of_N (Bits.to_N (BitFuns.asr b shamt)) =
    bv_wrap 32 (Z.shiftr (bv_swrap 32 (Z.of_N (Bits.to_N b)))
                          (Z.of_N (Bits.to_N shamt))).
  Proof.
    unfold BitFuns.asr, Bits.asr.
    rewrite <- (N2Nat.id (Bits.to_N shamt)).
    rewrite nat_N_Z.
    apply to_N_asr_signed.
  Qed.

  Lemma bits_bv_sra (a b : bv32) :
    let shamt := Bits.slice 0 5 (to_bits b) in
    to_bv (BitFuns.asr (to_bits a) shamt) =
    bv_ashiftr a (bv_zero_extend 32 (bv_extract 0 5 b)).
  Proof.
    apply bv_eq.
    rewrite bits_to_bv_unsigned, to_N_asr, to_N_to_bits.
    rewrite bv_ashiftr_unsigned.
    rewrite bv_zero_extend_unsigned by lia.
    pose proof (slice_extract_shamt b) as Hshamt.
    rewrite <- Hshamt.
    unfold bv_signed.
    rewrite Z2N.id by (pose proof (bv_unsigned_in_range _ a); lia).
    reflexivity.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** Signed/unsigned comparison helpers *)
  (* ------------------------------------------------------------------ *)

  (** Simplify the match expression that appears in [to_2cZ] msb=true case. *)
  Local Lemma neg_match_eq (n : N) :
    (match n with 0%N => (-1)%Z | N.pos x => Z.neg (Pos.succ x) end = - Z.of_N n - 1)%Z.
  Proof.
    destruct n as [|x]; [reflexivity|].
    simpl Z.of_N.
    replace (Z.neg (Pos.succ x)) with (- Z.pos (Pos.succ x))%Z by reflexivity.
    rewrite Pos2Z.inj_succ. lia.
  Qed.

  (** Bridge Koika's two's complement interpretation with stdpp's [bv_signed]. *)
  Local Lemma to_2cZ_bv_signed (v : bv32) :
    Bits.to_2cZ (to_bits v) = bv_signed v.
  Proof.
    set (bs := to_bits v). set (V := bv_unsigned v).
    unfold Bits.to_2cZ.
    pose proof (to_N_to_bits v) as HtoN. fold bs in HtoN.
    pose proof (bv_unsigned_in_range _ v) as [HVlo HVhi].
    fold V in HVlo, HVhi.
    pose proof (Bits.to_N_bounded bs) as Hb.
    assert (HVeq : Z.of_N (Bits.to_N bs) = V)
      by (rewrite HtoN; rewrite Z2N.id; lia).
    destruct (Bits.msb bs) eqn:Hmsb.
    - (* msb = true => V >= 2^31, both sides = V - 2^32 *)
      rewrite neg_match_eq, Bits.to_N_neg.
      rewrite N2Z.inj_sub by lia.
      rewrite N2Z.inj_sub by lia.
      rewrite N2Z.inj_pow.
      change (Z.of_N 2) with 2%Z. change (Z.of_N (N.of_nat 32)) with 32%Z.
      change (Z.of_N 1) with 1%Z.
      rewrite HVeq.
      pose proof (msb_true_to_N _ Hmsb) as Hge.
      assert (HV31 : 2^31 <= V).
      { change (Z.of_N (2 ^ N.of_nat 31)%N <= V). rewrite <- HVeq.
        apply N2Z.inj_le. exact Hge. }
      unfold bv_signed, bv_swrap, bv_wrap.
      fold V.
      change (bv_modulus 32) with (2 ^ 32)%Z.
      change (bv_half_modulus 32) with (2 ^ 31)%Z.
      replace (V + 2 ^ 31) with (V - 2 ^ 31 + 1 * 2 ^ 32) by lia.
      rewrite Z_mod_plus_full. rewrite Z.mod_small by lia. lia.
    - (* msb = false => V < 2^31, both sides = V *)
      assert (Hmatch : match Bits.to_N bs with 0%N => 0%Z | N.pos x => Z.pos x end
                       = Z.of_N (Bits.to_N bs))
        by (destruct (Bits.to_N bs); reflexivity).
      rewrite Hmatch, HVeq.
      pose proof (msb_false_to_N _ Hmsb) as Hlt.
      assert (HVlt : V < 2^31).
      { change (V < Z.of_N (2 ^ N.of_nat 31)%N). rewrite <- HVeq.
        apply N2Z.inj_lt. exact Hlt. }
      symmetry. apply bv_swrap_small.
      change (bv_half_modulus 32) with (2^31)%Z. lia.
  Qed.

  Lemma bits_bv_slt (a b : bv32) :
    to_bv (Bits.extend_end
             (BitFuns.bitfun_of_predicate Bits.signed_lt
                (to_bits a) (to_bits b)) 32 false) =
    bv_zero_extend 32
      (if (bv_signed a <? bv_signed b)%Z
       then Z_to_bv 1 1 else Z_to_bv 1 0).
  Proof.
    apply bv_eq.
    rewrite bits_to_bv_unsigned.
    rewrite (to_N_extend_end_false 1 _ 32).
    unfold BitFuns.bitfun_of_predicate, Bits.signed_lt, Bits.lift_comparison.
    rewrite !to_2cZ_bv_signed.
    rewrite bv_zero_extend_unsigned by lia.
    unfold Bits.is_lt.
    set (cmp := Z.compare (bv_signed a) (bv_signed b)).
    assert (Hcmp : Bits.comparison_beq cmp Lt = (bv_signed a <? bv_signed b)%Z).
    { subst cmp. unfold Z.ltb. destruct (Z.compare (bv_signed a) (bv_signed b)); reflexivity. }
    rewrite Hcmp.
    destruct (bv_signed a <? bv_signed b)%Z;
      simpl; reflexivity.
  Qed.

  Lemma bits_bv_sltu (a b : bv32) :
    to_bv (Bits.extend_end
             (BitFuns.bitfun_of_predicate Bits.unsigned_lt
                (to_bits a) (to_bits b)) 32 false) =
    bv_zero_extend 32
      (if (bv_unsigned a <? bv_unsigned b)%Z
       then Z_to_bv 1 1 else Z_to_bv 1 0).
  Proof.
    apply bv_eq.
    rewrite bits_to_bv_unsigned.
    rewrite (to_N_extend_end_false 1 _ 32).
    unfold BitFuns.bitfun_of_predicate, Bits.unsigned_lt, Bits.lift_comparison.
    rewrite !to_N_to_bits.
    rewrite bv_zero_extend_unsigned by lia.
    unfold Bits.is_lt.
    pose proof (bv_unsigned_in_range _ a) as [Ha1 Ha2].
    pose proof (bv_unsigned_in_range _ b) as [Hb1 Hb2].
    rewrite <- N2Z.inj_compare.
    rewrite !Z2N.id by lia.
    set (cmp := Z.compare (bv_unsigned a) (bv_unsigned b)).
    assert (Hcmp : Bits.comparison_beq cmp Lt = (bv_unsigned a <? bv_unsigned b)%Z).
    { subst cmp. unfold Z.ltb.
      destruct (Z.compare (bv_unsigned a) (bv_unsigned b)); reflexivity. }
    rewrite Hcmp.
    destruct (bv_unsigned a <? bv_unsigned b)%Z;
      simpl; reflexivity.
  Qed.

End OpEquiv.
