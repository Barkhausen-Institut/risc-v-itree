Require Import stdpp.prelude.
Require Import stdpp.bitvector.definitions.
Require Import RiscVITree.data.
Require Import RiscVITree.arch.

(** StdppBV: BitVec instance using stdpp bitvectors.
    This is defined outside the module since it doesn't depend on arch config. *)
#[export] Instance StdppBV : BitVec := {
  bv := definitions.bv;

  sign_extend _ := definitions.bv_sign_extend;
  bv_add _ := definitions.bv_add;
  bv_sub _ := definitions.bv_sub;
  bv_and _ := definitions.bv_and;
  bv_or  _ := definitions.bv_or;
  bv_xor _ := definitions.bv_xor;
  bv_not _ := definitions.bv_not;
  bv_shiftl _ := definitions.bv_shiftl;
  bv_shiftr _ := definitions.bv_shiftr;
  bv_ashiftr _ := definitions.bv_ashiftr;

  zero_extend _ := bv_zero_extend;

  bv_slt {n : N} {bv_x bv_y : definitions.bv n} :=
    if (bv_signed bv_x <? bv_signed bv_y)%Z
    then definitions.Z_to_bv 1 1 else definitions.Z_to_bv 1 0;

  bv_sltu {n : N} {bv_x bv_y : definitions.bv n} :=
    if (bv_unsigned bv_x <? bv_unsigned bv_y)%Z
    then definitions.Z_to_bv 1 1 else definitions.Z_to_bv 1 0;

  bv_equal {n : N} {bv_x bv_y : definitions.bv n} :=
    (bv_signed bv_x =? bv_signed bv_y)%Z;

  bv_lt {n : N} {bv_x bv_y : definitions.bv n} :=
    (bv_signed bv_x <? bv_signed bv_y)%Z;

  bv_ltu {n : N} {bv_x bv_y : definitions.bv n} :=
    (bv_unsigned bv_x <? bv_unsigned bv_y)%Z;

  bv_concat {n1 : N} {n2 : N} (n : N)
    {bv_x : definitions.bv n1} {bv_y: definitions.bv n2} :=
    definitions.bv_concat n bv_x bv_y;

  Z_to_bv (n : N) (z : Z) := definitions.Z_to_bv n z;

  bv_to_Z {n : N} (bv_x : definitions.bv n) := definitions.bv_unsigned bv_x;

  bv_to_N {n : N} (bv_x : definitions.bv n) := Z.to_N (definitions.bv_unsigned bv_x);

  bv_extract _ := definitions.bv_extract;

  bv_test_bit {n : N} (bv_x : definitions.bv n) (bit : N) :=
    if (definitions.bv_unsigned (definitions.bv_extract bit 1 bv_x) =? 0)%Z
    then false else true;

  (** M-extension operations *)
  bv_mul {n : N} (bv_x bv_y : definitions.bv n) :=
    definitions.bv_mul bv_x bv_y;

  bv_divu {n : N} (bv_x bv_y : definitions.bv n) :=
    definitions.bv_divu bv_x bv_y;

  bv_modu {n : N} (bv_x bv_y : definitions.bv n) :=
    definitions.bv_modu bv_x bv_y;

  bv_quots {n : N} (bv_x bv_y : definitions.bv n) :=
    definitions.bv_quots bv_x bv_y;

  bv_rems {n : N} (bv_x bv_y : definitions.bv n) :=
    definitions.bv_rems bv_x bv_y;
}.

Lemma bv_extract_concat_snd b s m n k (b1: definitions.bv m) (b2: definitions.bv n):
  (s = m + n)%N → (b + k ≤ n)%N →
  definitions.bv_extract b k (definitions.bv_concat s b1 b2) =
  definitions.bv_extract b k b2.
Proof.
  intros -> ?.
  apply bv_eq.
  rewrite !bv_extract_unsigned, bv_concat_unsigned, !bv_wrap_land;
    [| reflexivity].
  apply Z.bits_inj_iff' => ??.
  rewrite !Z.land_spec, !Z.shiftr_spec, Z.lor_spec, Z.shiftl_spec, Z.ones_spec; [|lia..].
  case_bool_decide; rewrite ?andb_false_r, ?andb_true_r; [|done].
  rewrite <-(bv_wrap_bv_unsigned _ b1).
  rewrite Z.testbit_neg_r.
  - rewrite orb_false_l.
    reflexivity.
  - lia.
Qed.

Lemma bv_extract_concat_fst b s m n k (b1: definitions.bv m) (b2: definitions.bv n):
  (s = m + n)%N → (n <= b)%N → (b + k ≤ m + n)%N →
  definitions.bv_extract b k (definitions.bv_concat s b1 b2) =
  definitions.bv_extract (b - n) k b1.
Proof.
  intros -> ? ?.
  apply bv_eq.
  rewrite !bv_extract_unsigned, bv_concat_unsigned, !bv_wrap_land;
    [| reflexivity].
  apply Z.bits_inj_iff' => ??.
  rewrite !Z.land_spec, !Z.shiftr_spec, Z.lor_spec, Z.shiftl_spec, Z.ones_spec; [|lia..].
  case_bool_decide; rewrite ?andb_false_r, ?andb_true_r; [|done].
  rewrite <-(bv_wrap_bv_unsigned _ b2).
  rewrite bv_wrap_spec_high, ?orb_false_r; [| lia].
  rewrite N2Z.inj_sub; [| exact H].
  rewrite Z.add_sub_assoc.
  reflexivity.
Qed.

Lemma extract_exact n (b : bv n): bv_extract 0 n b = b.
Proof.
  apply bv_eq.
  rewrite !bv_extract_unsigned, !bv_wrap_land by done.
  apply Z.bits_inj_iff' => ??.
  rewrite !Z.land_spec, !Z.shiftr_spec, Z.ones_spec; [|lia..].
  case_bool_decide.
  - rewrite ?andb_true_r, ?Z.add_0_r; reflexivity.
  - rewrite ?andb_false_r.
    rewrite <- (bv_wrap_bv_unsigned _ _).
    rewrite bv_wrap_spec_high; [reflexivity | lia].
Qed.

Lemma bv_Z_roundtrip n v : (0 ≤ v)%Z -> (v < bv_modulus n)%Z -> bv_to_Z (Z_to_bv n v) = v.
Proof.
  intros ? ?.
  rewrite Z_to_bv_unsigned.
  unfold bv_wrap.
  rewrite Z.mod_small; lia.
Qed.

Lemma Z_bv_roundtrip n (v : bv n) : Z_to_bv n (bv_to_Z v) = v.
Proof.
  unfold bv_to_Z.
  apply Z_to_bv_bv_unsigned.
Qed.

(** Sign extending zero gives zero *)
Lemma bv_sign_extend_zero (m n : N) :
  definitions.bv_sign_extend m (definitions.Z_to_bv n 0) = definitions.Z_to_bv m 0.
Proof.
  apply bv_eq.
  rewrite bv_sign_extend_unsigned.
  rewrite !Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap.
  simpl.
  rewrite Z.mod_0_l; [| unfold bv_modulus; lia].
  assert (Hz: definitions.Z_to_bv n 0 = bv_0 n).
  {
    apply bv_eq.
    rewrite Z_to_bv_unsigned.
    rewrite (@bv_0_unsigned n).
    unfold bv_wrap.
    unfold bv_modulus.
    compute.
    reflexivity.
  }
  rewrite Hz.
  rewrite (@bv_0_signed n).
  compute.
  reflexivity.
Qed.

(** Adding zero to a bitvector gives the same bitvector *)
Lemma bv_add_zero_r (n : N) (bv1 : bv n) :
  definitions.bv_add bv1 (definitions.Z_to_bv n 0) = bv1.
Proof.
  apply bv_eq.
  rewrite bv_add_unsigned.
  rewrite Z_to_bv_unsigned.
  unfold bv_wrap.
  rewrite Z.mod_0_l; [| unfold bv_modulus; lia].
  rewrite Z.add_0_r.
  apply bv_wrap_bv_unsigned.
Qed.

(** Shifting left by 2 gives 4 * v when converted to unsigned Z (no overflow) *)
Lemma bv_shiftl_2_unsigned (n : N) (v : bv n) :
  (2 <= n)%N ->
  (4 * bv_unsigned v < bv_modulus n)%Z ->
  bv_unsigned (definitions.bv_shiftl v (definitions.Z_to_bv n 2)) =
  (4 * bv_unsigned v)%Z.
Proof.
  intros Hn Hno_overflow.
  rewrite bv_shiftl_unsigned.
  rewrite Z_to_bv_unsigned.
  (* First simplify bv_wrap n 2 = 2 when n >= 2 *)
  unfold bv_wrap.
  rewrite (Z.mod_small 2 (bv_modulus n)).
  2: {
    unfold bv_modulus.
    split; [lia|].
    (* Need to prove 2 < 2^n when n >= 2 *)
    (* 2^n >= 2^2 = 4 > 2 when n >= 2 *)
    assert (Hle: (2 ^ 2 <= 2 ^ Z.of_N n)%Z).
    { apply Z.pow_le_mono_r; lia. }
    lia.
  }
  rewrite Z.shiftl_mul_pow2; [| lia].
  simpl.
  rewrite Z.mod_small.
  - lia.
  - split.
    apply Z.mul_nonneg_nonneg. apply bv_unsigned_in_range. lia.
    lia.
Qed.

(** Adding two bitvectors: unsigned value equals sum when no overflow *)
Lemma bv_add_unsigned_no_overflow (n : N) (x y : bv n) :
  (bv_unsigned x + bv_unsigned y < bv_modulus n)%Z ->
  bv_unsigned (definitions.bv_add x y) = (bv_unsigned x + bv_unsigned y)%Z.
Proof.
  intros Hno_overflow.
  rewrite bv_add_unsigned.
  unfold bv_wrap.
  rewrite Z.mod_small; [reflexivity|].
  split.
  - apply Z.add_nonneg_nonneg; apply bv_unsigned_in_range.
  - exact Hno_overflow.
Qed.

(** Concatenating a bitvector with zeros equals shifting left.
    bv_concat n (Z_to_bv m (bv_unsigned imm)) (Z_to_bv k 0) = bv_shiftl (bv_zero_extend n imm) (Z_to_bv n (Z.of_N k))
    where n = m + k *)
Lemma bv_concat_zero_eq_shiftl (m k : N) (imm : bv m) :
  definitions.bv_concat (m + k)
    (definitions.Z_to_bv m (definitions.bv_unsigned imm))
    (definitions.Z_to_bv k 0) =
  definitions.bv_shiftl (definitions.bv_zero_extend (m + k) imm) (definitions.Z_to_bv (m + k) (Z.of_N k)).
Proof.
  apply definitions.bv_eq.
  rewrite definitions.bv_concat_unsigned; [| lia].
  rewrite definitions.bv_shiftl_unsigned.
  rewrite definitions.bv_zero_extend_unsigned; [| lia].
  rewrite !definitions.Z_to_bv_unsigned.
  rewrite definitions.bv_wrap_small;
  [|
    pose proof (definitions.bv_unsigned_in_range m imm) as [Hlo Hhi];
    lia
  ].
  rewrite definitions.bv_wrap_small; [| unfold bv_modulus; lia].
  rewrite Z.shiftl_mul_pow2; [| lia].
  rewrite Z.shiftl_mul_pow2.
  rewrite definitions.bv_wrap_small.
  rewrite Z.lor_0_r.
  - f_equal.
    rewrite bv_wrap_small; [reflexivity | ].
    split; [ lia | ].
    unfold bv_modulus.
    apply Z.lt_le_trans with (m := (2 ^ Z.of_N k)%Z).
    + apply Z.pow_gt_lin_r; lia.
    + apply Z.pow_le_mono_r; lia.
  - split.
    + apply Z.mul_nonneg_nonneg.
      {
        apply bv_unsigned_in_range.
      }
      {
        apply Z.pow_nonneg. lia.
      }
    + pose proof (bv_unsigned_in_range m imm) as [Hlo Hhi].
      unfold bv_modulus in *.
      rewrite N2Z.inj_add, Z.pow_add_r; [| lia | lia].
      rewrite bv_wrap_small.
      apply Z.compare_lt_iff.
      nia.
      unfold bv_modulus in *.
      split; [lia |].
      eapply Z.lt_le_trans; [apply Z.pow_gt_lin_r | apply Z.pow_le_mono_r]; lia.
  - pose proof (bv_wrap_in_range (m + k) (Z.of_N k)) as [H _].
    assumption.
Qed.

Lemma bv_concat_extract i o s p q n (v: bv n) :
  (0 ≤ i < n)%N → (i + p < n)%N -> (i + p + q ≤ n)%N ->
  (s = p + q)%N -> (o = i + p)%N ->
  definitions.bv_concat s (bv_extract o q v) (bv_extract i p v) =
  bv_extract i s v.
Proof.
  intros.
  apply bv_eq.
  rewrite bv_concat_unsigned; [| lia..].
  rewrite !bv_extract_unsigned, !bv_wrap_land by done.
  apply Z.bits_inj_iff' => ??.
  rewrite Z.lor_spec.
  rewrite !Z.land_spec.
  rewrite Z.shiftr_spec; [| lia..].
  rewrite Z.shiftl_spec; [| lia..].
  rewrite Z.land_spec.
  rewrite <- (bv_wrap_bv_unsigned _ _).
  destruct (Z_le_dec 0 (_n_ - Z.of_N p))%Z eqn: leg.
  - rewrite Z.shiftr_spec; [| lia..].
    assert (Heq: (_n_ - Z.of_N p + Z.of_N o = _n_ + Z.of_N i)%Z).
    {
      lia.
    }
    rewrite Heq.
    rewrite orb_comm.
    rewrite Z.ones_spec_high; [| lia..].
    rewrite ?andb_false_r.
    rewrite ?orb_false_l.
    destruct (Z_lt_dec _n_ (Z.of_N (p + q))).
    + rewrite Z.ones_spec_low; [| lia..].
      rewrite Z.ones_spec_low; [| lia..].
      reflexivity.
    + rewrite Z.ones_spec_high; [| lia..].
      rewrite Z.ones_spec_high; [| lia..].
      reflexivity.
  - rewrite Z.testbit_neg_r; [| lia..].
    rewrite ?orb_false_l.
    rewrite !Z.ones_spec; [| lia..].
    rewrite bool_decide_eq_true_2; [| lia..].
    rewrite bool_decide_eq_true_2; [| lia..].
    reflexivity.
Qed.


