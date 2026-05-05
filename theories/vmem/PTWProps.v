(* ******************************************************************* *)
(*                                                                     *)
(*   PTWProps.v                                                        *)
(*   Correctness properties for pt_walk (Page Table Walk)             *)
(*   Lemmas proving the correctness of the page table walk algorithm  *)
(*                                                                     *)
(* ******************************************************************* *)

From ITree Require Import ITree Eq.
From RiscVITree.vmem Require Import VMConfig PTE PageTableWalk Address PTEAccess SATP.
From RiscVITree Require Import data events.
From stdpp Require Import prelude.

(* ================================================================== *)
(** * Error Case Lemmas *)
(** Lemmas proving when pt_walk returns specific errors *)
(* ================================================================== *)

(** If read_pte fails, pt_walk returns PTW_Access_Fault *)
Lemma ptw_read_failure `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
  forall (level : nat) (vpn : VPN) (base_ppn : PPN) (access : AccessType)
         (priv : Privilege) (mxr sum : bool) (plat_enable : bool),
    let level_N := N.of_nat level in
    let vpn_i := extract_vpn_level vpn level_N in
    let pte_addr := compute_pte_address base_ppn vpn_i in
    read_pte pte_addr ≈ Ret None ->
    pt_walk level vpn base_ppn access priv mxr sum plat_enable ≈ Ret (inr PTW_Access_Fault).
Proof.
  intros level vpn base_ppn access priv mxr sum plat_enable.
  intros level_N vpn_i pte_addr Hread.
  (* pt_walk is a Fixpoint on level; destruct to allow reduction *)
  unfold pte_addr in Hread.
  unfold vpn_i in Hread.
  unfold level_N in Hread.
  destruct level as [| level']; cbn[pt_walk].
  - rewrite Hread.
    rewrite bind_ret_l.
    reflexivity.
  - rewrite Hread.
    rewrite bind_ret_l.
    reflexivity.
Qed.


(** If PTE is invalid, pt_walk returns PTW_Invalid_PTE *)
Lemma ptw_invalid_pte `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
    forall (level : nat) (vpn : VPN) (base_ppn : PPN) (access : AccessType)
      (priv : Privilege) (mxr sum : bool) (plat_enable : bool) (pte : @PTE _ mode HC),
    let level_N := N.of_nat level in
    let vpn_i := extract_vpn_level vpn level_N in
    let pte_addr := compute_pte_address base_ppn vpn_i in
    read_pte pte_addr ≈ Ret (Some pte) ->
    pte_is_valid pte = false ->
    pt_walk level vpn base_ppn access priv mxr sum plat_enable ≈ Ret (inr PTW_Invalid_PTE).
Proof.
  intros level vpn base_ppn access priv mxr sum plat_enable pte.
  intros level_N vpn_i pte_addr Hread Hvalid.
  unfold pte_addr, vpn_i, level_N in Hread.
  destruct level as [| level']; cbn [pt_walk];
    (* bind (read_pte ...) k ≈ ... *)
    rewrite Hread; rewrite bind_ret_l;
    (* match Some pte => if negb (pte_is_valid pte) then ... *)
    simpl;
    (* rewrite pte_is_valid pte to false, negb false = true *)
    rewrite Hvalid; simpl; reflexivity.
Qed.

(** If permission check fails, pt_walk returns PTW_Permission_Fault *)
Lemma ptw_permission_failure `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
    forall (level : nat) (vpn : VPN) (base_ppn : PPN) (access : AccessType)
      (priv : Privilege) (mxr sum : bool) (plat_enable : bool) (pte : @PTE _ mode HC),
    let level_N := N.of_nat level in
    let vpn_i := extract_vpn_level vpn level_N in
    let pte_addr := compute_pte_address base_ppn vpn_i in
    read_pte pte_addr ≈ Ret (Some pte) ->
    pte_is_valid pte = true ->
    pte_is_leaf pte = true ->
    check_permissions pte access priv mxr sum = false ->
    pt_walk level vpn base_ppn access priv mxr sum plat_enable ≈ Ret (inr PTW_Permission_Fault).
Proof.
  intros level vpn base_ppn access priv mxr sum plat_enable pte.
  intros level_N vpn_i pte_addr Hread Hvalid Hleaf Hperm.
  unfold pte_addr, vpn_i, level_N in Hread.
  destruct level as [| level']; cbn [pt_walk];
    rewrite Hread; rewrite bind_ret_l; simpl;
    rewrite Hvalid; simpl;
    rewrite Hleaf; simpl;
    rewrite Hperm; simpl; reflexivity.
Qed.

(** If superpage is misaligned, pt_walk returns PTW_Misaligned *)
Lemma ptw_misaligned_superpage `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
    forall (level : nat) (vpn : VPN) (base_ppn : PPN) (access : AccessType)
      (priv : Privilege) (mxr sum : bool) (plat_enable : bool) (pte : @PTE _ mode HC),
    let level_N := N.of_nat level in
    let vpn_i := extract_vpn_level vpn level_N in
    let pte_addr := compute_pte_address base_ppn vpn_i in
    read_pte pte_addr ≈ Ret (Some pte) ->
    pte_is_valid pte = true ->
    pte_is_leaf pte = true ->
    check_permissions pte access priv mxr sum = true ->
    ppn_is_superpage_aligned (extract_ppn pte) level_N = false ->
    pt_walk level vpn base_ppn access priv mxr sum plat_enable ≈ Ret (inr PTW_Misaligned).
Proof.
  intros level vpn base_ppn access priv mxr sum plat_enable pte.
  intros level_N vpn_i pte_addr Hread Hvalid Hleaf Hperm Halign.
  unfold pte_addr, vpn_i, level_N in Hread.
  unfold level_N in Halign.
  destruct level as [| level']; cbn [pt_walk];
    rewrite Hread; rewrite bind_ret_l;
    (* Use cbv beta iota zeta to reduce match/beta without unfolding definitions *)
    cbv beta iota zeta;
    (* Now rewrite all boolean hypotheses at once *)
    rewrite Hvalid, Hleaf, Hperm, Halign;
    simpl; reflexivity.
Qed.

(** If A/D bit update needed but platform disabled, pt_walk returns PTW_PTE_Update *)
Lemma ptw_pte_update_disabled `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
    forall (level : nat) (vpn : VPN) (base_ppn : PPN) (access : AccessType)
      (priv : Privilege) (mxr sum : bool) (pte : @PTE _ mode HC) (pte' : @PTE _ mode HC),
    let level_N := N.of_nat level in
    let vpn_i := extract_vpn_level vpn level_N in
    let pte_addr := compute_pte_address base_ppn vpn_i in
    read_pte pte_addr ≈ Ret (Some pte) ->
    pte_is_valid pte = true ->
    pte_is_leaf pte = true ->
    check_permissions pte access priv mxr sum = true ->
    ppn_is_superpage_aligned (extract_ppn pte) level_N = true ->
    update_PTE_Bits pte access = Some pte' ->
    pt_walk level vpn base_ppn access priv mxr sum false ≈ Ret (inr PTW_PTE_Update).
Proof.
  intros level vpn base_ppn access priv mxr sum pte pte'.
  intros level_N vpn_i pte_addr Hread Hvalid Hleaf Hperm Halign Hupdate.
  unfold pte_addr, vpn_i, level_N in Hread.
  unfold level_N in Halign.
  destruct level as [| level']; cbn [pt_walk];
    rewrite Hread; rewrite bind_ret_l;
    cbv beta iota zeta;
    rewrite Hvalid, Hleaf, Hperm, Halign, Hupdate;
    simpl; reflexivity.
Qed.

(* ================================================================== *)
(** * Success Case Lemmas *)
(** Lemmas proving when pt_walk succeeds *)
(* ================================================================== *)

(** If all conditions are met and A/D bits don't need updating, pt_walk succeeds *)
Lemma ptw_success_no_update `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
    forall (level : nat) (vpn : VPN) (base_ppn : PPN) (access : AccessType)
      (priv : Privilege) (mxr sum : bool) (plat_enable : bool) (pte : @PTE _ mode HC),
    let level_N := N.of_nat level in
    let vpn_i := extract_vpn_level vpn level_N in
    let pte_addr := compute_pte_address base_ppn vpn_i in
    read_pte pte_addr ≈ Ret (Some pte) ->
    pte_is_valid pte = true ->
    pte_is_leaf pte = true ->
    check_permissions pte access priv mxr sum = true ->
    ppn_is_superpage_aligned (extract_ppn pte) level_N = true ->
    update_PTE_Bits pte access = None ->
    exists result,
      pt_walk level vpn base_ppn access priv mxr sum plat_enable ≈ Ret (inl (Some result)) /\
      ptw_pte result = pte /\
      ptw_level result = level_N /\
      ptw_pte_addr result = pte_addr.
Proof.
  intros level vpn base_ppn access priv mxr sum plat_enable pte.
  intros level_N vpn_i pte_addr Hread Hvalid Hleaf Hperm Halign Hupdate.
  (* subst let-bindings so they expand in both hypotheses and goal *)
  subst pte_addr vpn_i level_N.
  destruct level as [| level']; cbn [pt_walk].
    (* eexists first to strip the existential before rewriting *)
  - eexists; split;
    [ rewrite Hread; rewrite bind_ret_l;
      cbv beta iota zeta;
      rewrite Hvalid, Hleaf, Hperm, Halign, Hupdate;
      simpl; reflexivity
    | repeat split; reflexivity ].
  - eexists; split;
      [ rewrite Hread; rewrite bind_ret_l;
        cbv beta iota zeta;
        rewrite Hvalid, Hleaf, Hperm, Halign, Hupdate;
        simpl; reflexivity
      | repeat split; reflexivity ].
Qed.

(** If all conditions are met and A/D bits are updated successfully, pt_walk succeeds *)
Lemma ptw_success_with_update `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
    forall (level : nat) (vpn : VPN) (base_ppn : PPN) (access : AccessType)
      (priv : Privilege) (mxr sum : bool) (pte : @PTE _ mode HC) (pte' : @PTE _ mode HC),
    let level_N := N.of_nat level in
    let vpn_i := extract_vpn_level vpn level_N in
    let pte_addr := compute_pte_address base_ppn vpn_i in
    read_pte pte_addr ≈ Ret (Some pte) ->
    pte_is_valid pte = true ->
    pte_is_leaf pte = true ->
    check_permissions pte access priv mxr sum = true ->
    ppn_is_superpage_aligned (extract_ppn pte) level_N = true ->
    update_PTE_Bits pte access = Some pte' ->
    write_pte pte_addr pte' ≈ Ret (Some tt) ->
    exists result,
      pt_walk level vpn base_ppn access priv mxr sum true ≈ Ret (inl (Some result)) /\
      ptw_pte result = pte' /\
      ptw_level result = level_N /\
      ptw_pte_addr result = pte_addr.
Proof.
  intros level vpn base_ppn access priv mxr sum pte pte'.
  intros level_N vpn_i pte_addr Hread Hvalid Hleaf Hperm Halign Hupdate Hwrite.
  subst pte_addr vpn_i level_N.
  destruct level as [| level']; cbn [pt_walk].
  - eexists; split;
    [ rewrite Hread; rewrite bind_ret_l;
      cbv beta iota zeta;
      rewrite Hvalid, Hleaf, Hperm, Halign, Hupdate;
      simpl;
      rewrite Hwrite; rewrite bind_ret_l;
      simpl; reflexivity
    | repeat split; reflexivity ].
  - eexists; split;
    [ rewrite Hread; rewrite bind_ret_l;
      cbv beta iota zeta;
      rewrite Hvalid, Hleaf, Hperm, Halign, Hupdate;
      simpl;
      rewrite Hwrite; rewrite bind_ret_l;
      simpl; reflexivity
    | repeat split; reflexivity ].
Qed.

(* ================================================================== *)
(** * Recursive Case Lemmas *)
(** Lemmas about non-leaf PTEs that trigger recursion *)
(* ================================================================== *)

(** Non-leaf PTE at level 0 is invalid *)
Lemma ptw_nonleaf_at_level_zero `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
    forall (vpn : VPN) (base_ppn : PPN) (access : AccessType)
      (priv : Privilege) (mxr sum : bool) (plat_enable : bool) (pte : @PTE _ mode HC),
    let level_N := 0%N in
    let vpn_i := extract_vpn_level vpn level_N in
    let pte_addr := compute_pte_address base_ppn vpn_i in
    read_pte pte_addr ≈ Ret (Some pte) ->
    pte_is_valid pte = true ->
    pte_is_leaf pte = false ->
    pt_walk 0 vpn base_ppn access priv mxr sum plat_enable ≈ Ret (inr PTW_Invalid_PTE).
Proof.
  intros vpn base_ppn access priv mxr sum plat_enable pte.
  intros level_N vpn_i pte_addr Hread Hvalid Hleaf.
  unfold pte_addr, vpn_i, level_N in Hread.
  (* level is already 0, so cbn directly unfolds pt_walk *)
  cbn [pt_walk].
  rewrite Hread; rewrite bind_ret_l.
  cbv beta iota zeta.
  rewrite Hvalid, Hleaf.
  simpl; reflexivity.
Qed.

(** Non-leaf PTE at higher levels recurses *)
Lemma ptw_nonleaf_recurses `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
    forall (level : nat) (vpn : VPN) (base_ppn : PPN) (access : AccessType)
      (priv : Privilege) (mxr sum : bool) (plat_enable : bool) (pte : @PTE _ mode HC),
    level > 0 ->
    let level_N := N.of_nat level in
    let vpn_i := extract_vpn_level vpn level_N in
    let pte_addr := compute_pte_address base_ppn vpn_i in
    read_pte pte_addr ≈ Ret (Some pte) ->
    pte_is_valid pte = true ->
    pte_is_leaf pte = false ->
    exists next_ppn,
      next_ppn = extract_ppn pte /\
      pt_walk level vpn base_ppn access priv mxr sum plat_enable ≈
      pt_walk (level - 1) vpn next_ppn access priv mxr sum plat_enable.
Proof.
  intros level vpn base_ppn access priv mxr sum plat_enable pte Hlevel.
  intros level_N vpn_i pte_addr Hread Hvalid Hleaf.
  unfold pte_addr, vpn_i, level_N in Hread.
  destruct level as [| level'].
  - (* level = 0 contradicts Hlevel *)
    lia.
  - (* level = S level' *)
    exists (extract_ppn pte). split; [reflexivity |].
    cbn [pt_walk].
    rewrite Hread; rewrite bind_ret_l.
    cbv beta iota zeta.
    rewrite Hvalid, Hleaf.
    simpl.
    rewrite Nat.sub_0_r.
    reflexivity.
Qed.

(* ================================================================== *)
(** * Determinism and Well-formedness *)
(* ================================================================== *)

(** pt_walk is deterministic: same inputs produce equivalent outputs *)
Lemma ptw_deterministic `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
    forall (level : nat) (vpn : VPN) (base_ppn : PPN) (access : AccessType)
      (priv : Privilege) (mxr sum : bool) (plat_enable : bool),
    pt_walk level vpn base_ppn access priv mxr sum plat_enable ≈
    pt_walk level vpn base_ppn access priv mxr sum plat_enable.
Proof.
  intros. reflexivity.
Qed.

