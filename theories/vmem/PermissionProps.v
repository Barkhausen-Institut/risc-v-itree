(* ******************************************************************* *)
(*                                                                     *)
(*   PermissionProps.v                                                 *)
(*   Properties and lemmas for check_permissions function             *)
(*   Based on comprehensive permission check table                    *)
(*   Each lemma corresponds to one row in properties.md               *)
(*                                                                     *)
(* ******************************************************************* *)

From RiscVITree.vmem Require Import VMConfig PTE PageTableWalk.
From RiscVITree Require Import data events.
From stdpp Require Import prelude.

(* ================================================================== *)
(** * Priority 2: User Cannot Access Supervisor Pages *)
(** User mode cannot access pages with U=0 *)
(** Row 2: User | Any | U=0 | Any → Deny *)
(* ================================================================== *)

Lemma perm_priority2_user_no_supervisor `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
  forall (pte : @PTE _ mode HC) (access : AccessType) (mxr sum : bool),
    flag_U (extract_flags pte) = false ->
    check_permissions pte access User mxr sum = false.
Proof.
  intros pte access mxr sum Hu.
  unfold check_permissions.
  rewrite Hu.
  simpl.
  reflexivity.
Qed.

(* ================================================================== *)
(** * Priority 3: Supervisor Cannot Execute User Pages *)
(** Supervisor mode cannot execute user pages (security requirement) *)
(** Row 3: Supervisor | Execute | U=1 | Any → Deny *)
(* ================================================================== *)

Lemma perm_priority3_supervisor_no_execute_user `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
  forall (pte : @PTE _ mode HC) (mxr sum : bool),
    flag_U (extract_flags pte) = true ->
    check_permissions pte Execute Supervisor mxr sum = false.
Proof.
  intros pte mxr sum Hu.
  unfold check_permissions.
  rewrite Hu.
  simpl.
  rewrite andb_false_r.
  rewrite andb_false_l.
  reflexivity.
Qed.

(* ================================================================== *)
(** * Priority 4: Supervisor Needs SUM=1 for User Pages (Read/Write) *)
(** Supervisor mode needs SUM=1 to read/write user pages *)
(** Row 4: Supervisor | Read/Write | U=1 | SUM=0 → Deny *)
(* ================================================================== *)

Lemma perm_priority4_supervisor_user_needs_sum_read `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
  forall (pte : @PTE _ mode HC) (mxr : bool),
    flag_U (extract_flags pte) = true ->
    check_permissions pte Read Supervisor mxr false = false.
Proof.
  intros pte mxr Hu.
  unfold check_permissions.
  rewrite Hu.
  simpl.
  reflexivity.
Qed.

Lemma perm_priority4_supervisor_user_needs_sum_write `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
  forall (pte : @PTE _ mode HC) (mxr : bool),
    flag_U (extract_flags pte) = true ->
    check_permissions pte Write Supervisor mxr false = false.
Proof.
  intros pte mxr Hu.
  unfold check_permissions.
  rewrite Hu.
  simpl.
  reflexivity.
Qed.

(* ================================================================== *)
(** * Priority 5: Write Requires W=1 *)
(** Write access requires W flag to be set *)
(** Row 5: U/S | Write | W=0 | Any → Deny *)
(* ================================================================== *)

Lemma perm_priority5_write_needs_w_user `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
  forall (pte : @PTE _ mode HC) (mxr sum : bool),
    flag_U (extract_flags pte) = true ->  (* User page for User mode *)
    flag_W (extract_flags pte) = false ->
    check_permissions pte Write User mxr sum = false.
Proof.
  intros pte mxr sum Hu Hw.
  unfold check_permissions.
  rewrite Hu, Hw.
  simpl.
  reflexivity.
Qed.

Lemma perm_priority5_write_needs_w_supervisor `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
  forall (pte : @PTE _ mode HC) (mxr sum : bool),
    flag_U (extract_flags pte) = false ->  (* Supervisor page *)
    flag_W (extract_flags pte) = false ->
    check_permissions pte Write Supervisor mxr sum = false.
Proof.
  intros pte mxr sum Hu Hw.
  unfold check_permissions.
  rewrite Hu, Hw.
  simpl.
  reflexivity.
Qed.

(* ================================================================== *)
(** * Priority 6: Execute Requires X=1 *)
(** Execute access requires X flag to be set *)
(** Row 6: U/S | Execute | X=0 | Any → Deny *)
(* ================================================================== *)

Lemma perm_priority6_execute_needs_x_user `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
  forall (pte : @PTE _ mode HC) (mxr sum : bool),
    flag_X (extract_flags pte) = false ->
    check_permissions pte Execute User mxr sum = false.
Proof.
  intros pte mxr sum Hx.
  unfold check_permissions.
  rewrite Hx.
  rewrite andb_false_r.
  reflexivity.
Qed.

(* ================================================================== *)
(** * Priority 7: MXR Allows Reading Executable Pages *)
(** MXR=1 allows reading execute-only pages (R=0, X=1) *)
(** Row 7: U/S | Read | R=0, X=1 | MXR=1 → Allow *)
(* ================================================================== *)

Lemma perm_priority7_mxr_read_executable_user `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
  forall (pte : @PTE _ mode HC) (sum : bool),
    flag_R (extract_flags pte) = false ->
    flag_X (extract_flags pte) = true ->
    flag_U (extract_flags pte) = true ->  (* User page for User mode *)
    check_permissions pte Read User true sum = true.
Proof.
  intros pte sum Hr Hx Hu.
  unfold check_permissions.
  rewrite Hr, Hx, Hu.
  simpl.
  reflexivity.
Qed.

Lemma perm_priority7_mxr_read_executable_supervisor `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
  forall (pte : @PTE _ mode HC) (sum : bool),
    flag_R (extract_flags pte) = false ->
    flag_X (extract_flags pte) = true ->
    flag_U (extract_flags pte) = false ->  (* Supervisor page *)
    check_permissions pte Read Supervisor true sum = true.
Proof.
  intros pte sum Hr Hx Hu.
  unfold check_permissions.
  rewrite Hr, Hx, Hu.
  simpl.
  reflexivity.
Qed.

(* ================================================================== *)
(** * Priority 8: Read Requires R=1 (Without MXR Override) *)
(** Read requires R=1 when MXR doesn't apply *)
(** Row 8: U/S | Read | R=0 | Any (but MXR doesn't help) → Deny *)
(* ================================================================== *)

(* Case 1: R=0, X=0, any MXR - read fails *)
Lemma perm_priority8_read_needs_r_no_x_user `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
  forall (pte : @PTE _ mode HC) (mxr sum : bool),
    flag_R (extract_flags pte) = false ->
    flag_X (extract_flags pte) = false ->
    flag_U (extract_flags pte) = true ->  (* User page for User mode *)
    check_permissions pte Read User mxr sum = false.
Proof.
  intros pte mxr sum Hr Hx Hu.
  unfold check_permissions.
  rewrite Hr, Hx, Hu.
  simpl.
  destruct mxr; reflexivity.
Qed.

Lemma perm_priority8_read_needs_r_no_x_supervisor `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
  forall (pte : @PTE _ mode HC) (mxr sum : bool),
    flag_R (extract_flags pte) = false ->
    flag_X (extract_flags pte) = false ->
    flag_U (extract_flags pte) = false ->  (* Supervisor page *)
    check_permissions pte Read Supervisor mxr sum = false.
Proof.
  intros pte mxr sum Hr Hx Hu.
  unfold check_permissions.
  rewrite Hr, Hx, Hu.
  simpl.
  destruct mxr; reflexivity.
Qed.

(* Case 2: R=0, X=1, MXR=0 - read fails *)
Lemma perm_priority8_read_needs_r_mxr0_user `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
  forall (pte : @PTE _ mode HC) (sum : bool),
    flag_R (extract_flags pte) = false ->
    flag_X (extract_flags pte) = true ->
    flag_U (extract_flags pte) = true ->  (* User page for User mode *)
    check_permissions pte Read User false sum = false.
Proof.
  intros pte sum Hr Hx Hu.
  unfold check_permissions.
  rewrite Hr, Hx, Hu.
  simpl.
  reflexivity.
Qed.

Lemma perm_priority8_read_needs_r_mxr0_supervisor `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
  forall (pte : @PTE _ mode HC) (sum : bool),
    flag_R (extract_flags pte) = false ->
    flag_X (extract_flags pte) = true ->
    flag_U (extract_flags pte) = false ->  (* Supervisor page *)
    check_permissions pte Read Supervisor false sum = false.
Proof.
  intros pte sum Hr Hx Hu.
  unfold check_permissions.
  rewrite Hr, Hx, Hu.
  simpl.
  reflexivity.
Qed.

(* ================================================================== *)
(** * Priority 9: Valid Access Allowed *)
(** Examples of valid accesses that should succeed *)
(** Row 9: U/S | Valid access | Valid flags | Valid config → Allow *)
(* ================================================================== *)

(* Example: User reading user-readable page *)
Lemma perm_priority9_user_read_valid `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
  forall (pte : @PTE _ mode HC) (mxr sum : bool),
    flag_U (extract_flags pte) = true ->
    flag_R (extract_flags pte) = true ->
    check_permissions pte Read User mxr sum = true.
Proof.
  intros pte mxr sum Hu Hr.
  unfold check_permissions.
  rewrite Hu, Hr.
  simpl.
  reflexivity.
Qed.

(* Example: Supervisor writing supervisor-writable page *)
Lemma perm_priority9_supervisor_write_valid `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
  forall (pte : @PTE _ mode HC) (mxr sum : bool),
    flag_U (extract_flags pte) = false ->
    flag_W (extract_flags pte) = true ->
    check_permissions pte Write Supervisor mxr sum = true.
Proof.
  intros pte mxr sum Hu Hw.
  unfold check_permissions.
  rewrite Hu, Hw.
  simpl.
  reflexivity.
Qed.

(* Example: User executing user-executable page *)
Lemma perm_priority9_user_execute_valid `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
  forall (pte : @PTE _ mode HC) (mxr sum : bool),
    flag_U (extract_flags pte) = true ->
    flag_X (extract_flags pte) = true ->
    check_permissions pte Execute User mxr sum = true.
Proof.
  intros pte mxr sum Hu Hx.
  unfold check_permissions.
  rewrite Hu, Hx.
  simpl.
  reflexivity.
Qed.

(* Example: Supervisor reading user-readable page with SUM=1 *)
Lemma perm_priority9_supervisor_read_user_with_sum `{BitVec} {mode : vm_mode} `{HC: VMConfig mode} :
  forall (pte : @PTE _ mode HC) (mxr : bool),
    flag_U (extract_flags pte) = true ->
    flag_R (extract_flags pte) = true ->
    check_permissions pte Read Supervisor mxr true = true.
Proof.
  intros pte mxr Hu Hr.
  unfold check_permissions.
  rewrite Hu, Hr.
  simpl.
  reflexivity.
Qed.

