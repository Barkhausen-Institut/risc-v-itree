(** * Encode/Decode Correctness Instance for StdppBV

    This file assembles the correctness proofs from all extension-specific
    files and defines the Instance proving that StdppBV satisfies the
    rv_encdec_correct specification.
*)

Require Import RiscVITree.arch.RV32I.
Require Import RiscVITree.arch.RV64I.
Require Import RiscVITree.instruction.
Require Import RiscVITree.rv_encdec.decoder.
Require Import RiscVITree.rv_encdec.encoder.
Require Import RiscVITree.rv_encdec.facts.
Require Import RiscVITree.data.stdpp_impl.
Require Import RiscVITree.data.bitvector_tactics.
Require Import RiscVITree.extensions.I.base_insts.
Require Import RiscVITree.extensions.M.base_insts.
Require Import RiscVITree.extensions.A.base_insts.
Require Import RiscVITree.extensions.Zicsr.base_insts.
Require Import RiscVITree.rv_encdec.opcodes.

(** Import all extension-specific proofs *)
Require Export RiscVITree.rv_encdec.stdpp_facts_common.
Require Import RiscVITree.rv_encdec.stdpp_facts_I.
Require Import RiscVITree.rv_encdec.stdpp_facts_M.
Require Import RiscVITree.rv_encdec.stdpp_facts_A.
Require Import RiscVITree.rv_encdec.stdpp_facts_Zicsr.
Require Import RiscVITree.rv_encdec.stdpp_facts_F.

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.NArith.
Require stdpp.bitvector.definitions.
From stdpp Require Import definitions.
Require Import stdpp.fin.

Local Open Scope Z_scope.
Local Open Scope nat_scope.

Instance stdpp_correct: rv_encdec_correct StdppBV.
Proof.
  apply Build_rv_encdec_correct.
  - (* correct32 *)
    intros i H; destruct i;
      unfold valid_instr in H; simpl in H.
    + (* ITYPE *) apply decode_encode_itype_correct; lia.
    + (* RTYPE *) apply decode_encode_rtype_correct; lia.
    + (* BTYPE *) apply decode_encode_btype_correct;
                    [lia.. | repeat apply proj2 in H; assumption].
    + (* UTYPE *) apply decode_encode_utype_correct; lia.
    + (* SHIFTIOP *) apply decode_encode_shiftiop_correct;
                       [lia.. | repeat apply proj2 in H; assumption].
    + (* ADDIWOP *) destruct H as [_ []].
    + (* RTYPEW *) destruct H as [_ []].
    + (* JALTYPE *) apply decode_encode_jtype_correct;
                      [lia.. | repeat apply proj2 in H; assumption].
    + (* JALRTYPE *) apply decode_encode_jalr_correct; lia.
    + (* LOAD *)  apply decode_encode_load_correct;
                    [lia.. | repeat apply proj2 in H; assumption].
    + (* STORE *) apply decode_encode_store_correct;
        [lia.. |
         do 3 (apply proj2 in H); apply (proj1 H) |
         do 4 (apply proj2 in H); assumption].
    + (* MTYPE *) apply decode_encode_mtype_correct; lia.
    + (* MTYPEW *) destruct H as [_ []].
    + (* ATYPE *)
      apply decode_encode_atype_correct;
        [lia.. |
         do 3 (apply proj2 in H);
         destruct width; try simpl; apply proj2 in H; done].
    + (* CSRTYPE *) apply decode_encode_csrtype_correct; lia.
    + (* CSRITYPE *) apply decode_encode_csritype_correct; lia.
    + (* MRET *) apply decode_encode_mret_correct.
    + (* FENCE *) apply decode_encode_fence_correct.
    (* F extension *)
    + (* FLOAD *)  apply decode_encode_fload_correct; lia.
    + (* FSTORE *) apply decode_encode_fstore_correct;
        [lia.. | do 3 (apply proj2 in H); assumption].
    + (* FARITH *) apply decode_encode_farith_correct; lia.
    + (* FSQRT *) apply decode_encode_fsqrt_correct; lia.
    + (* FFMA *) apply decode_encode_ffma_correct; lia.
    + (* FSGNJ *) apply decode_encode_fsgnj_correct; lia.
    + (* FMINMAX *) apply decode_encode_fminmax_correct; lia.
    + (* FCMP *) apply decode_encode_fcmp_correct; lia.
    + (* FCVT_F2I *) apply decode_encode_fcvt_f2i_correct; lia.
    + (* FCVT_I2F *) apply decode_encode_fcvt_i2f_correct; lia.
    + (* FMV_X_W *) apply decode_encode_fmv_x_w_correct; lia.
    + (* FMV_W_X *) apply decode_encode_fmv_w_x_correct; lia.
    + (* FCLASS *) apply decode_encode_fclass_correct; lia.
    + (* FCVT_F2I64 *) destruct H as [_ []].
    + (* FCVT_I642F *) destruct H as [_ []].
    + (* ILLEGAL *) destruct H as [_ []].
  - (* correct64 *)
    intros i H; destruct i;
      unfold valid_instr64 in H; simpl in H.
    + (* ITYPE *) destruct H as [_ []].
    + (* RTYPE *) destruct H as [_ []].
    + (* BTYPE *) destruct H as [_ []].
    + (* UTYPE *) destruct H as [_ []].
    + (* SHIFTIOP *) destruct H as [_ []].
    + (* ADDIWOP *) apply decode_encode_addiwop_correct; lia.
    + (* RTYPEW *) apply decode_encode_rtypew_correct; lia.
    + (* JALTYPE *) destruct H as [_ []].
    + (* JALRTYPE *) apply decode_encode_jalr64_correct; lia.
    + (* Load *) apply decode_encode_load64_correct;
                   [lia.. | do 3 (apply proj2 in H); assumption].
    + (* Store *) apply decode_encode_store64_correct;
                    [lia.. |
                     do 3 (apply proj2 in H); apply (proj1 H) |
                     do 4 (apply proj2 in H); done].
    + (* MTYPE *) apply decode_encode_mtype64_correct; lia.
    + (* MTYPEW *) apply decode_encode_mtypew_correct; lia.
    + (* ATYPE *) apply decode_encode_atype64_correct;
      [lia.. | destruct width; try simpl; do 4 (apply proj2 in H); done].
    + (* CSRTYPE *) apply decode_encode_csrtype64_correct; lia.
    + (* CSRITYPE *) apply decode_encode_csritype64_correct; lia.
    + (* MRET *) apply decode_encode_mret64_correct.
    + (* FENCE *) apply decode_encode_fence64_correct.
    (* F extension *)
    + (* FLOAD *) apply decode_encode_fload64_correct; lia.
    + (* FSTORE *) apply decode_encode_fstore64_correct;
        [lia.. | do 3 (apply proj2 in H); assumption].
    + (* FARITH *) apply decode_encode_farith64_correct; lia.
    + (* FSQRT *) apply decode_encode_fsqrt64_correct; lia.
    + (* FFMA *) apply decode_encode_ffma64_correct; lia.
    + (* FSGNJ *) apply decode_encode_fsgnj64_correct; lia.
    + (* FMINMAX *) apply decode_encode_fminmax64_correct; lia.
    + (* FCMP *) apply decode_encode_fcmp64_correct; lia.
    + (* FCVT_F2I *) apply decode_encode_fcvt_f2i64_correct; lia.
    + (* FCVT_I2F *) apply decode_encode_fcvt_i2f64_correct; lia.
    + (* FMV_X_W *) apply decode_encode_fmv_x_w64_correct; lia.
    + (* FMV_W_X *) apply decode_encode_fmv_w_x64_correct; lia.
    + (* FCLASS *) apply decode_encode_fclass64_correct; lia.
    + (* FCVT_F2I64 *) apply decode_encode_fcvt_f2i64_instr_correct; lia.
    + (* FCVT_I642F *) apply decode_encode_fcvt_i642f_correct; lia.
    + (* ILLEGAL *) destruct H as [_ []].
Qed.
