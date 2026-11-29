From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util cap.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Wp WpTactics Abs.
From S3K.Verif Require Import CapAbs.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Abstraction of time slice capabilities

As [wtsl_cap_abs] of HOL4: the hart and the slots are read as numbers. *)

#[export] Instance tsl_repr : CapRepr Types_tsl_t tsl_t := {|
  cr_owner := types_tsl_t_owner;
  cr_free := types_tsl_t_cfree;
  cr_size := types_tsl_t_csize;
  cr_data b := {| thart := w2n b.(types_tsl_t_hart);
                  tbase := w2n b.(types_tsl_t_base);
                  tsize := w2n b.(types_tsl_t_size);
                  tfree := w2n b.(types_tsl_t_free) |};
  cr_zero := mk_Types_tsl_t Int64.zero Int64.zero Int64.zero Int64.zero Int64.zero
               Int64.zero Int64.zero;
  cr_zero_owner := eq_refl;
  cr_zero_free := eq_refl;
  cr_zero_size := eq_refl;
|}.

Notation tsl_abs := (@cap_abs Types_tsl_t tsl_t tsl_repr).
Notation tsl_table_abs := (@cap_table_abs Types_tsl_t tsl_t tsl_repr).
Notation tsl_wf := (@cap_wf Types_tsl_t tsl_t tsl_repr Config_tsl_table_size).

(** ** The check of derive *)

(** The check of [Tsl_derive], as the condition of [exec_tsl_derive]. *)
Lemma Tsl_not_derivable_abs b csz sz :
  Tsl_not_derivable b csz sz =
  bool_decide (w2n csz = 0 \/ w2n b.(types_tsl_t_cfree) <= w2n csz \/ w2n sz = 0 \/
               w2n b.(types_tsl_t_free) < w2n sz).
Proof.
  unfold Tsl_not_derivable. rewrite cmpu_le_nat, cmpu_gt_nat, !eq_zero_nat.
  rewrite <- !bool_decide_or. apply bool_decide_ext. lia.
Qed.

(** Side conditions read the check as its condition. *)
#[export] Hint Rewrite Tsl_not_derivable_abs : wp_norm.
