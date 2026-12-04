From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Intop.
From S3K.ExecSem Require Import util config cap proc sched kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Abs WordRel FsTactics.
From S3K.Verif Require Import ProcAbs KernelInv Config.
From S3K.Verif.Vessel Require Import Ops Vessel Abs Dabs FProc FCap FTsl FsS3K.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Functional step: time slice operations, with [fs_run]

The operations of [FTsl.v], same statements, proved by [fs_run]. *)

Section Tsl.

Context (k : kstate_A) (ob oa : nat).
Hypothesis Hinv : kinv_A k.
Hypothesis Hob : id_of ob = Some oa.

Theorem tsl_delete_A' i :
  op_A k (Tsl_delete_G ops_A k ob i) (Some (exec_tsl_delete (dabs k) oa i)).
Proof. unfold Tsl_delete_G, exec_tsl_delete. fs_run. Qed.

Theorem tsl_transfer_A' i tb ta :
  id_of tb = Some ta ->
  op_A k (Tsl_transfer_G ops_A k ob i tb) (Some (exec_tsl_transfer (dabs k) oa i ta)).
Proof. intros Htb. unfold Tsl_transfer_G, exec_tsl_transfer. fs_run. Qed.

Theorem tsl_derive_A' i cs ts :
  op_A k (Tsl_derive_G ops_A k ob i cs ts) (exec_tsl_derive (dabs k) oa i cs ts).
Proof. unfold Tsl_derive_G, Tsl_not_derivable_G, exec_tsl_derive. fs_run. Qed.

Theorem tsl_revoke_A' i :
  op_A k (Tsl_revoke_G ops_A k ob i) (exec_tsl_revoke (dabs k) oa i).
Proof. unfold Tsl_revoke_G, Tsl_revoke_once_G, exec_tsl_revoke. fs_run. Qed.

End Tsl.
