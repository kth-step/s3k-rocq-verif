From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Intop.
From S3K.ExecSem Require Import util config cap proc kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Abs WordRel FsTactics.
From S3K.Verif Require Import ProcAbs KernelInv Config.
From S3K.Verif.Vessel Require Import Ops Vessel Abs Dabs FProc FCap FMon FsS3K.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Functional step: monitor operations, with [fs_run]

The operations of [FMon.v], same statements, proved by [fs_run]. *)

Section Mon.

Context (k : kstate_A) (ob oa : nat).
Hypothesis Hinv : kinv_A k.
Hypothesis Hob : id_of ob = Some oa.

Theorem mon_delete_A' i :
  op_A k (Mon_delete_G ops_A k ob i) (Some (exec_mon_delete (dabs k) oa i)).
Proof. unfold Mon_delete_G, exec_mon_delete. fs_run. Qed.

Theorem mon_transfer_A' i tb ta :
  id_of tb = Some ta ->
  op_A k (Mon_transfer_G ops_A k ob i tb) (Some (exec_mon_transfer (dabs k) oa i ta)).
Proof. intros Htb. unfold Mon_transfer_G, exec_mon_transfer. fs_run. Qed.

Theorem mon_derive_A' i cs :
  (Z.of_nat cs < Int64.modulus)%Z ->
  op_A k (Mon_derive_G ops_A k ob i cs) (exec_mon_derive (dabs k) oa i cs).
Proof. intros Hcs. unfold Mon_derive_G, exec_mon_derive. fs_run. Qed.

Theorem mon_revoke_A' i :
  op_A k (Mon_revoke_G ops_A k ob i) (exec_mon_revoke (dabs k) oa i).
Proof. unfold Mon_revoke_G, Mon_revoke_once_G, exec_mon_revoke. fs_run. Qed.

Theorem mon_suspend_A' i b :
  op_A k (Mon_suspend_G ops_A k ob i b) (exec_mon_suspend (dabs k) oa i b).
Proof. unfold Mon_suspend_G, exec_mon_suspend. fs_run. Qed.

Theorem mon_reg_set_A' i reg v :
  reg < REG_CNT ->
  op_A k (Mon_reg_set_G ops_A k ob i reg v) (exec_mon_reg_set (dabs k) oa i reg v).
Proof. intros Hreg. unfold Mon_reg_set_G, exec_mon_reg_set. fs_run. Qed.

End Mon.
