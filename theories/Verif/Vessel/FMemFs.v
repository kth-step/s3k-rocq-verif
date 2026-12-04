From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Intop.
From S3K.ExecSem Require Import util config cap proc kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Abs WordRel FsTactics.
From S3K.Verif Require Import ProcAbs MemAbs KernelInv Config.
From S3K.Verif.Vessel Require Import Ops Vessel Abs Dabs FProc FCap FMem FsS3K.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Functional step: memory operations, with [fs_run]

The operations of [FMem.v], same statements, proved by [fs_run]. *)

Section Mem.

Context (k : kstate_A) (ob oa : nat).
Hypothesis Hinv : kinv_A k.
Hypothesis Hob : id_of ob = Some oa.

Theorem mem_delete_A' i :
  op_A k (Mem_delete_G ops_A k ob i) (exec_mem_delete (dabs k) oa i).
Proof. unfold Mem_delete_G, exec_mem_delete. fs_run. Qed.

Theorem mem_transfer_A' i tb ta :
  id_of tb = Some ta ->
  op_A k (Mem_transfer_G ops_A k ob i tb) (exec_mem_transfer (dabs k) oa i ta).
Proof. intros Htb. unfold Mem_transfer_G, exec_mem_transfer. fs_run. Qed.

Theorem mem_revoke_A' i :
  op_A k (Mem_revoke_G ops_A k ob i) (exec_mem_revoke (dabs k) oa i).
Proof. unfold Mem_revoke_G, Mem_revoke_once_G, exec_mem_revoke. fs_run. Qed.

Theorem mem_derive_A' i cs base size perm :
  (Z.of_nat base < Int64.modulus)%Z -> (Z.of_nat size < Int64.modulus)%Z ->
  Int64.and perm (Int64.repr 7) = perm ->
  op_A k (Mem_derive_G ops_A k ob i cs base size perm)
    (exec_mem_derive (dabs k) oa i cs base size (rwx_decode (int64_to_byte perm))).
Proof. intros Hb Hs Hp. unfold Mem_derive_G, exec_mem_derive. fs_run. Qed.

Theorem mem_pmp_set_A' i reg raw :
  reg <= PMP_CNT ->
  op_A k (Mem_pmp_set_G ops_A k ob i reg raw)
    (exec_mem_pmp_set (dabs k) oa i (slot_of reg) (pmpconf_unpack raw)).
Proof. intros Hreg. unfold Mem_pmp_set_G, exec_mem_pmp_set. fs_run. Qed.

End Mem.
