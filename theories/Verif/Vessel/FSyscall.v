From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Intop.
From S3K.ExecSem Require Import util config cap proc kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Abs WordRel.
From S3K.Verif Require Import ProcAbs KernelInv Config.
From S3K.Verif.Vessel Require Import Ops Vessel Abs Dabs FProc FCap FMon FTsl FMem.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Functional step: the arms of the syscall dispatch, part 1

The arms of [Syscall_dispatch_G] at the decoded instance against the
sub-handlers [exec_syscall_*], as in [SyscallSpec.v]. The arguments are the
registers of the caller: words, read as numbers by the dispatch ([w2n]). *)

(** ** The result of an arm

As [SyscallSpec.sys_finish]: the epilogue of the handler on the abstraction of
the state reached by the arm. The caller [ob] (one-based) is the process [p];
it is released when the arm selected another process. *)
Definition sys_finish_A (ob p : nat) (k' : kstate_A) : option (kernel_t * option nat * bool) :=
  match (if decide (k'.(ka_active) = ob) then Some (dabs k') else exec_release (dabs k') p) with
  | None => None
  | Some ks =>
      exec_syscall_retl ks p (id_of k'.(ka_active)) k'.(ka_reload) (<[ reg_a0 := k'.(ka_err) ]>)
  end.

Definition sys_op_A (ob p : nat) (m : option kstate_A) (a : option (kernel_t * option nat * bool)) : Prop :=
  exists k', m = Some k' /\ a = sys_finish_A ob p k' /\ repr_A k'.

Lemma ka_active_set_active k n : ka_active (k <| ka_active := n |>) = n. Proof. by destruct k. Qed.
Lemma ka_active_set_reload k b : ka_active (k <| ka_reload := b |>) = ka_active k. Proof. by destruct k. Qed.
Lemma ka_reload_set_active k n : ka_reload (k <| ka_active := n |>) = ka_reload k. Proof. by destruct k. Qed.
Lemma ka_reload_set_reload k b : ka_reload (k <| ka_reload := b |>) = b. Proof. by destruct k. Qed.

Lemma w2n_small w : (Z.of_nat (w2n w) < Int64.modulus)%Z.
Proof. apply (R_n64_lt_modulus w). reflexivity. Qed.

(** ** The arms

For a syscall made by the process [p], with identifier [ob], in a state of the
invariant, where the handler has reset [reload]. *)

Section Arms.

Context (k : kstate_A) (ob p : nat).
Hypothesis Hinv : kinv_A k.
Hypothesis Hob : id_of ob = Some p.
Hypothesis Hact : k.(ka_active) = ob.
Hypothesis Hrel : k.(ka_reload) = false.

Local Lemma Hrepr : repr_A k.
Proof. apply Hinv. Qed.

(** An arm that keeps the caller running: the epilogue is [exec_syscall_ret1]. *)
Lemma sys_finish_same_A k' b :
  k'.(ka_active) = ob -> k'.(ka_reload) = b ->
  sys_finish_A ob p k' = exec_syscall_ret1 (dabs k') p b k'.(ka_err).
Proof. intros Ha Hb. unfold sys_finish_A. rewrite decide_True by done. rewrite Ha, Hob, Hb. reflexivity. Qed.

Lemma sys_op_of_op_A m a : op_A k m a -> sys_op_A ob p m (exec_syscall_finish p a).
Proof.
  intros (k' & -> & -> & Hr & Ha & Hl). exists k'. split_and!; [done | | done].
  rewrite (sys_finish_same_A k' false) by congruence. reflexivity.
Qed.

(** An arm that only sets the error code. *)
Lemma sys_err_A e : sys_op_A ob p (Some (k <| ka_err := e |>)) (exec_syscall_ret1 (dabs k) p false e).
Proof.
  exists (k <| ka_err := e |>). split_and!; [done | | by apply repr_A_set_err, Hrepr].
  rewrite (sys_finish_same_A _ false).
  - by rewrite dabs_set_err, ka_err_set_err.
  - by rewrite ka_active_set_err.
  - by rewrite ka_reload_set_err.
Qed.

(** *** Calls that do not branch on the arguments *)

Theorem syscall_pid_get_A :
  sys_op_A ob p (Some (Syscall_pid_get_G ops_A k ob)) (exec_syscall_pid_get (dabs k) p).
Proof.
  unfold Syscall_pid_get_G, exec_syscall_pid_get, err_success. cbn [ops_A ks_set_err n2e].
  destruct (proj1 (id_of_Some _ _) Hob) as [Hnz Hp]. replace (S p) with ob by lia.
  apply sys_err_A.
Qed.

Theorem syscall_sync_A :
  sys_op_A ob p (Some (Syscall_sync_G ops_A k)) (exec_syscall_sync (dabs k) p).
Proof.
  unfold Syscall_sync_G. cbn [ops_A ks_set_err ks_set_reload e_lit].
  eexists. split_and!; [reflexivity | | by apply repr_A_set_err, repr_A_set_reload, Hrepr].
  rewrite (sys_finish_same_A _ true).
  - rewrite dabs_set_err, dabs_set_reload, ka_err_set_err. reflexivity.
  - by rewrite ka_active_set_err, ka_active_set_reload.
  - by rewrite ka_reload_set_err, ka_reload_set_reload.
Qed.

Theorem syscall_yield_A :
  sys_op_A ob p (Some (Syscall_yield_G ops_A k)) (exec_syscall_yield (dabs k) p).
Proof.
  unfold Syscall_yield_G, exec_syscall_yield, sys_finish_A. cbn [ops_A ks_set_err ks_set_active n_lit e_lit].
  rewrite lit_0. destruct (proj1 (id_of_Some _ _) Hob) as [Hnz _].
  eexists. split_and!; [reflexivity | | by apply repr_A_set_err, repr_A_set_active, Hrepr].
  unfold sys_finish_A. rewrite ka_active_set_err, ka_active_set_active, decide_False by lia.
  rewrite dabs_set_err, dabs_set_active, ka_reload_set_err, ka_reload_set_active, Hrel, ka_err_set_err.
  by destruct (exec_release (dabs k) p).
Qed.

(** *** Operations with a specification ([op_A]) *)

Theorem syscall_mon_delete_A i :
  sys_op_A ob p (Mon_delete_G ops_A k ob (w2n i)) (exec_syscall_mon_delete (dabs k) p i).
Proof. exact (sys_op_of_op_A _ _ (mon_delete_A k ob p Hinv Hob (w2n i))). Qed.

Theorem syscall_mon_derive_A i cs :
  sys_op_A ob p (Mon_derive_G ops_A k ob (w2n i) (w2n cs)) (exec_syscall_mon_derive (dabs k) p i cs).
Proof. exact (sys_op_of_op_A _ _ (mon_derive_A k ob p Hinv Hob (w2n i) (w2n cs) (w2n_small cs))). Qed.

Theorem syscall_mon_revoke_A i :
  sys_op_A ob p (Mon_revoke_G ops_A k ob (w2n i)) (exec_syscall_mon_revoke (dabs k) p i).
Proof. exact (sys_op_of_op_A _ _ (mon_revoke_A k ob p Hinv Hob (w2n i))). Qed.

Theorem syscall_tsl_delete_A i :
  sys_op_A ob p (Tsl_delete_G ops_A k ob (w2n i)) (exec_syscall_tsl_delete (dabs k) p i).
Proof. exact (sys_op_of_op_A _ _ (tsl_delete_A k ob p Hinv Hob (w2n i))). Qed.

Theorem syscall_tsl_derive_A i cs ts :
  sys_op_A ob p (Tsl_derive_G ops_A k ob (w2n i) (w2n cs) (w2n ts))
    (exec_syscall_tsl_derive (dabs k) p i cs ts).
Proof. exact (sys_op_of_op_A _ _ (tsl_derive_A k ob p Hinv Hob (w2n i) (w2n cs) (w2n ts))). Qed.

Theorem syscall_tsl_revoke_A i :
  sys_op_A ob p (Tsl_revoke_G ops_A k ob (w2n i)) (exec_syscall_tsl_revoke (dabs k) p i).
Proof. exact (sys_op_of_op_A _ _ (tsl_revoke_A k ob p Hinv Hob (w2n i))). Qed.

Theorem syscall_mem_delete_A i :
  sys_op_A ob p (Mem_delete_G ops_A k ob (w2n i)) (exec_syscall_mem_delete (dabs k) p i).
Proof. exact (sys_op_of_op_A _ _ (mem_delete_A k ob p Hinv Hob (w2n i))). Qed.

Theorem syscall_mem_revoke_A i :
  sys_op_A ob p (Mem_revoke_G ops_A k ob (w2n i)) (exec_syscall_mem_revoke (dabs k) p i).
Proof. exact (sys_op_of_op_A _ _ (mem_revoke_A k ob p Hinv Hob (w2n i))). Qed.

Theorem syscall_mon_suspend_A i b :
  sys_op_A ob p (Mon_suspend_G ops_A k ob (w2n i) (Int64.cmpu Integers.Cne b (Int64.repr 0)))
    (exec_syscall_mon_suspend (dabs k) p i b).
Proof.
  assert (E : forall d : Decision (b <> Int64.zero),
             @bool_decide _ d = Int64.cmpu Integers.Cne b (Int64.repr 0)).
  { intros d. rewrite cmpu_ne_eq, eq_dec_bool. change (Int64.repr 0) with Int64.zero.
    rewrite <- bool_decide_not. apply bool_decide_ext. done. }
  unfold exec_syscall_mon_suspend. rewrite E.
  exact (sys_op_of_op_A _ _ (mon_suspend_A k ob p Hinv Hob (w2n i) _)).
Qed.

(** *** Calls through a monitor capability

The arms that first read the process controlled by capability [i]
([Mon_get_pid_A]: its identifier, one-based). *)
Lemma sys_mon_target_A i (f : nat -> option kstate_A)
    (g : cap_t mon_t -> option (kernel_t * option nat * bool)) :
  (forall c, cap_owner_get (dtable_abs k.(ka_mon)) p i = Some c ->
     sys_op_A ob p (f (S c.(cdata).(mpid))) (g c)) ->
  sys_op_A ob p
    (let* t := Mon_get_pid_G ops_A k ob i in
     if n_eq ops_A t (n_lit ops_A 0) then ret (ks_set_err ops_A k (e_lit ops_A (-2))) else f t)
    (match cap_owner_get (kmon_tbl (dabs k)) p i with
     | None => exec_syscall_ret1 (dabs k) p false err_invalid_access
     | Some ci => g ci
     end).
Proof.
  intros Hf. rewrite (Mon_get_pid_A k ob p Hinv Hob i).
  change (kmon_tbl (dabs k)) with (dtable_abs k.(ka_mon)).
  cbn [Option.bind Option.ret ops_A n_eq n_lit ks_set_err e_lit]. rewrite lit_0.
  destruct (cap_owner_get (dtable_abs k.(ka_mon)) p i) as [c|] eqn:Hc.
  - rewrite bool_decide_eq_false_2 by lia. by apply Hf.
  - rewrite bool_decide_eq_true_2 by done. apply sys_err_A.
Qed.

Theorem syscall_mon_grant_A i j :
  sys_op_A ob p (Syscall_mon_grant_G ops_A k ob (w2n i) (w2n j))
    (exec_syscall_mon_grant (dabs k) p i j).
Proof.
  unfold Syscall_mon_grant_G, exec_syscall_mon_grant. apply sys_mon_target_A. intros c _.
  apply (sys_op_of_op_A _ (Some (exec_mon_transfer (dabs k) p (w2n j) c.(cdata).(mpid)))).
  apply mon_transfer_A; [exact Hinv | exact Hob | apply id_of_Some; lia].
Qed.

Theorem syscall_tsl_grant_A i j :
  sys_op_A ob p (Syscall_tsl_grant_G ops_A k ob (w2n i) (w2n j))
    (exec_syscall_tsl_grant (dabs k) p i j).
Proof.
  unfold Syscall_tsl_grant_G, exec_syscall_tsl_grant. apply sys_mon_target_A. intros c _.
  apply (sys_op_of_op_A _ (Some (exec_tsl_transfer (dabs k) p (w2n j) c.(cdata).(mpid)))).
  apply tsl_transfer_A; [exact Hinv | exact Hob | apply id_of_Some; lia].
Qed.

Theorem syscall_mem_grant_A i j :
  sys_op_A ob p (Syscall_mem_grant_G ops_A k ob (w2n i) (w2n j))
    (exec_syscall_mem_grant (dabs k) p i j).
Proof.
  unfold Syscall_mem_grant_G, exec_syscall_mem_grant. apply sys_mon_target_A. intros c _.
  apply sys_op_of_op_A, mem_transfer_A; [exact Hinv | exact Hob | apply id_of_Some; lia].
Qed.

End Arms.
