From stdpp Require Import prelude propset.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Intop.
From S3K.ExecSem Require Import util config cap proc sched kernel.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Abs.
From S3K.Vessel.Lib Require Import WordRel.
From S3K.Verif Require Import ProcAbs KernelInv Config.
From S3K.Vessel.Proofs Require Import Ops Vessel Abs KernelAbs.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Functional step: common facts of the capability operations *)

(** ** The result of an operation

As [CapSpec.cap_op_spec], on decoded states: the operation succeeds, the
specification returns the abstraction of its result and the error code, the
representation invariant holds and the control fields are unchanged. *)
Definition op_A (k : kstate_A) (m : option kstate_A) (a : option (kernel_t * int64)) : Prop :=
  exists k', m = Some k' /\ a = Some (dabs k', k'.(ka_err)) /\ repr_A k' /\
             k'.(ka_active) = k.(ka_active) /\ k'.(ka_reload) = k.(ka_reload).

(** ** Constants *)

Lemma lit_0 : lit_n 0 = 0. Proof. reflexivity. Qed.
Lemma lit_1 : lit_n 1 = 1. Proof. reflexivity. Qed.
Lemma lit_32 : lit_n 32 = 32. Proof. reflexivity. Qed.

Lemma MON_TBL_SZ_32 : MON_TBL_SZ = 32. Proof. by rewrite MON_TBL_SZ_def. Qed.
Lemma TSL_TBL_SZ_32 : TSL_TBL_SZ = 32. Proof. by rewrite TSL_TBL_SZ_def. Qed.
Lemma MEM_TBL_SZ_32 : MEM_TBL_SZ = 32. Proof. by rewrite MEM_TBL_SZ_def. Qed.

Lemma id_of_Some n p : id_of n = Some p <-> n <> 0 /\ p = n - 1.
Proof. unfold id_of. case_decide; split; intros Hs; naive_solver lia. Qed.

Lemma id_of_inj a b p : id_of a = Some p -> id_of b = Some p <-> b = a.
Proof.
  intros Ha. rewrite id_of_Some in Ha |- *. lia.
Qed.

(** ** The decoded state under updates *)

Lemma ka_err_set_err k e : ka_err (k <| ka_err := e |>) = e. Proof. by destruct k. Qed.
Lemma ka_active_set_err k e : ka_active (k <| ka_err := e |>) = ka_active k. Proof. by destruct k. Qed.
Lemma ka_reload_set_err k e : ka_reload (k <| ka_err := e |>) = ka_reload k. Proof. by destruct k. Qed.
Lemma ka_mem_set_procs k t : ka_mem (k <| ka_procs := t |>) = ka_mem k. Proof. by destruct k. Qed.

Lemma dabs_set_mon k t : dabs (k <| ka_mon := t |>) = dabs k <| kmon_tbl := dtable_abs t |>.
Proof. by destruct k. Qed.
Lemma dabs_set_tsl k t : dabs (k <| ka_tsl := t |>) = dabs k <| ktsl_tbl := dtable_abs t |>.
Proof. by destruct k. Qed.
Lemma dabs_set_mem k t : dabs (k <| ka_mem := t |>) = dabs k <| kmem_tbl := dtable_abs t |>.
Proof. by destruct k. Qed.
Lemma dabs_set_sched k s : dabs (k <| ka_sched := s |>) = dabs k <| ksched := sched_abs_A s |>.
Proof. by destruct k. Qed.
Lemma dabs_set_procs k t : dabs (k <| ka_procs := t |>) = dabs k <| kptable := array_abs proc_abs t |>.
Proof. by destruct k. Qed.
Lemma dabs_set_err k e : dabs (k <| ka_err := e |>) = dabs k.
Proof. by destruct k. Qed.
Lemma dabs_set_active k n : dabs (k <| ka_active := n |>) = dabs k.
Proof. by destruct k. Qed.
Lemma dabs_set_reload k b : dabs (k <| ka_reload := b |>) = dabs k.
Proof. by destruct k. Qed.
Lemma dabs_set_timeout k n : dabs (k <| ka_timeout := n |>) = dabs k.
Proof. by destruct k. Qed.

Lemma repr_A_set_err k e : repr_A k -> repr_A (k <| ka_err := e |>).
Proof. by destruct 1. Qed.
Lemma repr_A_set_active k n : repr_A k -> repr_A (k <| ka_active := n |>).
Proof. by destruct 1. Qed.
Lemma repr_A_set_reload k b : repr_A k -> repr_A (k <| ka_reload := b |>).
Proof. by destruct 1. Qed.
Lemma repr_A_set_timeout k n : repr_A k -> repr_A (k <| ka_timeout := n |>).
Proof. by destruct 1. Qed.
Lemma repr_A_set_sched k s : repr_A k -> repr_A (k <| ka_sched := s |>).
Proof. by destruct 1. Qed.
Lemma repr_A_set_procs k t : procs_wf t -> repr_A k -> repr_A (k <| ka_procs := t |>).
Proof. intros ? []. by split. Qed.
Lemma repr_A_set_mon k t :
  dtable_repr t -> Forall mon_repr_A t -> repr_A k -> repr_A (k <| ka_mon := t |>).
Proof. intros ? ? []. by split. Qed.
Lemma repr_A_set_tsl k t : dtable_repr t -> repr_A k -> repr_A (k <| ka_tsl := t |>).
Proof. intros ? []. by split. Qed.
Lemma repr_A_set_mem k t :
  dtable_repr t -> Forall mem_repr_A t -> repr_A k -> repr_A (k <| ka_mem := t |>).
Proof. intros ? ? []. by split. Qed.

(** An operation that only sets the error code. *)
Lemma op_A_err k e : repr_A k -> op_A k (Some (k <| ka_err := e |>)) (Some (dabs k, e)).
Proof.
  intros Hr. eexists. split_and!; [reflexivity | by rewrite dabs_set_err | by apply repr_A_set_err | done | done].
Qed.

(** ** Tables *)

Section Tables.

Context {D A : Type} `{!DCap D A}.

Lemma aset_A_lookup (t : list D) i d d' :
  t !! i = Some d -> aset_A t i d' = Some (<[ i := d' ]> t).
Proof. intros Hd. unfold aset_A. rewrite decide_True; [done|]. by apply lookup_lt_Some in Hd. Qed.

Lemma dtable_repr_insert (t : list D) i d :
  dtable_repr t -> (dc_free d = 0 -> d = dc_zero) -> dtable_repr (<[ i := d ]> t).
Proof. intros Ht Hd. by apply Forall_insert. Qed.

(** The access check of an operation, as the vessels at the decoded instance
compute it. *)
Definition vaccess (t : list D) (ob i : nat) : option bool :=
  if bool_decide (i < lit_n 32) then
    Option.bind (t !! i) (fun b1 => Option.ret (bool_decide (dc_owner b1 = ob)))
  else Option.ret false.

Lemma vaccess_spec t ob oa i :
  dtable_wf 32 t -> id_of ob = Some oa ->
  match cap_owner_get (dtable_abs t) oa i with
  | None => vaccess t ob i = Some false
  | Some ci => vaccess t ob i = Some true /\
      exists d, t !! i = Some d /\ dc_free d <> 0 /\ dc_owner d = ob /\ dcap_abs d = Some ci
  end.
Proof.
  intros Hwf Hob. unfold cap_owner_get. rewrite dtable_get. unfold vaccess. rewrite lit_32.
  destruct (decide (i < 32)) as [Hi|Hi]; cycle 1.
  { rewrite bool_decide_eq_false_2 by done. rewrite lookup_ge_None_2; [done|].
    rewrite (dwf_len _ _ Hwf). lia. }
  rewrite bool_decide_eq_true_2 by done.
  destruct (lookup_lt_is_Some_2 t i ltac:(rewrite (dwf_len _ _ Hwf); lia)) as [d Hd].
  rewrite Hd. cbn.
  destruct (decide (dc_free d = 0)) as [Hz|Hnz].
  - rewrite dcap_abs_empty by done. cbn. f_equal. apply bool_decide_eq_false_2.
    rewrite (dwf_empty _ _ Hwf _ _ Hd Hz). intros <-. apply id_of_Some in Hob. lia.
  - rewrite dcap_abs_nonempty by done. cbn.
    destruct (decide (id_of (dc_owner d) = Some oa)) as [Ho|Ho].
    + rewrite bool_decide_eq_true_2 by (by apply (id_of_inj _ _ _ Hob)).
      split; [done|]. exists d. split_and!; try done. by apply (id_of_inj _ _ _ Hob).
      by rewrite dcap_abs_nonempty.
    + rewrite bool_decide_eq_false_2; [done|]. intros <-. by apply Ho.
Qed.

End Tables.

(** ** Facts of the invariant *)

Lemma kinv_mon_wf_A k : kinv_A k -> dtable_wf 32 k.(ka_mon).
Proof.
  intros [Hr (_ & _ & _ & _ & [Hwf _] & _)]. rewrite <- MON_TBL_SZ_32.
  apply dtable_wf_of; [done | done | exact Hwf | apply Hr].
Qed.

Lemma kinv_tsl_wf_A k : kinv_A k -> dtable_wf 32 k.(ka_tsl).
Proof.
  intros [Hr (_ & _ & _ & [Hwf _] & _ & _)]. rewrite <- TSL_TBL_SZ_32.
  apply dtable_wf_of; [done | done | exact Hwf | apply Hr].
Qed.

Lemma kinv_mem_wf_A k : kinv_A k -> dtable_wf 32 k.(ka_mem).
Proof.
  intros [Hr (_ & _ & [Hwf _] & _ & _ & _)]. rewrite <- MEM_TBL_SZ_32.
  apply dtable_wf_of; [done | done | exact Hwf | apply Hr].
Qed.

(** The process of a non-empty monitor capability exists. *)
Lemma kinv_mon_pid k i a :
  kinv_A k -> k.(ka_mon) !! i = Some a -> ma_cfree a <> 0 ->
  id_of (ma_pid a) = Some (ma_pid a - 1) /\ ma_pid a - 1 < PROC_CNT.
Proof.
  intros [Hr (_ & _ & _ & _ & [_ [Hrange _]] & _)] Ha Hnz.
  pose proof (Forall_lookup_1 _ _ _ _ (ra_mon_cap _ Hr) Ha Hnz) as Hp.
  split; [apply id_of_Some; split; [done | reflexivity]|].
  apply (Hrange i). unfold mon_range. cbn. rewrite dtable_get, Ha. cbn.
  rewrite dcap_abs_nonempty by done. cbn. set_solver.
Qed.
