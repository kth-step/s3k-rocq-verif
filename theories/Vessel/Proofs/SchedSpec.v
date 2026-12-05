From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Intop.
From S3K.ExecSem Require Import util config cap proc sched kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Abs.
From S3K.Vessel.Lib Require Import WordRel.
From S3K.Verif Require Import ProcAbs KernelInv Config.
From S3K.Vessel.Proofs Require Import Ops Vessel Abs KernelAbs ProcSpec CapSpec.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Functional step: the scheduler

[Sched_sched_G] at the decoded instance against [exec_sched], as
[TopRefine.sched_refine]. The timeout is a number modulo [2^64]: the
specification's [fin] reduced, as [nat_to_int64 fin] is in the original. *)

(** ** The schedule *)

(** The shape of the decoded schedule (as [KernelInv.sched_shape]). *)
Definition dsched_shape (s : list (list frame_A)) : Prop :=
  length s = HART_CNT /\ Forall (fun hs => length hs = TSLOT_CNT) s.

Lemma kinv_dsched_shape k : kinv_A k -> dsched_shape k.(ka_sched).
Proof.
  intros [_ (_ & _ & _ & _ & _ & Hlen & Hwf)].
  change (ksched (dabs k)) with (sched_abs_A k.(ka_sched)) in Hlen, Hwf.
  unfold sched_abs_A in Hlen, Hwf. rewrite length_fmap in Hlen. split; [done|].
  apply Forall_lookup_2. intros h hs Hhs.
  assert (Hq : (hsched_abs_A <$> k.(ka_sched)) !! h = Some (hsched_abs_A hs))
    by (rewrite list_lookup_fmap, Hhs; done).
  destruct (Hwf _ _ Hq) as [Hsz _]. unfold hsched_abs_A, hsched_size in Hsz.
  by rewrite length_fmap in Hsz.
Qed.

(** As [SchedSpec.Sched_set_spec]: at a hart and slot in range, [Sched_set]
is [sched_set] on the abstraction, and keeps the shape. *)
Lemma Sched_set_A s h b pid len :
  dsched_shape s -> h < HART_CNT -> b < TSLOT_CNT ->
  exists s', Sched_set_G ops_A s h b pid len = Some s' /\
    sched_abs_A s' = sched_set (sched_abs_A s) (h, b, id_of pid, len) /\ dsched_shape s'.
Proof.
  intros [Hlen Hrows] Hh Hb.
  destruct (lookup_lt_is_Some_2 s h ltac:(lia)) as [hs Hhs].
  pose proof (Forall_lookup_1 _ _ _ _ Hrows Hhs) as Hhl. cbn beta in Hhl.
  destruct (lookup_lt_is_Some_2 hs b ltac:(lia)) as [f Hf].
  unfold Sched_set_G. cbn [ops_A aget aset fr_set_pid fr_set_length Option.bind Option.ret].
  rewrite Hhs. cbn [Option.bind Option.ret]. rewrite Hf. cbn [Option.bind Option.ret].
  unfold aset_A. rewrite decide_True by lia. cbn [Option.bind Option.ret].
  rewrite decide_True by lia.
  eexists. split; [reflexivity|]. split.
  - unfold sched_abs_A, sched_set. rewrite list_lookup_fmap, Hhs. cbn [fmap option_fmap option_map].
    rewrite list_fmap_insert. f_equal. unfold hsched_abs_A, hsched_set.
    rewrite list_fmap_insert. reflexivity.
  - split; [by rewrite length_insert|]. apply Forall_insert; [done|]. cbn beta.
    by rewrite length_insert.
Qed.

(** A process in the schedule exists (as [KernelInv.kinv_sched_proc]): an entry
of non-zero length is justified by a time slice capability, whose owner is a
process. *)
Lemma kinv_sched_proc_A k h hs i f p :
  kinv_A k -> k.(ka_sched) !! h = Some hs -> hs !! i = Some f ->
  id_of (fa_pid f) = Some p -> p < PROC_CNT.
Proof.
  intros [_ (_ & _ & _ & [Hc _] & _ & _ & Hwf)] Hhs Hf Hp.
  change (ksched (dabs k)) with (sched_abs_A k.(ka_sched)) in Hwf.
  assert (Hq : sched_abs_A k.(ka_sched) !! h = Some (hsched_abs_A hs))
    by (unfold sched_abs_A; rewrite list_lookup_fmap, Hhs; done).
  destruct (Hwf _ _ Hq) as (_ & _ & Hzero & Hnz).
  assert (Hg : hsched_get (hsched_abs_A hs) i = Some (Some p, fa_length f)).
  { unfold hsched_get, hsched_abs_A. rewrite list_lookup_fmap, Hf. cbn. unfold frame_abs_A.
    by rewrite Hp. }
  destruct (decide (fa_length f = 0)) as [E|E].
  - specialize (Hzero _ _ _ (conj Hg E)). done.
  - destruct (Hnz _ _ _ (conj Hg E)) as (j & ci & Hci & Hown & _).
    destruct Hc as (_ & Hrange & _). exact (Hrange j p ci (conj Hci Hown)).
Qed.

Lemma timeout_add t n : add_n t n = mod64 (Z.of_nat (t + n)).
Proof. unfold add_n. by rewrite Nat2Z.inj_add. Qed.

Theorem sched_A k h t :
  kinv_A k -> h < HART_CNT ->
  exists k', Sched_sched_G ops_A k h t = Some k' /\ repr_A k' /\
    exists fin, exec_sched (dabs k) h t = Some (dabs k', id_of k'.(ka_active), fin) /\
      k'.(ka_timeout) = mod64 (Z.of_nat fin).
Proof.
  intros Hinv Hh. pose proof (proj1 Hinv) as Hrepr. pose proof (ra_procs _ Hrepr) as Hw.
  destruct (kinv_dsched_shape _ Hinv) as [Hlen Hrows].
  destruct (lookup_lt_is_Some_2 k.(ka_sched) h ltac:(lia)) as [hs Hhs].
  pose proof (Forall_lookup_1 _ _ _ _ Hrows Hhs) as Hhl. cbn beta in Hhl.
  assert (HT : TSLOT_CNT = 32) by lia.
  destruct (lookup_lt_is_Some_2 hs (t `mod` 32)) as [f Hf].
  { rewrite Hhl, HT. apply Nat.mod_upper_bound. lia. }
  unfold Sched_sched_G, exec_sched.
  cbn [ops_A n_mod n_lit n_eq n_add aget ks_sched fr_pid fr_length ks_set_timeout ks_set_active negb].
  unfold mod_n. rewrite lit_32, decide_False by lia. cbn [Option.bind Option.ret].
  rewrite Hhs. cbn [Option.bind Option.ret]. rewrite Hf. cbn [Option.bind Option.ret].
  change (ksched (dabs k)) with (sched_abs_A k.(ka_sched)). rewrite HT.
  unfold sched_get, sched_abs_A. rewrite list_lookup_fmap, Hhs.
  cbn [fmap option_fmap option_map hsched_get hsched_abs_A]. rewrite list_lookup_fmap, Hf.
  cbn [fmap option_fmap option_map frame_abs_A]. rewrite lit_0.
  destruct (decide (fa_pid f = 0)) as [Hp0|Hp0].
  - (* an idle entry *)
    rewrite bool_decide_eq_true_2 by done. rewrite Hp0. change (id_of 0) with (@None nat).
    cbn beta iota. eexists. split_and!; [reflexivity | |].
    + apply repr_A_set_timeout, repr_A_set_active, Hrepr.
    + exists (t + 1). split.
      * rewrite dabs_set_timeout, dabs_set_active. reflexivity.
      * rewrite lit_1. apply timeout_add.
  - rewrite bool_decide_eq_false_2 by done.
    assert (Hid : id_of (fa_pid f) = Some (fa_pid f - 1)) by (apply id_of_Some; lia).
    rewrite Hid. cbn beta iota.
    pose proof (kinv_sched_proc_A _ _ _ _ _ _ Hinv Hhs Hf Hid) as Hp.
    destruct (proc_exists _ _ Hw Hp) as [pr Hpr].
    change (kptable (dabs k)) with (array_abs proc_abs k.(ka_procs)).
    rewrite (ptable_get_abs _ _ _ Hpr). cbn beta iota.
    rewrite (Proc_can_acquire_A k _ _ pr Hid Hp Hpr). cbn [Option.bind Option.ret].
    destruct (proc_busy_get (proc_abs pr) || proc_suspend_get (proc_abs pr))%bool; cbn [negb].
    + (* the process is busy or suspended *)
      eexists. split_and!; [reflexivity | |].
      * apply repr_A_set_timeout, repr_A_set_active, Hrepr.
      * exists (t + fa_length f). split.
        -- rewrite dabs_set_timeout, dabs_set_active. reflexivity.
        -- apply timeout_add.
    + destruct (Proc_acquire_A k _ _ pr Hw Hid Hp Hpr) as (procs' & Ha & Hu & Hw').
      rewrite Ha. cbn [Option.bind Option.ret]. rewrite Hu.
      eexists. split_and!; [reflexivity | |].
      * apply repr_A_set_timeout, repr_A_set_active, repr_A_set_procs; [done | apply Hrepr].
      * exists (t + fa_length f). split.
        -- rewrite dabs_set_timeout, dabs_set_active, dabs_set_procs, <- Hid. reflexivity.
        -- apply timeout_add.
Qed.
