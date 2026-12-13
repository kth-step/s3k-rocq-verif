From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util config sched kernel.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Import Wp Arith WpTactics Abs SchedAbs KernelAbs KernelInv.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Specifications of the scheduler helpers

[Sched_set] corresponds to [sched_set] by [sched_abs_set] (in [SchedAbs]). *)

(** The schedule of an invariant state has an entry for every hart and slot. *)
Lemma kinv_hsched kb h :
  kinv kb -> h < HART_CNT ->
  exists hs, kb.(types_kstate_sched) !! h = Some hs /\ length hs = TSLOT_CNT.
Proof.
  intros [_ (_ & _ & _ & _ & _ & Hlen & Hwf)] Hh. rewrite kabs_ksched in Hlen, Hwf.
  unfold sched_abs in Hlen. rewrite array_abs_length in Hlen.
  destruct (lookup_lt_is_Some_2 kb.(types_kstate_sched) h) as [hs Hhs]; [lia|].
  exists hs. split; [done|].
  assert (Hq : sched_abs kb.(types_kstate_sched) !! h = Some (hsched_abs hs))
    by (unfold sched_abs; setoid_rewrite array_abs_lookup; by rewrite Hhs).
  destruct (Hwf _ _ Hq) as [Hsz _]. unfold hsched_abs, hsched_size in Hsz.
  by rewrite array_abs_length in Hsz.
Qed.

(** The shape of a schedule: one row per hart, one entry per slot. *)
Definition sched_shape (s : list (list Types_frame_t)) : Prop :=
  length s = w2n Platform_num_harts /\
  Forall (fun hs => length hs = w2n Config_max_time_slot) s.

Lemma kinv_sched_shape kb : kinv kb -> sched_shape kb.(types_kstate_sched).
Proof.
  intros Hinv. pose proof Hinv as [_ (_ & _ & _ & _ & _ & Hlen & _)].
  rewrite kabs_ksched in Hlen. unfold sched_abs in Hlen. rewrite array_abs_length in Hlen.
  split; [by rewrite Hlen, HART_CNT_def|].
  apply Forall_lookup_2. intros h hs Hhs.
  destruct (kinv_hsched kb h Hinv) as (hs' & Hhs' & Hl).
  { apply lookup_lt_Some in Hhs. lia. }
  rewrite Hhs in Hhs'. injection Hhs' as <-. by rewrite Hl, TSLOT_CNT_def.
Qed.

(** [Sched_set] on a schedule of the right shape, at a hart and slot in range:
the abstraction of the result is [sched_set] of the abstraction, and the shape
is preserved. *)
Lemma Sched_set_spec (s : list (list Types_frame_t)) hart begin pid len :
  sched_shape s ->
  w2n hart < w2n Platform_num_harts -> w2n begin < w2n Config_max_time_slot ->
  wp (Sched_set s hart begin pid len) (fun s' =>
    sched_abs s' = sched_set (sched_abs s) (w2n hart, w2n begin, id_abs pid, w2n len) /\
    sched_shape s').
Proof.
  intros [Hlen Hrows] Hh Hb. unfold Sched_set.
  destruct (lookup_lt_is_Some_2 s (w2n hart)) as [hs Hhs]; [lia|].
  pose proof (Forall_lookup_1 _ _ _ _ Hrows Hhs) as Hl.
  wp_run. idx_norm. simplify_eq. split.
  - by apply sched_abs_set.
  - split; [by rewrite length_insert|].
    apply Forall_insert; [done|]. by rewrite length_insert.
Qed.

(** The specifications above are used by [wp_run] on calls of the helpers. *)
Elpi Barocq.spec "Sched_set_spec".
