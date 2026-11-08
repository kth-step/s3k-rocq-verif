From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util config sched kernel.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Wp Arith WpTactics Abs.
From S3K.Verif Require Import SchedAbs KernelAbs KernelInv KernelTactics.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Specifications of the scheduler helpers

[Sched_set] corresponds to [sched_set] by [sched_abs_set] (in [SchedAbs]). *)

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
