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

Lemma Sched_set_spec (s : list (list Types_frame_t)) hart begin pid len hs f :
  s !! w2n hart = Some hs -> hs !! w2n begin = Some f ->
  wp (Sched_set s hart begin pid len)
     (fun s' => s' = <[w2n hart := <[w2n begin :=
        f <| types_frame_t_pid := pid |> <| types_frame_t_length := len |>]> hs]> s).
Proof. intros Hh Hb. unfold Sched_set. wp_run. idx_norm. congruence. Qed.

(** The specifications above are used by [wp_run] on calls of the helpers. *)
Elpi Barocq.spec "Sched_set_spec".
