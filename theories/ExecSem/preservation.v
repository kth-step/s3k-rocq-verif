From stdpp Require Import prelude.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util config cap proc sched kernel exec.

(** * Preservation of [kernel_wf]

The two axioms below are theorems of the abstract model in HOL4, in
[s3k-verif/src/proofs/wf/wfExecScript.sml], with the same names and hypotheses.
They are not proved here: they are sound as far as [theories/ExecSem] is a
faithful port of that model. *)

Axiom exec_syscall_handler_wf : ∀ ks p p_opt b ks',
  kernel_wf ks →
  ptable_busy_get p ks.(kptable) = Some true →
  exec_syscall_handler ks p = Some (ks', p_opt, b) →
  kernel_wf ks'.

Axiom exec_sched_wf : ∀ ks h t ks' p t',
  kernel_wf ks →
  exec_sched ks h t = Some (ks', Some p, t') →
  kernel_wf ks'.

(** When the scheduler selects no process, the state is unchanged. *)
Lemma exec_sched_wf_any ks h t ks' p_opt t' :
  kernel_wf ks →
  exec_sched ks h t = Some (ks', p_opt, t') →
  kernel_wf ks'.
Proof.
  intros Hwf He. destruct p_opt as [p|]; [by eapply exec_sched_wf|].
  unfold exec_sched in He. repeat case_match; simplify_eq; done.
Qed.
