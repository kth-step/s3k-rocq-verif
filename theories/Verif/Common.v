From stdpp Require Import prelude.
From compcert Require Import Integers.
From S3K.ExecSem Require Import cap proc sched.
From S3K.Verif.Lib Require Import Word Wp WordZify Rewrite.

(** * Common S3K abstraction definitions and abstract side simplification *)

Create HintDb s3k_defs.

(** unfold hints for type definitions in ExecSem. *)
Hint Unfold cap_table_t mon_table_t tsl_table_t mem_table_t regs_t pmp_t ptable_t sched_t : s3k_defs.

Tactic Notation "unfold_defs" := autounfold with s3k_defs in *.

(** ** Optional identifiers

An optional index or identifier [n] is stored as the word [n + 1]; zero means
none. *)

Definition id_abs (w : int64) : option nat :=
  if Int64.eq w Int64.zero then None else Some (w2n w - 1).

Lemma id_abs_zero : id_abs Int64.zero = None.
Proof. done. Qed.

(** Identifiers are compared by their words. *)
Lemma id_abs_inj w w' p :
  id_abs w' = Some p -> id_abs w = Some p <-> w = w'.
Proof.
  unfold id_abs, w2n, w2n_int64.
  destruct (Int64.eq w' Int64.zero) eqn:E'; [done|].
  intros [= <-]. split; [|by intros ->; rewrite E'].
  destruct (Int64.eq w Int64.zero) eqn:E; [done|].
  intros [= Hw].
  apply int64_eq_false in E, E'.
  pose proof (unsigned_nonzero _ E). pose proof (unsigned_nonzero _ E').
  pose proof (Int64.unsigned_range w). pose proof (Int64.unsigned_range w').
  rewrite <- (Int64.repr_unsigned w), <- (Int64.repr_unsigned w').
  f_equal; lia.
Qed.

(** Only zero means none. *)
Lemma id_abs_eq_zero w : w = Int64.zero -> id_abs w = None.
Proof. intros ->. apply id_abs_zero. Qed.

Lemma id_abs_None w : id_abs w = None -> w = Int64.zero.
Proof.
  unfold id_abs. destruct (Int64.eq w Int64.zero) eqn:E; [|done].
  intros _. by apply Int64.same_if_eq.
Qed.

(** A non-zero word is the identifier before it. *)
Lemma id_abs_nonzero w : w <> Int64.zero -> id_abs w = Some (w2n w - 1).
Proof. intros Hw. unfold id_abs. by rewrite (proj2 (int64_eq_false _ _) Hw). Qed.

(** A present identifier is not stored as zero. *)
Lemma id_abs_Some_nonzero w p : id_abs w = Some p -> w <> Int64.zero.
Proof. intros Hw ->. by rewrite id_abs_zero in Hw. Qed.

Lemma id_abs_Some w p : id_abs w = Some p -> w <> Int64.zero /\ w2n w - 1 = p.
Proof.
  intros H. pose proof (id_abs_Some_nonzero _ _ H) as Hz.
  rewrite (id_abs_nonzero _ Hz) in H. by injection H.
Qed.

(** The index of a present identifier is one less than the word *)
Lemma id_abs_index w p : id_abs w = Some p -> w2n (Int64.sub w (Int64.repr 1)) = p.
Proof.
  unfold id_abs. destruct (Int64.eq w Int64.zero) eqn:E; [done|]. intros [= <-].
  apply int64_eq_false in E. word_lia.
Qed.

(** An identifier is decoded where the context decides whether its word is zero. *)
Elpi Barocq.rewrite "cond" id_abs_eq_zero.
Elpi Barocq.rewrite "cond" id_abs_nonzero.
