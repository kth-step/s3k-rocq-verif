From stdpp Require Import prelude.
From compcert Require Import Integers.
From S3K.Verif.Lib Require Import Word Wp WordZify.

(** * Data-refinement combinators

Abstraction functions from Barocq's concrete data to mathematical values, with
the lemmas that let them commute with the concrete operations. Generic: nothing
here depends on a particular Barocq program. *)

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
  unfold id_abs, w2n.
  destruct (Int64.eq w' Int64.zero) eqn:E'; [done|].
  intros [= <-]. split; [|by intros ->; rewrite E'].
  destruct (Int64.eq w Int64.zero) eqn:E; [done|].
  intros [= Hw].
  rewrite eq_dec_bool in E, E'.
  apply bool_decide_eq_false_1 in E, E'.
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
Proof. intros Hw. unfold id_abs. rewrite eq_dec_bool, bool_decide_eq_false_2 by done. done. Qed.

(** A present identifier is not stored as zero. *)
Lemma id_abs_Some_nonzero w p : id_abs w = Some p -> w <> Int64.zero.
Proof. intros Hw ->. by rewrite id_abs_zero in Hw. Qed.

(** The index of a present identifier is one less than the word: the
implementation reads process [p] at [pid - 1]. *)
Lemma id_abs_index w p : id_abs w = Some p -> w2n (Int64.sub w (Int64.repr 1)) = p.
Proof.
  unfold id_abs. destruct (Int64.eq w Int64.zero) eqn:E; [done|]. intros [= <-].
  rewrite eq_dec_bool in E. apply bool_decide_eq_false_1 in E. word_lia.
Qed.

(** ** Options *)

Lemma fmap_Some_eq {A B} (f : A -> B) (x : A) : f <$> Some x = Some (f x).
Proof. done. Qed.

(** ** Arrays

A Barocq array is abstracted element-wise. *)

Definition array_abs {A B} (f : A -> B) (t : list A) : list B := f <$> t.

Section array_abs.

Context {A B : Type} (f : A -> B).

Lemma array_abs_length t : length (array_abs f t) = length t.
Proof. apply length_fmap. Qed.

Lemma array_abs_lookup t i : array_abs f t !! i = f <$> t !! i.
Proof. apply list_lookup_fmap. Qed.

(** Updating a concrete element updates the abstract array pointwise. *)
Lemma array_abs_insert t i b :
  array_abs f (<[ i := b ]> t) = <[ i := f b ]> (array_abs f t).
Proof. apply list_fmap_insert. Qed.

End array_abs.

(** ** Pairs *)

Lemma some_pair_eq {A B} (a a' : A) (b b' : B) : a = a' -> b = b' -> Some (a, b) = Some (a', b').
Proof. by intros -> ->. Qed.
