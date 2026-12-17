From stdpp Require Import prelude.

(** * General abstraction functions and lemmas *)

(** ** Arrays *)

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

