From stdpp Require Import prelude.
From compcert Require Import Integers.
From BarocqComp Require Import Option Barray Intop.
From VST Require Import Zlist.
From S3K.Verif.Lib Require Import Word.

Import BarrayNotations.

(** * Weakest preconditions for Barocq shallow embeddings

This file is generic: it knows about Barocq's option monad and arrays, but nothing
about any particular Barocq program. *)

(** ** The weakest precondition *)

(** [wp m Q] holds if [m] succeeds with a result satisfying [Q]. This is total
correctness: a computation that fails (returns [None]) satisfies no [wp]. *)
Definition wp {A} (m : option A) (Q : A -> Prop) : Prop :=
  exists a, m = Some a /\ Q a.

Section Wp.

Context {A B : Type}.

Lemma wp_mono (m : option A) (P Q : A -> Prop) :
  wp m P -> (forall a, P a -> Q a) -> wp m Q.
Proof. intros (a & Hm & HP) HPQ. exists a. auto. Qed.

Lemma wp_Some (m : option A) a (Q : A -> Prop) :
  m = Some a -> Q a -> wp m Q.
Proof. intros; by exists a. Qed.

Lemma wp_ret (a : A) (Q : A -> Prop) :
  Q a -> wp (Option.ret a) Q.
Proof. intros; by exists a. Qed.

Lemma wp_bind (m : option A) (k : A -> option B) (Q : B -> Prop) :
  wp m (fun a => wp (k a) Q) -> wp (Option.bind m k) Q.
Proof. intros (a & -> & Hk). exact Hk. Qed.

Lemma wp_bind2 {C} (m : option (A * B)) (k : A -> B -> option C) (Q : C -> Prop) :
  wp m (fun '(a, b) => wp (k a b) Q) -> wp (Option.bind2 m k) Q.
Proof. intros ([a b] & -> & Hk). exact Hk. Qed.

(** Case split on a concrete condition. *)
Lemma wp_if (b : bool) (m1 m2 : option A) (Q : A -> Prop) :
  (b = true -> wp m1 Q) -> (b = false -> wp m2 Q) ->
  wp (if b then m1 else m2) Q.
Proof. destruct b; auto. Qed.

(** Take a branch whose condition is known. *)
Lemma wp_if_true (b : bool) (m1 m2 : option A) (Q : A -> Prop) :
  b = true -> wp m1 Q -> wp (if b then m1 else m2) Q.
Proof. by intros ->. Qed.

Lemma wp_if_false (b : bool) (m1 m2 : option A) (Q : A -> Prop) :
  b = false -> wp m2 Q -> wp (if b then m1 else m2) Q.
Proof. by intros ->. Qed.

End Wp.

(** ** Array primitives *)

Section Barray.

Context {A : Type}.

Lemma get_lookup (t : list A) (i : usize) :
  t.[i] = t !! usize_to_nat i.
Proof.
  unfold get, usize_to_nat.
  set (z := Intsize.unsigned i).
  assert (0 <= z)%Z by (pose proof (Intsize.unsigned_range i); unfold z; lia).
  rewrite <- (Z2Nat.id z H), Nat2Z.id.
  generalize (Z.to_nat z) as n.
  clear z H.
  induction t as [|x t IH]; intros [|n]; try done.
  simpl. rewrite <- Nat2Z.inj_pred by lia. apply IH.
Qed.

Lemma set_insert (t : list A) (i : usize) (v : A) :
  usize_to_nat i < length t ->
  t.[i <- v] = Some (<[ usize_to_nat i := v ]> t).
Proof.
  intros Hlt.
  unfold set, valid_index, usize_to_nat in *.
  set (z := Intsize.unsigned i) in *.
  assert (0 <= z)%Z by (pose proof (Intsize.unsigned_range i); unfold z; lia).
  rewrite <- ZtoNat_Zlength in Hlt.
  replace (z <? Barray.Zlength t)%Z with true by (symmetry; apply Z.ltb_lt; unfold Barray.Zlength; lia).
  unfold ret. f_equal.
  rewrite insert_take_drop by (rewrite <- ZtoNat_Zlength; lia).
  rewrite sublist_firstn.
  rewrite sublist_skip by (unfold Barray.Zlength in *; lia).
  repeat f_equal; lia.
Qed.

(** A read at an index holding [v] yields [v]. *)
Lemma wp_get (t : list A) (i : usize) (v : A) (Q : A -> Prop) :
  t !! usize_to_nat i = Some v -> Q v -> wp t.[i] Q.
Proof. intros. apply (wp_Some _ v); [by rewrite get_lookup | done]. Qed.

(** A read within bounds yields some element at that index. *)
Lemma wp_get_lt (t : list A) (i : usize) (Q : A -> Prop) :
  usize_to_nat i < length t ->
  (forall v, t !! usize_to_nat i = Some v -> Q v) ->
  wp t.[i] Q.
Proof.
  intros Hlt HQ.
  destruct (lookup_lt_is_Some_2 _ _ Hlt) as [v Hv].
  eapply wp_get; eauto.
Qed.

(** A write within bounds yields the updated list. *)
Lemma wp_set (t : list A) (i : usize) (v : A) (Q : list A -> Prop) :
  usize_to_nat i < length t -> Q (<[ usize_to_nat i := v ]> t) -> wp t.[i <- v] Q.
Proof. intros. apply (wp_Some _ (<[ usize_to_nat i := v ]> t)); [by apply set_insert | done]. Qed.

End Barray.
