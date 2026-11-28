From stdpp Require Import prelude.
From compcert Require Coqlib.
From compcert Require Import Integers.
From BarocqComp Require Import Option Barray Intop.
From VST Require Import Zlist.

Import BarrayNotations.

(** * Weakest preconditions for Barocq shallow embeddings

This file is generic: it knows about Barocq's option monad, arrays and machine
integers, but nothing about any particular Barocq program. *)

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

(** ** Array indices *)

(** Barocq arrays are lists indexed by [usize]. *)
Definition usize_to_nat (i : usize) : nat := Z.to_nat (Intsize.unsigned i).

(** Unsigned 64-bit words as natural numbers. *)
Definition w2n (w : int64) : nat := Z.to_nat (Int64.unsigned w).

(** The value of a word as an integer, linearly: arithmetic solvers can then
treat [w2n w] as an atom, without the case split of [Z.to_nat]. *)
Lemma w2n_unsigned (w : int64) : Z.of_nat (w2n w) = Int64.unsigned w.
Proof. unfold w2n. apply Z2Nat.id, Int64.unsigned_range. Qed.

Local Transparent Archi.ptr64 Wordsize_Ptrofs.wordsize.

(** On a 64-bit architecture, a 64-bit index converted to [usize] keeps its value. *)
Lemma usize_to_nat_of_u64 (i : int64) :
  usize_to_nat (USIZE.of_u64 i) = w2n i.
Proof.
  unfold usize_to_nat, USIZE.of_u64, w2n.
  f_equal.
  apply Ptrofs.unsigned_repr.
  replace Ptrofs.max_unsigned with Int64.max_unsigned by done.
  apply Int64.unsigned_range_2.
Qed.

Local Opaque Archi.ptr64 Wordsize_Ptrofs.wordsize.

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

(** ** Machine integers

Decidable equality on words, so that word equations can be decided with
[decide]/[bool_decide]. *)
#[export] Instance int64_eq_dec_wp : EqDecision int64 := Int64.eq_dec.

(** ** Comparisons

Comparisons on words are restated as decisions on their natural-number
values, so that conditions can be discharged by [lia] or matched against
decisions of the abstract model. *)

Lemma ltu_nat (a b : int64) :
  Int64.ltu a b = bool_decide (w2n a < w2n b).
Proof.
  unfold Int64.ltu, w2n.
  pose proof (Int64.unsigned_range a). pose proof (Int64.unsigned_range b).
  destruct (Coqlib.zlt _ _); symmetry; [apply bool_decide_eq_true | apply bool_decide_eq_false]; lia.
Qed.

Lemma eq_dec_bool (a b : int64) :
  Int64.eq a b = bool_decide (a = b).
Proof.
  destruct (Int64.eq a b) eqn:E; symmetry.
  - apply bool_decide_eq_true. by apply Int64.same_if_eq.
  - apply bool_decide_eq_false. intros ->. by rewrite Int64.eq_true in E.
Qed.

(** Barocq's signed view of an unsigned word does not change it. *)
Lemma I64_of_u64_id (x : int64) : I64.of_u64 x = x.
Proof. apply Int64.repr_unsigned. Qed.

(** A non-zero word has a non-zero value. *)
Lemma unsigned_nonzero (w : int64) :
  w <> Int64.zero -> Int64.unsigned w <> 0%Z.
Proof. intros Hw Hz. apply Hw. by rewrite <- (Int64.repr_unsigned w), Hz. Qed.

(** Addition of words that does not wrap is addition of their values. *)
Lemma w2n_add (a b : int64) :
  (Int64.unsigned a + Int64.unsigned b <= Int64.max_unsigned)%Z ->
  w2n (Int64.add a b) = w2n a + w2n b.
Proof.
  intros. unfold w2n.
  pose proof (Int64.unsigned_range a). pose proof (Int64.unsigned_range b).
  rewrite Int64.add_unsigned, Int64.unsigned_repr by lia.
  apply Z2Nat.inj_add; lia.
Qed.

(** A sum of words that does not wrap is non-zero if a summand is. *)
Lemma add_nonzero_l (a b : int64) :
  (Int64.unsigned a + Int64.unsigned b <= Int64.max_unsigned)%Z ->
  a <> Int64.zero -> Int64.add a b <> Int64.zero.
Proof.
  intros Hb Ha E. apply unsigned_nonzero in Ha.
  pose proof (Int64.unsigned_range a). pose proof (Int64.unsigned_range b).
  apply (f_equal Int64.unsigned) in E.
  rewrite Int64.add_unsigned, Int64.unsigned_repr in E by lia.
  change (Int64.unsigned Int64.zero) with 0%Z in E. lia.
Qed.

(** Subtraction of words that does not wrap is subtraction of their values. *)
Lemma w2n_sub (a b : int64) :
  (Int64.unsigned b <= Int64.unsigned a)%Z ->
  w2n (Int64.sub a b) = w2n a - w2n b.
Proof.
  intros. unfold w2n, Int64.sub.
  pose proof (Int64.unsigned_range a). pose proof (Int64.unsigned_range b).
  rewrite Int64.unsigned_repr by (unfold Int64.max_unsigned; lia).
  rewrite Z2Nat.inj_sub by lia. done.
Qed.

(** A non-zero word has a positive value. *)
Lemma w2n_pos (w : int64) : w <> Int64.zero -> 0 < w2n w.
Proof. intros Hw. apply unsigned_nonzero in Hw. pose proof (Int64.unsigned_range w). unfold w2n. lia. Qed.

(** A word with a non-zero value is non-zero. *)
Lemma w2n_nonzero (w : int64) : w2n w <> 0 -> w <> Int64.zero.
Proof. intros Hw ->. done. Qed.

(** A difference of words that does not wrap is non-zero if it is positive. *)
Lemma sub_nonzero (a b : int64) :
  (Int64.unsigned b < Int64.unsigned a)%Z -> Int64.sub a b <> Int64.zero.
Proof.
  intros Hlt E. apply (f_equal Int64.unsigned) in E. unfold Int64.sub in E.
  pose proof (Int64.unsigned_range a). pose proof (Int64.unsigned_range b).
  rewrite Int64.unsigned_repr in E by (unfold Int64.max_unsigned; lia).
  change (Int64.unsigned Int64.zero) with 0%Z in E. lia.
Qed.

(** Unsigned comparison as a decision on values. *)
Lemma cmpu_le_nat (a b : int64) :
  Int64.cmpu Integers.Cle a b = bool_decide (w2n a <= w2n b).
Proof.
  unfold Int64.cmpu. rewrite ltu_nat.
  destruct (bool_decide_reflect (w2n b < w2n a)); simpl; symmetry;
    [apply bool_decide_eq_false_2 | apply bool_decide_eq_true_2]; lia.
Qed.

Lemma cmpu_ge_nat (a b : int64) :
  Int64.cmpu Integers.Cge a b = bool_decide (w2n b <= w2n a).
Proof.
  unfold Int64.cmpu. rewrite ltu_nat.
  destruct (bool_decide_reflect (w2n a < w2n b)); simpl; symmetry;
    [apply bool_decide_eq_false_2 | apply bool_decide_eq_true_2]; lia.
Qed.

Lemma cmpu_gt_nat (a b : int64) :
  Int64.cmpu Integers.Cgt a b = bool_decide (w2n b < w2n a).
Proof. unfold Int64.cmpu. apply ltu_nat. Qed.

Lemma cmpu_ne_eq (a b : int64) :
  Int64.cmpu Integers.Cne a b = negb (Int64.eq a b).
Proof. done. Qed.

(** Addition of words, which wraps when the sum of the values does not fit. *)
Lemma unsigned_add_cases (a b : int64) :
  (Int64.unsigned a + Int64.unsigned b <= Int64.max_unsigned /\
   Int64.unsigned (Int64.add a b) = Int64.unsigned a + Int64.unsigned b)%Z \/
  (Int64.max_unsigned < Int64.unsigned a + Int64.unsigned b /\
   Int64.unsigned (Int64.add a b) = Int64.unsigned a + Int64.unsigned b - Int64.modulus)%Z.
Proof.
  pose proof (Int64.unsigned_range a). pose proof (Int64.unsigned_range b).
  rewrite Int64.add_unsigned, Int64.unsigned_repr_eq.
  unfold Int64.max_unsigned.
  destruct (Z_lt_dec (Int64.unsigned a + Int64.unsigned b) Int64.modulus).
  - left. rewrite Z.mod_small; lia.
  - right. split; [lia|].
    rewrite <- (Z_mod_plus_full _ (-1)), Z.mod_small; lia.
Qed.

(** Comparison with zero as a decision on the value. *)
Lemma eq_zero_nat (w : int64) :
  Int64.eq w (Int64.repr 0) = bool_decide (w2n w = 0).
Proof.
  rewrite eq_dec_bool. apply bool_decide_ext. unfold w2n. split.
  - by intros ->.
  - intros H. pose proof (Int64.unsigned_range w).
    rewrite <- (Int64.repr_unsigned w). f_equal. lia.
Qed.

(** A word of value zero is zero. *)
Lemma w2n_eq_0 (w : int64) : w2n w = 0 -> w = Int64.zero.
Proof. intros H. apply Int64.same_if_eq. change Int64.zero with (Int64.repr 0). by rewrite eq_zero_nat, bool_decide_eq_true. Qed.

(** A word given by its value, e.g. an error code built from an index. *)
Lemma repr_of_unsigned (z : Z) (w : int64) :
  z = Int64.unsigned w -> Int64.repr z = w.
Proof. intros ->. apply Int64.repr_unsigned. Qed.

(** ** More machine integers *)

Lemma w2n_modu a b : w2n b <> 0 -> w2n (Int64.modu a b) = w2n a `mod` w2n b.
Proof.
  intros Hb. unfold w2n in *. pose proof (Int64.unsigned_range a). pose proof (Int64.unsigned_range b).
  unfold Int64.modu. assert (Hb' : (0 < Int64.unsigned b)%Z) by lia.
  pose proof (Z.mod_pos_bound (Int64.unsigned a) (Int64.unsigned b) Hb').
  rewrite Int64.unsigned_repr by (unfold Int64.max_unsigned in *; lia).
  rewrite Z2Nat.inj_mod by lia. reflexivity.
Qed.

Lemma U64_of_i64_id (x : int64) : U64.of_i64 x = x.
Proof. apply Int64.repr_signed. Qed.

(** The values of the small constants of the code. *)
Lemma w2n_repr_0 : w2n (Int64.repr 0) = 0%nat.
Proof. done. Qed.
Lemma w2n_repr_1 : w2n (Int64.repr 1) = 1%nat.
Proof. done. Qed.
