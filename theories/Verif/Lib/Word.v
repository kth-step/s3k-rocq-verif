From stdpp Require Import prelude.
From compcert Require Coqlib.
From compcert Require Import Integers.
From BarocqComp Require Import Intop.

(** * Machine words

Lemmas about CompCert machine integers *)

(** ** Words as natural numbers *)

(** Barocq arrays are indexed by [usize]. *)
Definition usize_to_nat (i : usize) : nat := Z.to_nat (Intsize.unsigned i).

(** Unsigned words as natural numbers. *)
Class WordToNat (W : Type) := w2n : W -> nat.
#[global] Hint Mode WordToNat ! : typeclass_instances.

#[export] Instance w2n_int64 : WordToNat int64 := fun w => Z.to_nat (Int64.unsigned w).
#[export] Instance w2n_int : WordToNat int := fun w => Z.to_nat (Int.unsigned w).

Lemma w2n_unsigned (w : int64) : Z.of_nat (w2n w) = Int64.unsigned w.
Proof. unfold w2n, w2n_int64. apply Z2Nat.id, Int64.unsigned_range. Qed.

Lemma w2n_int_unsigned (w : int) : Z.of_nat (w2n w) = Int.unsigned w.
Proof. unfold w2n, w2n_int. apply Z2Nat.id, Int.unsigned_range. Qed.

Local Transparent Archi.ptr64 Wordsize_Ptrofs.wordsize.

(** On a 64-bit architecture, a 64-bit index converted to [usize] keeps its value. *)
Lemma usize_to_nat_of_u64 (i : int64) :
  usize_to_nat (USIZE.of_u64 i) = w2n i.
Proof.
  unfold usize_to_nat, USIZE.of_u64, w2n, w2n_int64.
  f_equal.
  apply Ptrofs.unsigned_repr.
  replace Ptrofs.max_unsigned with Int64.max_unsigned by done.
  apply Int64.unsigned_range_2.
Qed.

(** And so does a 32-bit index. *)
Lemma usize_to_nat_of_u32 (i : int) :
  usize_to_nat (USIZE.of_u32 i) = w2n i.
Proof.
  unfold usize_to_nat, USIZE.of_u32, w2n, w2n_int. f_equal.
  apply Ptrofs.unsigned_repr. pose proof (Int.unsigned_range i).
  replace Ptrofs.max_unsigned with Int64.max_unsigned by done.
  change Int.modulus with 4294967296%Z in *. change Int64.max_unsigned with 18446744073709551615%Z. lia.
Qed.

Local Opaque Archi.ptr64 Wordsize_Ptrofs.wordsize.

(** ** Machine integers

Decidable equality on words, so that word equations can be decided with
[decide]/[bool_decide]. *)
#[export] Instance int64_eq_dec : EqDecision int64 := Int64.eq_dec.

(** ** Comparisons

Comparisons of words as comparisons of their values in [Z]; equality tests as
equations of words. *)

Lemma int64_ltu_true (a b : int64) :
  Int64.ltu a b = true <-> (Int64.unsigned a < Int64.unsigned b)%Z.
Proof. unfold Int64.ltu. by destruct (Coqlib.zlt _ _). Qed.

Lemma int64_ltu_false (a b : int64) :
  Int64.ltu a b = false <-> (Int64.unsigned b <= Int64.unsigned a)%Z.
Proof. unfold Int64.ltu. destruct (Coqlib.zlt _ _); split; done || lia. Qed.

Lemma int64_eq_true (a b : int64) : Int64.eq a b = true <-> a = b.
Proof.
  split; [apply Int64.same_if_eq | intros ->; apply Int64.eq_true].
Qed.

Lemma int64_eq_false (a b : int64) : Int64.eq a b = false <-> a <> b.
Proof.
  rewrite <- not_true_iff_false, int64_eq_true. done.
Qed.

(** Barocq's signed view of an unsigned word does not change it. *)
Lemma I64_of_u64_id (x : int64) : I64.of_u64 x = x.
Proof. apply Int64.repr_unsigned. Qed.

(** A non-zero word has a non-zero value. *)
Lemma unsigned_nonzero (w : int64) :
  w <> Int64.zero -> Int64.unsigned w <> 0%Z.
Proof. intros Hw Hz. apply Hw. by rewrite <- (Int64.repr_unsigned w), Hz. Qed.

(** A word given by its value, e.g. an error code built from an index. *)
Lemma repr_of_unsigned (z : Z) (w : int64) :
  z = Int64.unsigned w -> Int64.repr z = w.
Proof. intros ->. apply Int64.repr_unsigned. Qed.

(** ** More machine integers *)

Lemma w2n_modu a b : w2n b <> 0 -> w2n (Int64.modu a b) = w2n a `mod` w2n b.
Proof.
  intros Hb. unfold w2n, w2n_int64 in *. pose proof (Int64.unsigned_range a). pose proof (Int64.unsigned_range b).
  unfold Int64.modu. assert (Hb' : (0 < Int64.unsigned b)%Z) by lia.
  pose proof (Z.mod_pos_bound (Int64.unsigned a) (Int64.unsigned b) Hb').
  rewrite Int64.unsigned_repr by (unfold Int64.max_unsigned in *; lia).
  rewrite Z2Nat.inj_mod by lia. reflexivity.
Qed.

Lemma U64_of_i64_id (x : int64) : U64.of_i64 x = x.
Proof. apply Int64.repr_signed. Qed.

(** ** 32-bit words

A 32-bit word converted to 64 bits keeps its value. *)

#[export] Instance int_eq_dec : EqDecision int := Int.eq_dec.

Lemma int_eq_true (a b : int) : Int.eq a b = true <-> a = b.
Proof. split; [apply Int.same_if_eq | intros ->; apply Int.eq_true]. Qed.

Lemma int_eq_false (a b : int) : Int.eq a b = false <-> a <> b.
Proof. rewrite <- not_true_iff_false, int_eq_true. done. Qed.

Lemma w2n_of_u32 (x : int) : w2n (U64.of_u32 x) = w2n x.
Proof.
  unfold w2n, w2n_int64, U64.of_u32. pose proof (Int.unsigned_range x).
  rewrite Int64.unsigned_repr; [done|].
  change Int.modulus with 4294967296%Z in *. change Int64.max_unsigned with 18446744073709551615%Z. lia.
Qed.

(** The values of the small constants of the code. *)
Lemma w2n_repr_0 : w2n (Int64.repr 0) = 0%nat.
Proof. done. Qed.
Lemma w2n_repr_1 : w2n (Int64.repr 1) = 1%nat.
Proof. done. Qed.
Lemma w2n_int_repr_0 : w2n (Int.repr 0) = 0%nat.
Proof. done. Qed.
Lemma w2n_int_repr_1 : w2n (Int.repr 1) = 1%nat.
Proof. done. Qed.
