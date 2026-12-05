From elpi.apps Require Import derive.param2.
From stdpp Require Import prelude.
From compcert Require Coqlib.
From compcert Require Import Integers.
From BarocqComp Require Import Intop.
From S3K.Verif.Lib Require Import Word.
From S3K.Vessel.Lib Require Import Param.

(** * Machine numbers as natural numbers, related exactly

A word used as a number is related to its value ([R_n64]); the abstract
operations on [nat] are the operations on words read on values: arithmetic is
modulo [2^64] ([add_n], [sub_n], [mul_n]), computed in [Z] so that the modulus
never appears in [nat]. Every operation is related to its word counterpart for
all related arguments, which is what parametricity needs: a generic function
built from them computes on values what the word version computes on words.
Removing the modulus is left to the reasoning on the abstract side, where the
bounds are known ([add_n_small] etc.). Generic: nothing here depends on a
particular Barocq program. *)

(** ** 64-bit numbers *)

Elpi derive.param2 comparison.

Definition R_n64 (w : int64) (n : nat) : Type := w2n w = n.

Definition mod64 (z : Z) : nat := Z.to_nat (z mod Int64.modulus).

Definition add_n (n m : nat) : nat := mod64 (Z.of_nat n + Z.of_nat m).
Definition sub_n (n m : nat) : nat := mod64 (Z.of_nat n - Z.of_nat m).
Definition mul_n (n m : nat) : nat := mod64 (Z.of_nat n * Z.of_nat m).
Definition lit_n (z : Z) : nat := mod64 z.

(** [U64.mod]: no result for a zero divisor. *)
Definition mod_n (n m : nat) : option nat := if decide (m = 0) then None else Some (n `mod` m).

(** [Int64.cmpu] on values. *)
Definition cmp_n (c : comparison) (n m : nat) : bool :=
  match c with
  | Ceq => bool_decide (n = m)
  | Cne => bool_decide (n <> m)
  | Clt => bool_decide (n < m)
  | Cle => bool_decide (n <= m)
  | Cgt => bool_decide (m < n)
  | Cge => bool_decide (m <= n)
  end.

(** The word of a value, as it is written back to a word ([n2w_n]). *)
Definition n2w_n (n : nat) : int64 := Int64.repr (Z.of_nat n).

Section n64.

Local Lemma unsigned_w2n (w : int64) : Int64.unsigned w = Z.of_nat (w2n w).
Proof. by rewrite w2n_unsigned. Qed.

Local Ltac solve_mod :=
  unfold R_n64, mod64, w2n in *; intros; subst;
  rewrite ?Int64.unsigned_repr_eq;
  repeat match goal with w : int64 |- _ =>
    pose proof (Int64.unsigned_range w); generalize dependent w end;
  intros; rewrite ?Z2Nat.id by lia; try reflexivity.

Lemma add_n_R a n b m : R_n64 a n -> R_n64 b m -> R_n64 (Int64.add a b) (add_n n m).
Proof. unfold add_n, Int64.add. solve_mod. Qed.

Lemma sub_n_R a n b m : R_n64 a n -> R_n64 b m -> R_n64 (Int64.sub a b) (sub_n n m).
Proof. unfold sub_n, Int64.sub. solve_mod. Qed.

Lemma mul_n_R a n b m : R_n64 a n -> R_n64 b m -> R_n64 (Int64.mul a b) (mul_n n m).
Proof. unfold mul_n, Int64.mul. solve_mod. Qed.

Lemma lit_n_R z z' : Z_R z z' -> R_n64 (Int64.repr z) (lit_n z').
Proof. intros <-%Z_R_eq. unfold R_n64, lit_n, mod64, w2n. by rewrite Int64.unsigned_repr_eq. Qed.

Lemma ltu_n_R a n b m : R_n64 a n -> R_n64 b m -> bool_R (Int64.ltu a b) (bool_decide (n < m)).
Proof. unfold R_n64. intros <- <-. apply bool_R_of_eq, ltu_nat. Qed.

Lemma w2n_inj a b : w2n a = w2n b -> a = b.
Proof.
  unfold w2n. intros H. pose proof (Int64.unsigned_range a). pose proof (Int64.unsigned_range b).
  rewrite <- (Int64.repr_unsigned a), <- (Int64.repr_unsigned b). f_equal. lia.
Qed.

Lemma eq_n_R a n b m : R_n64 a n -> R_n64 b m -> bool_R (Int64.eq a b) (bool_decide (n = m)).
Proof.
  unfold R_n64. intros <- <-. apply bool_R_of_eq.
  destruct (Int64.eq a b) eqn:E; symmetry.
  - apply Int64.same_if_eq in E. subst. by apply bool_decide_eq_true_2.
  - apply bool_decide_eq_false_2. intros Hw%w2n_inj. subst. by rewrite Int64.eq_true in E.
Qed.

Lemma cmpu_n_R c c' a n b m :
  comparison_R c c' -> R_n64 a n -> R_n64 b m -> bool_R (Int64.cmpu c a b) (cmp_n c' n m).
Proof.
  intros Hc Ha Hb. pose proof (bool_R_eq _ _ (eq_n_R _ _ _ _ Ha Hb)) as He.
  unfold R_n64 in *. subst. apply bool_R_of_eq.
  destruct Hc; cbn [Int64.cmpu cmp_n]; rewrite ?He, ?ltu_nat;
    repeat case_bool_decide; cbn; first [reflexivity | lia].
Qed.

Lemma mod_n_R a n b m :
  R_n64 a n -> R_n64 b m -> option_R _ _ R_n64 (U64.mod a b) (mod_n n m).
Proof.
  unfold R_n64. intros <- <-. unfold U64.mod, mod_n.
  destruct (Int64.eq b Int64.zero) eqn:E.
  - apply Int64.same_if_eq in E. subst. rewrite decide_True by done. constructor.
  - rewrite decide_False.
    2: { intros Hz. rewrite (w2n_inj b Int64.zero) in E by done. by rewrite Int64.eq_true in E. }
    constructor. apply w2n_modu. intros Hz. rewrite (w2n_inj b Int64.zero) in E by done.
    by rewrite Int64.eq_true in E.
Qed.

(** Back to a word: the word itself. *)
Lemma n2w_n_eq a n : R_n64 a n -> a = n2w_n n.
Proof. unfold R_n64, n2w_n. intros <-. rewrite w2n_unsigned. symmetry. apply Int64.repr_unsigned. Qed.

(** Removing the modulus, when the result is known to be in range. *)
Lemma add_n_small n m : (Z.of_nat (n + m) < Int64.modulus)%Z -> add_n n m = n + m.
Proof. intros H. unfold add_n, mod64. rewrite Z.mod_small by lia. lia. Qed.

Lemma sub_n_small n m : m <= n -> (Z.of_nat n < Int64.modulus)%Z -> sub_n n m = n - m.
Proof. intros ? H. unfold sub_n, mod64. rewrite Z.mod_small by lia. lia. Qed.

Lemma mul_n_small n m : (Z.of_nat (n * m) < Int64.modulus)%Z -> mul_n n m = n * m.
Proof. intros H. unfold mul_n, mod64. rewrite Z.mod_small by lia. lia. Qed.

Lemma lit_n_small z : (0 <= z < Int64.modulus)%Z -> lit_n z = Z.to_nat z.
Proof. intros H. unfold lit_n, mod64. by rewrite Z.mod_small. Qed.

Lemma R_n64_lt_modulus a n : R_n64 a n -> (Z.of_nat n < Int64.modulus)%Z.
Proof. unfold R_n64. intros <-. rewrite w2n_unsigned. apply Int64.unsigned_range. Qed.

End n64.

(** ** 32-bit numbers *)

Definition w2n32 (x : int) : nat := Z.to_nat (Int.unsigned x).

Definition R_n32 (x : int) (n : nat) : Type := w2n32 x = n.

Definition mod32 (z : Z) : nat := Z.to_nat (z mod Int.modulus).
Definition sub_n32 (n m : nat) : nat := mod32 (Z.of_nat n - Z.of_nat m).
Definition lit_n32 (z : Z) : nat := mod32 z.

Lemma sub_n32_R a n b m : R_n32 a n -> R_n32 b m -> R_n32 (Int.sub a b) (sub_n32 n m).
Proof.
  unfold R_n32, w2n32, sub_n32, mod32. intros <- <-. unfold Int.sub.
  rewrite Int.unsigned_repr_eq. pose proof (Int.unsigned_range a). pose proof (Int.unsigned_range b).
  rewrite !Z2Nat.id by lia. reflexivity.
Qed.

Lemma lit_n32_R z z' : Z_R z z' -> R_n32 (Int.repr z) (lit_n32 z').
Proof. intros <-%Z_R_eq. unfold R_n32, w2n32, lit_n32, mod32. by rewrite Int.unsigned_repr_eq. Qed.

Lemma w2n32_inj a b : w2n32 a = w2n32 b -> a = b.
Proof.
  unfold w2n32. intros H. pose proof (Int.unsigned_range a). pose proof (Int.unsigned_range b).
  rewrite <- (Int.repr_unsigned a), <- (Int.repr_unsigned b). f_equal. lia.
Qed.

Lemma ne_n32_R a n b m :
  R_n32 a n -> R_n32 b m -> bool_R (Int.cmpu Cne a b) (bool_decide (n <> m)).
Proof.
  unfold R_n32. intros <- <-. apply bool_R_of_eq. cbn [Int.cmpu].
  destruct (Int.eq a b) eqn:E; cbn; symmetry.
  - apply Int.same_if_eq in E. subst. apply bool_decide_eq_false_2. intros H. by apply H.
  - apply bool_decide_eq_true_2. intros Hw%w2n32_inj. subst. by rewrite Int.eq_true in E.
Qed.

(** From 32 to 64 bits: the value is kept. *)
Lemma of_u32_n_R a n : R_n32 a n -> R_n64 (U64.of_u32 a) n.
Proof. unfold R_n32, R_n64, w2n32. intros <-. apply w2n_of_u32. Qed.

(** From 64 to 32 bits: the value modulo [2^32]. *)
Lemma of_u64_n32_R a n : R_n64 a n -> R_n32 (U32.of_u64 a) (mod32 (Z.of_nat n)).
Proof.
  unfold R_n64, R_n32, w2n32, mod32. intros <-. unfold U32.of_u64.
  rewrite Int.unsigned_repr_eq, w2n_unsigned. reflexivity.
Qed.

(** ** Constants *)

Lemma modulus64 : Int64.modulus = 18446744073709551616%Z.
Proof. reflexivity. Qed.

Lemma w2n_n2w_n n : (Z.of_nat n < Int64.modulus)%Z -> w2n (n2w_n n) = n.
Proof.
  intros H. unfold w2n, n2w_n. rewrite Int64.unsigned_repr; [lia|].
  unfold Int64.max_unsigned. lia.
Qed.
