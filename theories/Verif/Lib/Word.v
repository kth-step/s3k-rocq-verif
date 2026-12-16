From stdpp Require Import prelude.
From compcert Require Coqlib.
From compcert Require Import Integers.
From BarocqComp Require Import Intop.

(** * Machine words

Lemmas about Barocq's machine integers: their values as natural numbers, and
comparisons and arithmetic on words restated on those values. Generic: nothing
here depends on a particular Barocq program. *)

(** ** Words as natural numbers *)

(** Barocq arrays are indexed by [usize]. *)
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

(** And so does a 32-bit index. *)
Lemma usize_to_nat_of_u32 (i : int) :
  usize_to_nat (USIZE.of_u32 i) = Z.to_nat (Int.unsigned i).
Proof.
  unfold usize_to_nat, USIZE.of_u32. f_equal.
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

(** ** 32-bit words

Comparisons as decisions, as for 64-bit words. Their values are
[Z.to_nat (Int.unsigned s)]; a 32-bit word converted to 64 bits keeps it. *)

#[export] Instance int_eq_dec : EqDecision int := Int.eq_dec.

Lemma int_eq_dec_bool (a b : int) :
  Int.eq a b = bool_decide (a = b).
Proof.
  destruct (Int.eq a b) eqn:E; symmetry.
  - apply bool_decide_eq_true. by apply Int.same_if_eq.
  - apply bool_decide_eq_false. intros ->. by rewrite Int.eq_true in E.
Qed.

Lemma int_cmpu_ne_eq (a b : int) :
  Int.cmpu Integers.Cne a b = negb (Int.eq a b).
Proof. done. Qed.

Lemma w2n_of_u32 (x : int) : w2n (U64.of_u32 x) = Z.to_nat (Int.unsigned x).
Proof.
  unfold w2n, U64.of_u32. pose proof (Int.unsigned_range x).
  rewrite Int64.unsigned_repr; [done|].
  change Int.modulus with 4294967296%Z in *. change Int64.max_unsigned with 18446744073709551615%Z. lia.
Qed.

(** The values of the small constants of the code. *)
Lemma w2n_repr_0 : w2n (Int64.repr 0) = 0%nat.
Proof. done. Qed.
Lemma w2n_repr_1 : w2n (Int64.repr 1) = 1%nat.
Proof. done. Qed.
Lemma int_unsigned_repr_0 : Z.to_nat (Int.unsigned (Int.repr 0)) = 0%nat.
Proof. done. Qed.
Lemma int_unsigned_repr_1 : Z.to_nat (Int.unsigned (Int.repr 1)) = 1%nat.
Proof. done. Qed.
