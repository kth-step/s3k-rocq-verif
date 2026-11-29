From stdpp Require Import prelude.
From compcert Require Import Integers.
From Stdlib Require Import ZifyClasses ZifyInst.
From S3K.Verif.Lib Require Import Word.

(** * Words for [lia]

Zify instances that let [lia] reason about unsigned 64-bit words: a word is
its value [Int64.unsigned w], in [0, 2^64); equality of words is equality of
values; [w2n] is the value as a natural number; additions and subtractions are
exact modulo [2^64]; [Int64.repr z] is [z] modulo [2^64]. [word_lia] is [lia]
with the division equations of these modulos, so that it can show that a sum
does not wrap from the bounds in the context.

Constants of a program get their values through their own [CstOp] instances,
declared with [Add Zify CstOp] (see [Barocq.words] in [Gen]). Generic: nothing
here depends on a particular Barocq program. *)

Local Open Scope Z_scope.

(** The modulus as a literal: [lia] does not compute [Int64.modulus]. *)
Lemma int64_unsigned_range (w : int64) : 0 <= Int64.unsigned w < 18446744073709551616.
Proof. apply Int64.unsigned_range. Qed.

#[global] Instance Inj_int64_Z : InjTyp int64 Z :=
  mkinj _ _ Int64.unsigned (fun z => 0 <= z < 18446744073709551616) int64_unsigned_range.
Add Zify InjTyp Inj_int64_Z.

(** [Int64.unsigned] itself, for statements in [Z]: Zify does not otherwise
look inside [Int64.unsigned t]. *)
#[global] Instance Op_int64_unsigned : UnOp Int64.unsigned :=
  mkuop _ _ _ _ Int64.unsigned Inj_int64_Z Inj_Z_Z (fun z => z) (fun _ => eq_refl).
Add Zify UnOp Op_int64_unsigned.

(** CompCert's constants of the word size, as statements use them. *)
#[global] Instance Op_int64_modulus : CstOp Int64.modulus :=
  mkcst _ _ Int64.modulus Inj_Z_Z 18446744073709551616 eq_refl.
Add Zify CstOp Op_int64_modulus.
#[global] Instance Op_int64_max_unsigned : CstOp Int64.max_unsigned :=
  mkcst _ _ Int64.max_unsigned Inj_Z_Z 18446744073709551615 eq_refl.
Add Zify CstOp Op_int64_max_unsigned.

Lemma int64_eq_unsigned (a b : int64) : a = b <-> Int64.unsigned a = Int64.unsigned b.
Proof.
  split; [by intros -> |].
  intros H. rewrite <- (Int64.repr_unsigned a), <- (Int64.repr_unsigned b). by f_equal.
Qed.
#[global] Instance Op_int64_eq : BinRel (@eq int64) :=
  mkbrel _ _ (@eq int64) Inj_int64_Z (@eq Z) int64_eq_unsigned.
Add Zify BinRel Op_int64_eq.

#[global] Instance Op_int64_zero : CstOp Int64.zero := mkcst _ _ Int64.zero Inj_int64_Z 0 eq_refl.
Add Zify CstOp Op_int64_zero.
#[global] Instance Op_int64_one : CstOp Int64.one := mkcst _ _ Int64.one Inj_int64_Z 1 eq_refl.
Add Zify CstOp Op_int64_one.

Lemma unsigned_repr_mod (z : Z) : Int64.unsigned (Int64.repr z) = z mod 18446744073709551616.
Proof. apply Int64.unsigned_repr_eq. Qed.
#[global] Instance Op_int64_repr : UnOp Int64.repr :=
  mkuop _ _ _ _ Int64.repr Inj_Z_Z Inj_int64_Z (fun z => z mod 18446744073709551616) unsigned_repr_mod.
Add Zify UnOp Op_int64_repr.

Lemma unsigned_add_mod (a b : int64) :
  Int64.unsigned (Int64.add a b) = (Int64.unsigned a + Int64.unsigned b) mod 18446744073709551616.
Proof. apply Int64.unsigned_repr_eq. Qed.
#[global] Instance Op_int64_add : BinOp Int64.add :=
  mkbop _ _ _ _ _ _ Int64.add Inj_int64_Z Inj_int64_Z Inj_int64_Z
    (fun x y => (x + y) mod 18446744073709551616) unsigned_add_mod.
Add Zify BinOp Op_int64_add.

Lemma unsigned_sub_mod (a b : int64) :
  Int64.unsigned (Int64.sub a b) = (Int64.unsigned a - Int64.unsigned b) mod 18446744073709551616.
Proof. apply Int64.unsigned_repr_eq. Qed.
#[global] Instance Op_int64_sub : BinOp Int64.sub :=
  mkbop _ _ _ _ _ _ Int64.sub Inj_int64_Z Inj_int64_Z Inj_int64_Z
    (fun x y => (x - y) mod 18446744073709551616) unsigned_sub_mod.
Add Zify BinOp Op_int64_sub.

#[global] Instance Op_w2n : UnOp w2n :=
  mkuop _ _ _ _ w2n Inj_int64_Z Inj_nat_Z (fun z => z) w2n_unsigned.
Add Zify UnOp Op_w2n.

(** ** 32-bit words

Only their ranges and CompCert's constants of their size, for the premises of
[Int.unsigned_repr] (e.g. PMP slots). *)

Lemma int_unsigned_range (w : int) : 0 <= Int.unsigned w < 4294967296.
Proof. apply Int.unsigned_range. Qed.

#[global] Instance Inj_int_Z : InjTyp int Z :=
  mkinj _ _ Int.unsigned (fun z => 0 <= z < 4294967296) int_unsigned_range.
Add Zify InjTyp Inj_int_Z.
#[global] Instance Op_int_unsigned : UnOp Int.unsigned :=
  mkuop _ _ _ _ Int.unsigned Inj_int_Z Inj_Z_Z (fun z => z) (fun _ => eq_refl).
Add Zify UnOp Op_int_unsigned.
#[global] Instance Op_int_modulus : CstOp Int.modulus :=
  mkcst _ _ Int.modulus Inj_Z_Z 4294967296 eq_refl.
Add Zify CstOp Op_int_modulus.
#[global] Instance Op_int_max_unsigned : CstOp Int.max_unsigned :=
  mkcst _ _ Int.max_unsigned Inj_Z_Z 4294967295 eq_refl.
Add Zify CstOp Op_int_max_unsigned.

(** [lia] on words: Zify, then the division equations of the modulos, then
[lia]. Local to the callers, so that other uses of [lia] are not affected. *)
Ltac word_lia := zify; Z.to_euclidean_division_equations; lia.

(** ** Normalization

Addition of words that does not wrap is addition of their values, and the same
for subtraction. [word_lia] knows it; as rewriting lemmas, they put values
computed by the implementation in the form of the specification's, so that
they match syntactically (e.g. indices of updated tables). Their premises are
stated with [w2n]: Zify does not translate [Int64.unsigned c] for a closed word
[c] in a statement in [Z]. *)

Lemma w2n_add (a b : int64) :
  Z.of_nat (w2n a + w2n b) <= Int64.max_unsigned ->
  w2n (Int64.add a b) = (w2n a + w2n b)%nat.
Proof. intros. word_lia. Qed.

Lemma w2n_sub (a b : int64) :
  (w2n b <= w2n a)%nat -> w2n (Int64.sub a b) = (w2n a - w2n b)%nat.
Proof. intros. word_lia. Qed.

(** ** Smoke tests *)

Goal forall (i n s : int64) (l : nat),
  (w2n i + w2n n <= w2n s)%nat -> (w2n s <= 64)%nat -> l = w2n s -> (w2n (Int64.add i n) <= l)%nat.
Proof. intros. word_lia. Qed.
Goal forall a b : int64, (w2n b < w2n a)%nat -> Int64.sub a b <> Int64.zero.
Proof. intros. word_lia. Qed.
Goal forall a b : int64, (w2n b <= w2n a)%nat -> w2n (Int64.sub a b) = (w2n a - w2n b)%nat.
Proof. intros. word_lia. Qed.
Goal forall w : int64, w <> Int64.zero -> (0 < w2n w)%nat.
Proof. intros. word_lia. Qed.
Goal forall a b : int64, (w2n a + w2n b <= 64)%nat ->
  Int64.unsigned a + Int64.unsigned b <= Int64.max_unsigned.
Proof. intros. word_lia. Qed.
Goal forall a b c : int64, (w2n a + w2n c <= 64)%nat -> (w2n b <= w2n c)%nat ->
  Int64.unsigned a + Int64.unsigned (Int64.sub c b) <= Int64.max_unsigned.
Proof. intros. word_lia. Qed.
Goal forall (w : int64) (s : int), (w2n w <= 8)%nat ->
  0 <= Int64.unsigned w <= Int.max_unsigned /\ 0 <= Int.unsigned s <= Int.max_unsigned.
Proof. intros. word_lia. Qed.
Goal forall w : int64, w2n w <> 0%nat -> w2n (Int64.sub w (Int64.repr 1)) = (w2n w - 1)%nat.
Proof. intros. word_lia. Qed.
