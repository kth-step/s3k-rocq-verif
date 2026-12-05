From stdpp Require Import prelude.
From compcert Require Import Integers.
From BarocqComp Require Import Intop.
From Stdlib Require Import ZifyClasses ZifyInst ZifyNat.
From S3K.Verif.Lib Require Import Word.

(** * Words for [lia]

Zify instances that let [lia] reason about unsigned 64-bit words: a word is
its value [Int64.unsigned w], in [0, 2^64); equality of words is equality of
values; [w2n] is the value as a natural number; additions and subtractions are
exact modulo [2^64]; [Int64.repr z] is [z] modulo [2^64]. Division and modulo
of natural numbers are those of their values ([ZifyNat]). [word_lia] is [lia]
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

Their ranges and CompCert's constants of their size, equality, [Int.repr],
subtraction, and the conversions from and to 64-bit words. Their values as
natural numbers are [Z.to_nat (Int.unsigned s)]. *)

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

Lemma int_eq_unsigned (a b : int) : a = b <-> Int.unsigned a = Int.unsigned b.
Proof.
  split; [by intros -> |].
  intros H. rewrite <- (Int.repr_unsigned a), <- (Int.repr_unsigned b). by f_equal.
Qed.
#[global] Instance Op_int_eq : BinRel (@eq int) :=
  mkbrel _ _ (@eq int) Inj_int_Z (@eq Z) int_eq_unsigned.
Add Zify BinRel Op_int_eq.

#[global] Instance Op_int_zero : CstOp Int.zero := mkcst _ _ Int.zero Inj_int_Z 0 eq_refl.
Add Zify CstOp Op_int_zero.

Lemma int_unsigned_repr_mod (z : Z) : Int.unsigned (Int.repr z) = z mod 4294967296.
Proof. apply Int.unsigned_repr_eq. Qed.
#[global] Instance Op_int_repr : UnOp Int.repr :=
  mkuop _ _ _ _ Int.repr Inj_Z_Z Inj_int_Z (fun z => z mod 4294967296) int_unsigned_repr_mod.
Add Zify UnOp Op_int_repr.

Lemma int_unsigned_sub_mod (a b : int) :
  Int.unsigned (Int.sub a b) = (Int.unsigned a - Int.unsigned b) mod 4294967296.
Proof. apply Int.unsigned_repr_eq. Qed.
#[global] Instance Op_int_sub : BinOp Int.sub :=
  mkbop _ _ _ _ _ _ Int.sub Inj_int_Z Inj_int_Z Inj_int_Z
    (fun x y => (x - y) mod 4294967296) int_unsigned_sub_mod.
Add Zify BinOp Op_int_sub.

(** Conversions between 32-bit and 64-bit words. *)
Lemma unsigned_u32_of_u64 (x : int64) :
  Int.unsigned (U32.of_u64 x) = Int64.unsigned x mod 4294967296.
Proof. apply Int.unsigned_repr_eq. Qed.
#[global] Instance Op_u32_of_u64 : UnOp U32.of_u64 :=
  mkuop _ _ _ _ U32.of_u64 Inj_int64_Z Inj_int_Z (fun z => z mod 4294967296) unsigned_u32_of_u64.
Add Zify UnOp Op_u32_of_u64.

Lemma unsigned_u64_of_u32 (x : int) :
  Int64.unsigned (U64.of_u32 x) = Int.unsigned x mod 18446744073709551616.
Proof. apply Int64.unsigned_repr_eq. Qed.
#[global] Instance Op_u64_of_u32 : UnOp U64.of_u32 :=
  mkuop _ _ _ _ U64.of_u32 Inj_int_Z Inj_int64_Z (fun z => z mod 18446744073709551616) unsigned_u64_of_u32.
Add Zify UnOp Op_u64_of_u32.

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

(** The same on 32-bit words, whose values are [Z.to_nat (Int.unsigned s)]; and
a 64-bit word that fits keeps its value as a 32-bit word. The premise is stated
in [Z]: in [nat], [Z.to_nat Int.max_unsigned] is a numeral of 2^32 successors,
which tactics such as [done] would compute while trying the premise. *)
Lemma int_unsigned_sub_nat (a b : int) :
  (Z.to_nat (Int.unsigned b) <= Z.to_nat (Int.unsigned a))%nat ->
  Z.to_nat (Int.unsigned (Int.sub a b)) = (Z.to_nat (Int.unsigned a) - Z.to_nat (Int.unsigned b))%nat.
Proof. intros. word_lia. Qed.

Lemma u32_of_u64_nat (w : int64) :
  (Int64.unsigned w <= Int.max_unsigned)%Z -> Z.to_nat (Int.unsigned (U32.of_u64 w)) = w2n w.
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
Goal forall s : int, s <> Int.repr 0 -> (Z.to_nat (Int.unsigned s) <= 8)%nat ->
  (w2n (U64.of_u32 (Int.sub s (Int.repr 1))) < 8)%nat.
Proof. intros. word_lia. Qed.
Goal forall w : int64, w = Int64.repr 0 -> Int.unsigned (U32.of_u64 w) = 0.
Proof. intros. word_lia. Qed.
