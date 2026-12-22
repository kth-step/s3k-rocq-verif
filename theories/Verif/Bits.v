From stdpp Require Import prelude.
From compcert Require Import Coqlib Integers.
From BarocqComp Require Import Intop.
From S3K.ExecSem Require Import util.
From S3K.Verif.Lib Require Import Word Wp WordZify.

(** * Bit fields of machine words

Generic lemmas on the bit-level encodings the implementation uses: flags in a
word, bytes of a word, and the low byte of a word. Proofs go bit by bit
([Int64.same_bits_eq], [Byte.same_bits_eq]). *)

Local Open Scope Z_scope.

(** ** Flags *)

(** Setting flags [m] is clearing and then setting them, as the specification
does ([proc_busy_set], [proc_suspend_set]). *)
Lemma or_clear_set (s m : int64) :
  Int64.or s m = Int64.or (Int64.and s (Int64.not m)) m.
Proof.
  apply Int64.same_bits_eq; intros i Hi.
  rewrite !Int64.bits_or, Int64.bits_and, Int64.bits_not by done.
  by destruct (Int64.testbit s i), (Int64.testbit m i).
Qed.

Lemma or_eq_zero (a b : int64) :
  Int64.or a b = Int64.zero <-> a = Int64.zero /\ b = Int64.zero.
Proof.
  split.
  - intros E. split; apply Int64.same_bits_eq; intros i Hi;
      apply (f_equal (fun x => Int64.testbit x i)) in E;
      rewrite Int64.bits_or, Int64.bits_zero in E by done;
      rewrite Int64.bits_zero; [destruct (Int64.testbit a i) | destruct (Int64.testbit b i)];
      destruct (Int64.testbit _ _); done.
  - intros [-> ->]. apply Int64.or_zero.
Qed.

(** None of the flags [a] and [b] is set iff none of [a | b] is. *)
Lemma and_or_eq_zero (s a b : int64) :
  Int64.and s (Int64.or a b) = Int64.zero <->
  Int64.and s a = Int64.zero /\ Int64.and s b = Int64.zero.
Proof. rewrite Int64.and_or_distrib. apply or_eq_zero. Qed.

(** ** The low byte of a word *)

Lemma int64_to_byte_testbit (x : int64) (k : Z) :
  0 <= k < 8 -> Byte.testbit (int64_to_byte x) k = Int64.testbit x k.
Proof.
  intros Hk. unfold int64_to_byte.
  rewrite Byte.testbit_repr by (change Byte.zwordsize with 8; lia). done.
Qed.

Lemma int64_to_byte_or (a b : int64) :
  int64_to_byte (Int64.or a b) = Byte.or (int64_to_byte a) (int64_to_byte b).
Proof.
  apply Byte.same_bits_eq; intros k Hk. change Byte.zwordsize with 8 in Hk.
  rewrite Byte.bits_or by (change Byte.zwordsize with 8; lia).
  rewrite !int64_to_byte_testbit by done.
  apply Int64.bits_or. change Int64.zwordsize with 64; lia.
Qed.

Lemma int64_to_byte_and (a b : int64) :
  int64_to_byte (Int64.and a b) = Byte.and (int64_to_byte a) (int64_to_byte b).
Proof.
  apply Byte.same_bits_eq; intros k Hk. change Byte.zwordsize with 8 in Hk.
  rewrite Byte.bits_and by (change Byte.zwordsize with 8; lia).
  rewrite !int64_to_byte_testbit by done.
  apply Int64.bits_and. change Int64.zwordsize with 64; lia.
Qed.

Lemma int64_to_byte_repr (z : Z) :
  0 <= z < 256 -> int64_to_byte (Int64.repr z) = Byte.repr z.
Proof.
  intros Hz. unfold int64_to_byte. rewrite Int64.unsigned_repr; [done|].
  word_lia.
Qed.

(** The bits of [255] are the low byte. *)
Lemma testbit_255 (k : Z) : 0 <= k < 64 -> Int64.testbit (Int64.repr 255) k = bool_decide (k < 8).
Proof.
  intros Hk. rewrite Int64.testbit_repr by (change Int64.zwordsize with 64; lia).
  change 255 with (Z.ones 8). rewrite Z.testbit_ones by lia.
  apply Bool.eq_iff_eq_true. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt, bool_decide_eq_true. lia.
Qed.

Lemma int64_to_byte_and_255 (x : int64) :
  int64_to_byte (Int64.and x (Int64.repr 255)) = int64_to_byte x.
Proof.
  apply Byte.same_bits_eq; intros k Hk. change Byte.zwordsize with 8 in Hk.
  rewrite !int64_to_byte_testbit by done.
  rewrite Int64.bits_and, testbit_255 by (change Int64.zwordsize with 64; lia).
  rewrite bool_decide_eq_true_2 by lia. apply andb_true_r.
Qed.

(** A word masked with [255] is zero iff its low byte is. *)
Lemma and_255_eq_zero (x : int64) :
  Int64.and x (Int64.repr 255) = Int64.zero <-> int64_to_byte x = Byte.zero.
Proof.
  split.
  - intros E. rewrite <- int64_to_byte_and_255, E. done.
  - intros E. apply Int64.same_bits_eq; intros k Hk. change Int64.zwordsize with 64 in Hk.
    rewrite Int64.bits_and, testbit_255, Int64.bits_zero by (change Int64.zwordsize with 64; lia).
    destruct (decide (k < 8)).
    + rewrite <- int64_to_byte_testbit, E by lia. by rewrite Byte.bits_zero, andb_false_l.
    + rewrite bool_decide_eq_false_2 by lia. apply andb_false_r.
Qed.

(** Narrowing to 32 bits keeps the low byte. *)
Lemma byte_of_u32_of_u64 (x : int64) :
  Byte.repr (Int.unsigned (U32.of_u64 x)) = int64_to_byte x.
Proof.
  apply Byte.same_bits_eq; intros k Hk. change Byte.zwordsize with 8 in Hk.
  rewrite int64_to_byte_testbit by done.
  unfold U32.of_u64. rewrite Byte.testbit_repr by (change Byte.zwordsize with 8; lia).
  rewrite Int.unsigned_repr_eq, Int.modulus_power. change Int.zwordsize with 32.
  rewrite two_p_equiv, Z.mod_pow2_bits_low by lia. done.
Qed.

(** ** Bytes of a word

Byte [i] of a word [w], as the PMP configuration register stores the
configuration byte of entry [i]. *)

Definition byte_at (w : int64) (i : nat) : byte :=
  int64_to_byte (Int64.shru w (Int64.repr (8 * Z.of_nat i))).

Lemma byte_at_testbit (w : int64) (i : nat) (k : Z) :
  (i < 8)%nat -> 0 <= k < 8 -> Byte.testbit (byte_at w i) k = Int64.testbit w (k + 8 * Z.of_nat i).
Proof.
  intros Hi Hk. unfold byte_at. rewrite int64_to_byte_testbit by done.
  rewrite Int64.bits_shru by (change Int64.zwordsize with 64; lia).
  rewrite Int64.unsigned_repr by word_lia.
  change Int64.zwordsize with 64. destruct (zlt _ _); [done | lia].
Qed.

(** The mask of byte [j], and the word with byte [j] set to the low byte of [b]. *)
Definition byte_mask (j : nat) : int64 :=
  Int64.shl (Int64.repr 255) (Int64.repr (8 * Z.of_nat j)).

Lemma testbit_byte_mask (j : nat) (p : Z) :
  (j < 8)%nat -> 0 <= p < 64 ->
  Int64.testbit (byte_mask j) p = bool_decide (8 * Z.of_nat j <= p < 8 * Z.of_nat j + 8).
Proof.
  intros Hj Hp. unfold byte_mask.
  rewrite Int64.bits_shl by (change Int64.zwordsize with 64; lia).
  rewrite Int64.unsigned_repr by word_lia.
  destruct (zlt _ _).
  - rewrite bool_decide_eq_false_2 by lia. done.
  - rewrite testbit_255 by lia. apply bool_decide_ext. lia.
Qed.

Lemma byte_at_clear (w : int64) (i j : nat) :
  (i < 8)%nat -> (j < 8)%nat ->
  byte_at (Int64.and w (Int64.not (byte_mask j))) i =
  if decide (i = j) then Byte.zero else byte_at w i.
Proof.
  intros Hi Hj. apply Byte.same_bits_eq; intros k Hk. change Byte.zwordsize with 8 in Hk.
  rewrite byte_at_testbit by done.
  rewrite Int64.bits_and, Int64.bits_not, testbit_byte_mask by (change Int64.zwordsize with 64; lia).
  destruct (decide (i = j)) as [->|Hne].
  - rewrite Byte.bits_zero, bool_decide_eq_true_2 by lia. apply andb_false_r.
  - rewrite byte_at_testbit by done.
    rewrite bool_decide_eq_false_2 by (intros ?; apply Hne; lia). apply andb_true_r.
Qed.

Lemma byte_at_set (w b : int64) (i j : nat) :
  (i < 8)%nat -> (j < 8)%nat ->
  byte_at (Int64.or (Int64.and w (Int64.not (byte_mask j)))
                    (Int64.shl (Int64.and b (Int64.repr 255)) (Int64.repr (8 * Z.of_nat j)))) i =
  if decide (i = j) then int64_to_byte b else byte_at w i.
Proof.
  intros Hi Hj. apply Byte.same_bits_eq; intros k Hk. change Byte.zwordsize with 8 in Hk.
  rewrite byte_at_testbit by done.
  rewrite Int64.bits_or, Int64.bits_and, Int64.bits_not, testbit_byte_mask
    by (change Int64.zwordsize with 64; lia).
  rewrite Int64.bits_shl by (change Int64.zwordsize with 64; lia).
  rewrite Int64.unsigned_repr by word_lia.
  destruct (decide (i = j)) as [->|Hne].
  - rewrite bool_decide_eq_true_2 by lia. rewrite andb_false_r. cbn [orb].
    destruct (zlt _ _); [lia|].
    rewrite Int64.bits_and, testbit_255 by (change Int64.zwordsize with 64; lia).
    rewrite bool_decide_eq_true_2 by lia. rewrite andb_true_r.
    rewrite int64_to_byte_testbit by done. f_equal. lia.
  - rewrite bool_decide_eq_false_2 by (intros ?; apply Hne; lia). rewrite andb_true_r.
    rewrite byte_at_testbit by done.
    destruct (zlt _ _); [by rewrite orb_false_r|].
    rewrite Int64.bits_and, testbit_255 by (change Int64.zwordsize with 64; lia).
    rewrite bool_decide_eq_false_2 by (intros ?; apply Hne; lia).
    by rewrite andb_false_r, orb_false_r.
Qed.

(** Byte [i] is zero iff the word shifted by [8 i] and masked with [255] is. *)
Lemma byte_at_eq_zero (w : int64) (i : nat) :
  Int64.and (Int64.shru w (Int64.repr (8 * Z.of_nat i))) (Int64.repr 255) = Int64.zero <->
  byte_at w i = Byte.zero.
Proof. apply and_255_eq_zero. Qed.

(** The shift of byte [j] as the implementation computes it, [j << 3]. *)
Lemma shl_3 (j : int64) :
  (w2n j < 8)%nat -> Int64.shl j (Int64.repr 3) = Int64.repr (8 * Z.of_nat (w2n j)).
Proof.
  intros Hj. unfold w2n, w2n_int64 in *.
  rewrite Int64.shl_mul_two_p, Int64.unsigned_repr by word_lia.
  change (two_p 3) with 8. unfold Int64.mul.
  rewrite (Int64.unsigned_repr 8) by word_lia.
  rewrite Z2Nat.id by (pose proof (Int64.unsigned_range j); lia). f_equal. lia.
Qed.

(** A permission argument of three bits, on its low byte and on the masked
word. *)
Lemma and_7_low_byte (x : int64) :
  int64_to_byte x &₈ Byte.repr 7 = int64_to_byte x ->
  Int64.and (Int64.and x (Int64.repr 255)) (Int64.repr 7) = Int64.and x (Int64.repr 255).
Proof.
  intros E. apply Int64.same_bits_eq; intros k Hk. change Int64.zwordsize with 64%Z in Hk.
  rewrite !Int64.bits_and, testbit_255 by (change Int64.zwordsize with 64%Z; lia).
  destruct (decide (k < 8)%Z) as [Hlt|Hge].
  - rewrite bool_decide_eq_true_2 by lia.
    apply (f_equal (fun c => Byte.testbit c k)) in E.
    rewrite Byte.bits_and, int64_to_byte_testbit in E by (change Byte.zwordsize with 8%Z; lia).
    assert (H7 : Int64.testbit (Int64.repr 7) k = Byte.testbit (Byte.repr 7) k).
    { assert (Hk' : (k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7)%Z) by lia.
      intuition subst; reflexivity. }
    rewrite H7, andb_true_r. exact E.
  - rewrite bool_decide_eq_false_2 by lia. by rewrite andb_false_r, andb_false_l.
Qed.
