From stdpp Require Import prelude.
From compcert Require Archi.
From compcert Require Import Integers.

(** * Arithmetic on CompCert machine integers

[rep_lia] and [repr_elim] are copied from [S3K.Verif.gen_tactics]; [rep_lia]
originates in VST. [rep_lia] extends [lia] with the ranges of all machine
integers in the goal and context, and with the values of CompCert's word-size
constants. *)

(** ** rep_lia (from VST) *)

Ltac Zground X :=
  match X with
  | Z0 => idtac
  | Zpos ?y => Zground y
  | Zneg ?y => Zground y
  | xH => idtac
  | xO ?y => Zground y
  | xI ?y => Zground y
  end.

Ltac pose_const_equation X :=
  match goal with
  | H: X = ?Y |- _ => Zground Y
  | _ => let z := eval compute in X in
         match z with context C [Archi.ptr64] =>
           first [
             unify Archi.ptr64 false; let u := context C [false] in
             let u := eval compute in u in change X with u in *
           | unify Archi.ptr64 true; let u := context C [true] in
             let u := eval compute in u in change X with u in * ]
         | _ => change X with z in *
         end
  end.

Ltac perhaps_post_const_equation X :=
  lazymatch goal with
  | H: context [X] |- _ => pose_const_equation X
  | |- context [X] => pose_const_equation X
  | |- _ => idtac
  end.

Ltac pose_const_equations L :=
  match L with
  | ?X :: ?Y => perhaps_post_const_equation X; pose_const_equations Y
  | nil => idtac
  end.

Ltac pose_standard_const_equations :=
  pose_const_equations
    [ Int.zwordsize; Int.modulus; Int.half_modulus; Int.max_unsigned; Int.max_signed; Int.min_signed;
      Int64.zwordsize; Int64.modulus; Int64.half_modulus; Int64.max_unsigned; Int64.max_signed; Int64.min_signed;
      Ptrofs.zwordsize; Ptrofs.modulus; Ptrofs.half_modulus; Ptrofs.max_unsigned; Ptrofs.max_signed; Ptrofs.min_signed;
      Byte.min_signed; Byte.max_signed; Byte.max_unsigned; Byte.modulus ];
  pose_const_equations [Int.wordsize; Int64.wordsize; Ptrofs.wordsize].

Ltac pose_lemma F A L :=
  match type of (L A) with ?T =>
    lazymatch goal with
    | H: T |- _ => fail
    | H: T /\ _ |- _ => fail
    | |- _ => pose proof (L A)
    end
  end.

Ltac pose_lemmas F L :=
  repeat
    match goal with
    | |- context [F ?A] => pose_lemma F A L
    | H: context [F ?A] |- _ => pose_lemma F A L
    end.

Ltac rep_lia_setup :=
  repeat match goal with
  | x := _ : ?T |- _ => lazymatch T with Z => fail | nat => fail | _ => clearbody x end
  end;
  zify;
  pose_lemmas Byte.unsigned Byte.unsigned_range;
  pose_lemmas Byte.signed Byte.signed_range;
  pose_lemmas Int.unsigned Int.unsigned_range;
  pose_lemmas Int.signed Int.signed_range;
  pose_lemmas Int64.unsigned Int64.unsigned_range;
  pose_lemmas Int64.signed Int64.signed_range;
  pose_lemmas Ptrofs.unsigned Ptrofs.unsigned_range;
  pose_standard_const_equations.

Ltac rep_lia := rep_lia_setup; lia.

(** ** Exact word arithmetic *)

(** Replace [unsigned (repr z)] by [z] wherever [rep_lia] shows [z] in range. *)
Ltac repr_elim :=
  repeat match goal with
  | |- context[Int64.unsigned (Int64.repr ?z)] =>
    rewrite (Int64.unsigned_repr z) by rep_lia
  | H : context[Int64.unsigned (Int64.repr ?z)] |- _ =>
    rewrite (Int64.unsigned_repr z) in H by rep_lia
  end.

(** The same, in the goal only: much cheaper when the context has many words
computed by additions, which side conditions rarely need. *)
Ltac repr_elim_goal :=
  repeat match goal with
  | |- context[Int64.unsigned (Int64.repr ?z)] =>
    rewrite (Int64.unsigned_repr z) by rep_lia
  end.

Ltac word_lia_goal :=
  unfold Int64.add, Int64.sub;
  repr_elim_goal;
  rep_lia.

(** The same, with the values [w2n w] of the goal unfolded: the context relates
them to [Int64.unsigned w] linearly (see [w2n_unsigned] in [Wp]). *)
Ltac word_lia_goal_w2n w2n_def :=
  unfold w2n_def;
  word_lia_goal.

(** Solve a linear goal over machine words: expose additions and subtractions
as [repr] of their exact values, remove [repr] where in range, then [rep_lia]. *)
Ltac word_lia :=
  unfold Int64.add, Int64.sub in *;
  repr_elim;
  rep_lia.
