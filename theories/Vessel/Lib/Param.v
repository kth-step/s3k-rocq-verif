From elpi.apps Require Import derive.param2.
From stdpp Require Import prelude.
From BarocqComp Require Import Option.

(** * Parametricity of the building blocks of Barocq programs

Binary parametricity ([derive.param2]) of the types and combinators that
generic versions of Barocq functions are written with: the option monad of
Barocq, booleans, lists, pairs and integer literals. A generic function built
from them and from abstract operations is related to itself at two
instantiations whenever the operations are related ([F_R], derived by
[Elpi derive.param2 F]). Generic: nothing here depends on a particular Barocq
program. *)

Elpi derive.param2 unit.
Elpi derive.param2 bool.
Elpi derive.param2 option.
Elpi derive.param2 list.
Elpi derive.param2 prod.
Elpi derive.param2 positive.
Elpi derive.param2 Z.
Elpi derive.param2 negb.
Elpi derive.param2 andb.
Elpi derive.param2 orb.
Elpi derive.param2 Option.ret.
Elpi derive.param2 Option.bind.
Elpi derive.param2 Option.bind2.

(** ** Relations that are equality *)

Lemma bool_R_of_eq b b' : b = b' -> bool_R b b'.
Proof. intros ->. destruct b'; constructor. Qed.

Lemma bool_R_eq b b' : bool_R b b' -> b = b'.
Proof. by destruct 1. Qed.

Lemma bool_R_refl b : bool_R b b.
Proof. by apply bool_R_of_eq. Qed.

Lemma positive_R_eq p p' : positive_R p p' -> p = p'.
Proof. induction 1; congruence. Qed.

Lemma Z_R_eq z z' : Z_R z z' -> z = z'.
Proof. destruct 1; f_equal; by apply positive_R_eq. Qed.

(** ** Options *)

Lemma option_R_Some_r {A B} (R : A -> B -> Type) m b :
  option_R _ _ R m (Some b) -> { a & ((m = Some a) * R a b)%type }.
Proof.
  intros H. destruct m as [a|]; [|inversion H].
  exists a. split; [done|]. by inversion H.
Qed.

Lemma option_R_None_r {A B} (R : A -> B -> Type) m :
  option_R _ _ R m None -> m = None.
Proof. intros H. by inversion H. Qed.

Lemma option_R_lift {A B} (R : A -> B -> Type) (f : A -> B) m :
  (forall a, R a (f a)) -> option_R _ _ R m (f <$> m).
Proof. intros H. destruct m; constructor; auto. Qed.

(** ** Lists *)

Section list_R.

Context {A B : Type} (R : A -> B -> Type).

Lemma list_R_length t τ : list_R _ _ R t τ -> length t = length τ.
Proof. induction 1; simpl; congruence. Qed.

Lemma list_R_lookup t τ n : list_R _ _ R t τ -> option_R _ _ R (t !! n) (τ !! n).
Proof.
  intros H. revert n. induction H as [|a b Hab t τ _ IH]; intros [|n]; simpl.
  all: try constructor; auto.
Qed.

Lemma list_R_insert t τ n a b :
  list_R _ _ R t τ -> R a b -> list_R _ _ R (<[ n := a ]> t) (<[ n := b ]> τ).
Proof.
  intros H Hab. revert n. induction H as [|a' b' Hab' t τ Ht IH]; intros [|n]; simpl.
  all: constructor; auto.
Qed.

(** A relation that is the graph of a function: the abstract list is the image. *)
Lemma list_R_graph (f : A -> B) t :
  (forall a, R a (f a)) -> list_R _ _ R t (f <$> t).
Proof. intros H. induction t; constructor; auto. Qed.

Lemma list_R_graph_inv (f : A -> B) t τ :
  (forall a b, R a b -> b = f a) -> list_R _ _ R t τ -> τ = f <$> t.
Proof. intros H. induction 1; simpl; f_equal; auto. Qed.

End list_R.

Lemma list_R_map {A B C D} (R : A -> B -> Type) (S : C -> D -> Type) f g t τ :
  (forall a b, R a b -> S (f a) (g b)) ->
  list_R _ _ R t τ -> list_R _ _ S (f <$> t) (g <$> τ).
Proof. intros H. induction 1; constructor; auto. Qed.
