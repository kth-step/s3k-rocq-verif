From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util cap.
From S3K.Verif Require Import Wp Abs.

(** * Abstraction of concrete capability tables

Concrete capabilities of every kind (monitor, time slice, memory) share a
header (owner, free extent, size) and differ in their data. A [CapRepr]
instance tells how to read the header and the abstract data off a concrete
capability record; abstraction, invariant and commuting lemmas are then
generic. *)

Class CapRepr (B A : Type) := {
  cr_owner : B -> int64;
  cr_free : B -> int64;
  cr_size : B -> int64;
  cr_data : B -> A;
}.

Section CapAbs.

Context {B A : Type} `{!CapRepr B A}.

(** ** Abstraction *)

(** A slot with no free extent is empty, as in HOL's [wmon_cap_abs]. *)
Definition cap_abs (b : B) : option (cap_t A) :=
  if Int64.eq (cr_free b) Int64.zero then None
  else Some {| cowner := id_abs (cr_owner b);
               cfree := w2n (cr_free b);
               csize := w2n (cr_size b);
               cdata := cr_data b |}.

Definition cap_table_abs (t : list B) : cap_table_t A := array_abs cap_abs t.

(** ** Invariant *)

Record cap_wf (sz : int64) (t : list B) : Prop := {
  cap_wf_len : length t = w2n sz;
  cap_wf_empty : forall i b, t !! i = Some b ->
    cr_free b = Int64.zero -> cr_owner b = Int64.zero;
  (* The following follow from HOL's [ctable_wf] ([cap_get_bound] and nesting). *)
  cap_wf_free_le : forall i b, t !! i = Some b -> w2n (cr_free b) <= w2n (cr_size b);
  cap_wf_range : forall i b, t !! i = Some b -> cr_free b <> Int64.zero ->
    i + w2n (cr_size b) <= length t;
  cap_wf_child : forall i b bj, t !! i = Some b -> cr_free b <> Int64.zero ->
    w2n (cr_free b) < w2n (cr_size b) ->
    t !! (i + w2n (cr_free b)) = Some bj -> cr_free bj <> Int64.zero ->
    w2n (cr_free b) + w2n (cr_free bj) <= w2n (cr_size b);
}.

(** ** Slots *)

Lemma cap_abs_empty b : cr_free b = Int64.zero -> cap_abs b = None.
Proof. unfold cap_abs. intros ->. done. Qed.

(** A non-empty slot is the capability given by its fields. *)
Lemma cap_abs_nonempty b :
  cr_free b <> Int64.zero ->
  cap_abs b = Some {| cowner := id_abs (cr_owner b);
                      cfree := w2n (cr_free b);
                      csize := w2n (cr_size b);
                      cdata := cr_data b |}.
Proof. intros Hne. unfold cap_abs. by rewrite eq_dec_bool, bool_decide_eq_false_2. Qed.

(** A non-empty slot and its abstract capability. *)
Lemma cap_abs_Some b c :
  cap_abs b = Some c ->
  cr_free b <> Int64.zero /\
  c = {| cowner := id_abs (cr_owner b);
         cfree := w2n (cr_free b);
         csize := w2n (cr_size b);
         cdata := cr_data b |}.
Proof.
  unfold cap_abs. destruct (Int64.eq _ _) eqn:E; [done|].
  rewrite eq_dec_bool in E; apply bool_decide_eq_false_1 in E.
  by intros [= <-].
Qed.

(** A slot owned by a valid identifier is not empty, by the invariant. *)
Lemma cap_abs_owned sz t i b o :
  cap_wf sz t -> t !! i = Some b -> id_abs (cr_owner b) = Some o ->
  exists c, cap_abs b = Some c /\ c.(cowner) = Some o.
Proof.
  intros Hwf Hb Ho. unfold cap_abs.
  destruct (Int64.eq _ _) eqn:Hfree.
  - rewrite eq_dec_bool in Hfree; apply bool_decide_eq_true_1 in Hfree.
    rewrite (cap_wf_empty _ _ Hwf _ _ Hb Hfree), id_abs_zero in Ho. done.
  - by eexists.
Qed.

(** Changing only the owner of a non-empty slot changes only the abstract owner. *)
Lemma cap_abs_set_owner b b' c :
  cap_abs b = Some c ->
  cr_free b' = cr_free b -> cr_size b' = cr_size b -> cr_data b' = cr_data b ->
  cap_abs b' = Some (c <| (@cowner A) := id_abs (cr_owner b') |>).
Proof.
  intros Hc Hf Hs Hd. destruct (cap_abs_Some _ _ Hc) as [Hne ->].
  unfold cap_abs. rewrite Hf, Hs, Hd, eq_dec_bool, bool_decide_eq_false_2 by done.
  done.
Qed.

(** Changing only the free extent, to a non-zero one, changes only the abstract one. *)
Lemma cap_abs_set_free b b' c :
  cap_abs b = Some c -> cr_free b' <> Int64.zero ->
  cr_owner b' = cr_owner b -> cr_size b' = cr_size b -> cr_data b' = cr_data b ->
  cap_abs b' = Some (c <| (@cfree A) := w2n (cr_free b') |>).
Proof.
  intros Hc Hne' Ho Hs Hd. destruct (cap_abs_Some _ _ Hc) as [Hne ->].
  unfold cap_abs. rewrite Ho, Hs, Hd, eq_dec_bool, bool_decide_eq_false_2 by done.
  done.
Qed.

(** ** Tables *)

(** Authorization on the abstract table follows the usual concrete check:
the slot exists and its owner word matches. *)
Lemma cap_owner_get_abs t o ob i :
  id_abs ob = Some o ->
  cap_owner_get (cap_table_abs t) o i =
  match t !! i with
  | Some b => if Int64.eq (cr_owner b) ob then cap_abs b else None
  | None => None
  end.
Proof.
  intros Hob.
  unfold cap_owner_get, cap_get, cap_table_abs.
  (* [setoid_rewrite]: the lookup is typed at [cap_table_t], not [list]. *)
  setoid_rewrite array_abs_lookup.
  destruct (t !! i) as [b|]; [|done]; simpl.
  rewrite (eq_dec_bool (cr_owner b)).
  unfold cap_abs.
  destruct (Int64.eq (cr_free b) Int64.zero); simpl.
  - (* empty slot: abstractly absent whoever the owner word is *)
    by case_bool_decide.
  - case_decide as Hown; case_bool_decide as Heq; try done.
    + exfalso. apply Heq. by apply (id_abs_inj _ _ _ Hob).
    + exfalso. apply Hown. by apply (id_abs_inj _ _ _ Hob).
Qed.

(** An authorized capability is owned by the process it was authorized for. *)
Lemma cap_owner_get_owner (τ : cap_table_t A) o i c :
  cap_owner_get τ o i = Some c -> c.(cowner) = Some o.
Proof.
  unfold cap_owner_get. destruct (cap_get τ i) as [[ci|]|]; try done.
  case_decide; [|done]. by intros [= <-].
Qed.

(** Abstract lookups are abstractions of concrete lookups. *)
Lemma cap_get_abs t i : cap_get (cap_table_abs t) i = cap_abs <$> t !! i.
Proof. unfold cap_get, cap_table_abs. apply array_abs_lookup. Qed.

Lemma cap_table_abs_size t : ctable_size (cap_table_abs t) = length t.
Proof. apply array_abs_length. Qed.

Lemma cap_table_abs_insert t i b :
  cap_table_abs (<[ i := b ]> t) = <[ i := cap_abs b ]> (cap_table_abs t).
Proof. apply array_abs_insert. Qed.

End CapAbs.
