From stdpp Require Import prelude propset.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util config cap exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Import Common Config.
From S3K.Verif.Lib Require Import Word Wp WordZify Abs Rewrite.

Local Open Scope nat_scope.

(** * Abstraction of concrete capability tables *)

(** [B]: Barocq capability type, [A]: abstract capability data type. *)
Class CapRepr (B A : Type) := {
  cr_owner : B -> int64;
  cr_free : B -> int64;
  cr_size : B -> int64;
  cr_data : B -> A;
  (* The empty slot: all fields zero, as [wmon_cap_zero] etc. of HOL4 *)
  cr_zero : B;
  cr_zero_owner : cr_owner cr_zero = Int64.zero;
  cr_zero_free : cr_free cr_zero = Int64.zero;
  cr_zero_size : cr_size cr_zero = Int64.zero;
}.

Section CapAbs.

Context {B A : Type} `{!CapRepr B A}.

(** ** Abstraction *)

(** A slot with cfree 0 is physically deleted and zeroed entirely. *)
Definition cap_abs (b : B) : option (cap_t A) :=
  if Int64.eq (cr_free b) Int64.zero then None
  else Some {| cowner := id_abs (cr_owner b);
               cfree := w2n (cr_free b);
               csize := w2n (cr_size b);
               cdata := cr_data b |}.

Definition cap_table_abs (t : list B) : cap_table_t A := array_abs cap_abs t.

(** ** Slots *)

Lemma cap_abs_empty b : cr_free b = Int64.zero -> cap_abs b = None.
Proof. unfold cap_abs. intros ->. done. Qed.

Lemma cap_abs_nonempty b :
  cr_free b <> Int64.zero ->
  cap_abs b = Some {| cowner := id_abs (cr_owner b);
                      cfree := w2n (cr_free b);
                      csize := w2n (cr_size b);
                      cdata := cr_data b |}.
Proof. intros Hne. unfold cap_abs. by rewrite (proj2 (int64_eq_false _ _) Hne). Qed.

Lemma cap_abs_Some b c :
  cap_abs b = Some c ->
  cr_free b <> Int64.zero /\
  c = {| cowner := id_abs (cr_owner b);
         cfree := w2n (cr_free b);
         csize := w2n (cr_size b);
         cdata := cr_data b |}.
Proof.
  unfold cap_abs. destruct (Int64.eq _ _) eqn:E; [done|].
  apply int64_eq_false in E.
  by intros [= <-].
Qed.

(** ** Tables *)

(** Authorization on the abstract table follows the usual concrete check:
the slot exists and its owner word matches. *)
Lemma cap_owner_get_abs t ob i :
  ob <> Int64.zero ->
  cap_owner_get (cap_table_abs t) (w2n ob - 1) i =
  match t !! i with
  | Some b => if Int64.eq (cr_owner b) ob then cap_abs b else None
  | None => None
  end.
Proof.
  intros Hnz. pose proof (id_abs_nonzero _ Hnz) as Hob.
  unfold cap_owner_get, cap_get, cap_table_abs.
  unfold_defs; rewrite array_abs_lookup.
  destruct (t !! i) as [b|]; [|done]; simpl.
  unfold cap_abs.
  (* an empty slot is abstractly absent whoever the owner word is *)
  destruct (Int64.eq (cr_free b) Int64.zero); simpl; [by case_match|].
  destruct (Int64.eq (cr_owner b) ob) eqn:Heq; [apply int64_eq_true in Heq | apply int64_eq_false in Heq];
    case_decide as Hown; try done.
  - exfalso. apply Hown. by subst ob.
  - exfalso. apply Heq. by apply (id_abs_inj _ _ _ Hob).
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

Lemma id_abs_word w :
  match id_abs w with None => Int64.zero | Some v => nat_to_int64 (S v) end = w.
Proof.
  destruct (id_abs w) as [v|] eqn:E.
  - pose proof (id_abs_Some_nonzero _ _ E) as Hnz. apply unsigned_nonzero in Hnz.
    unfold id_abs in E. destruct (Int64.eq w Int64.zero); [done|]. injection E as <-.
    word_lia.
  - symmetry. by apply id_abs_None.
Qed.


(** The packed header of the fields of a capability, as the specification packs
their abstraction (that of a non-empty capability, [cap_abs_nonempty]). *)
Lemma Types_cap_header_pack_pure owner free size :
  Types_cap_header_pack owner free size =
  cap_header_pack (match id_abs owner with None => Int64.zero | Some v => nat_to_int64 (S v) end)
                  (nat_to_int64 (w2n free)) (nat_to_int64 (w2n size)).
Proof. rewrite id_abs_word. f_equal; word_lia. Qed.

Elpi Barocq.rewrite "pure" Types_cap_header_pack_pure.

Lemma cap_set_insert {A} (l : cap_table_t A) i v : cap_set l (i, v) = <[i := v]> l.
Proof. done. Qed.

Elpi Barocq.rewrite "abs" cap_get_abs.
Elpi Barocq.rewrite "abs" cap_table_abs_size.
Elpi Barocq.rewrite "abs" cap_table_abs_insert.
Elpi Barocq.rewrite "abs" cap_set_insert.
Elpi Barocq.rewrite "cond" cap_abs_empty.
Elpi Barocq.rewrite "cond" cap_abs_nonempty.
