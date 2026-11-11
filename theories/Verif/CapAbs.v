From stdpp Require Import prelude propset.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util cap.
From S3K.Verif Require Import Wp Abs Gen.

(** * Abstraction of concrete capability tables

Concrete capabilities of every kind (monitor, time slice, memory) share a
header (owner, free extent, size) and differ in their data. A [CapRepr]
instance tells how to read the header and the abstract data off a concrete
capability record, and which record is the empty slot; abstraction,
invariant and commuting lemmas are then generic. *)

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

(** A slot with no free extent is empty, as in HOL's [wmon_cap_abs]. *)
Definition cap_abs (b : B) : option (cap_t A) :=
  if Int64.eq (cr_free b) Int64.zero then None
  else Some {| cowner := id_abs (cr_owner b);
               cfree := w2n (cr_free b);
               csize := w2n (cr_size b);
               cdata := cr_data b |}.

Definition cap_table_abs (t : list B) : cap_table_t A := array_abs cap_abs t.

(** ** Invariant

[cap_wf] collects the facts about a concrete table that the refinement proofs
use. It follows from the well-formedness of the abstract table
([ctable_wf]) and [cap_repr_wf], which says what the abstraction forgets: an
empty slot (no free extent) is the zero record ([cap_wf_of_ctable_wf] below). *)

Definition cap_repr_wf (t : list B) : Prop :=
  Forall (fun b => cr_free b = Int64.zero -> b = cr_zero) t.

Record cap_wf (sz : int64) (t : list B) : Prop := {
  cap_wf_len : length t = w2n sz;
  cap_wf_empty : forall i b, t !! i = Some b ->
    cr_free b = Int64.zero -> cr_owner b = Int64.zero;
  (* The following follow from HOL's [ctable_wf] ([cap_get_bound] and nesting). *)
  cap_wf_free_le : forall i b, t !! i = Some b -> w2n (cr_free b) <= w2n (cr_size b);
  (* Every slot, empty or not, is within the table: the fields of a capability
     are bounded by the size of the table, so that their sums do not overflow. *)
  cap_wf_range : forall i b, t !! i = Some b -> i + w2n (cr_size b) <= length t;
  cap_wf_child : forall i b bj, t !! i = Some b -> cr_free b <> Int64.zero ->
    w2n (cr_free b) < w2n (cr_size b) ->
    t !! (i + w2n (cr_free b)) = Some bj -> cr_free bj <> Int64.zero ->
    w2n (cr_free b) + w2n (cr_free bj) <= w2n (cr_size b);
  (* The most recently derived child, if any, is not empty. *)
  cap_wf_child_nonempty : forall i b bj, t !! i = Some b -> cr_free b <> Int64.zero ->
    w2n (cr_free b) < w2n (cr_size b) ->
    t !! (i + w2n (cr_free b)) = Some bj -> cr_free bj <> Int64.zero;
}.

(** The invariant of one table, as the refinement proofs use it: [cap_wf],
[cap_repr_wf], and a property [P] of each non-empty slot, specific to the kind
of capability (e.g. the process a monitor capability controls exists). A read
of the table returns what it says about the slot read. *)
Record ctable_inv (sz : int64) (P : B -> Prop) (t : list B) : Prop := {
  ctable_inv_wf : cap_wf sz t;
  ctable_inv_repr : cap_repr_wf t;
  ctable_inv_slot : forall i b, t !! i = Some b -> cr_free b <> Int64.zero -> P b;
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
  rewrite array_abs_lookup.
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

(** ** Invariant from well-formedness *)

Lemma cap_wf_of_ctable_wf sz t :
  ctable_wf (cap_table_abs t) (w2n sz) -> cap_repr_wf t -> cap_wf sz t.
Proof.
  intros (Hfree & _ & Hsize & Hidx & Hcov & Hsub & Hdisj) Hrepr.
  (* a non-empty slot, its range of indices *)
  assert (Hget : forall i b, t !! i = Some b -> cr_free b <> Int64.zero ->
    cap_get (cap_table_abs t) i = Some (Some {| cowner := id_abs (cr_owner b);
      cfree := w2n (cr_free b); csize := w2n (cr_size b); cdata := cr_data b |})).
  { intros i b Hb Hnz. rewrite cap_get_abs, Hb. cbn. by rewrite cap_abs_nonempty. }
  assert (Hrange : forall i b j, t !! i = Some b -> cr_free b <> Int64.zero ->
    j ∈ cap_range (cap_table_abs t) i <-> i <= j /\ j < i + w2n (cr_size b)).
  { intros i b j Hb Hnz. unfold cap_range. rewrite (Hget _ _ Hb Hnz). by rewrite elem_of_PropSet. }
  rewrite cap_table_abs_size in Hsize, Hidx.
  split.
  - done.
  - intros i b Hb Hz. rewrite (Forall_lookup_1 _ _ _ _ Hrepr Hb Hz). apply cr_zero_owner.
  - intros i b Hb. destruct (decide (cr_free b = Int64.zero)) as [Hz|Hnz].
    + rewrite Hz. unfold w2n. rewrite Int64.unsigned_zero. cbn. lia.
    + specialize (Hfree _ _ (Hget _ _ Hb Hnz)). cbn in Hfree. lia.
  - (* the last index of the range is in the table; an empty slot has none *)
    intros i b Hb. destruct (decide (cr_free b = Int64.zero)) as [Hz|Hnz].
    + rewrite (Forall_lookup_1 _ _ _ _ Hrepr Hb Hz), cr_zero_size.
      apply lookup_lt_Some in Hb. unfold w2n. rewrite Int64.unsigned_zero. cbn. lia.
    + specialize (Hfree _ _ (Hget _ _ Hb Hnz)). cbn in Hfree.
      specialize (Hidx i (i + w2n (cr_size b) - 1)). rewrite (Hrange _ _ _ Hb Hnz) in Hidx. lia.
  - (* the range of the child [j] is within the range of its parent [i] *)
    intros i b bj Hb Hnz Hlt Hbj Hnzj.
    pose proof (Hfree _ _ (Hget _ _ Hbj Hnzj)) as Hfj. cbn in Hfj.
    set (j := i + w2n (cr_free b)) in *.
    assert (Hj : j ∈ cap_range (cap_table_abs t) i) by (rewrite (Hrange _ _ _ Hb Hnz); lia).
    specialize (Hsub _ _ Hj (j + w2n (cr_size bj) - 1)).
    rewrite (Hrange _ _ _ Hbj Hnzj), (Hrange _ _ _ Hb Hnz) in Hsub. lia.
  - (* the index [j] after the free extent of [i] is in the free extent of
       some [k], which is [j] itself: [k < i] would empty [i], [i < k < j]
       would empty [k], and [k = i] does not reach [j]. *)
    intros i b bj Hb Hnz Hlt Hbj Hz.
    assert (Hfr : forall k bk x, t !! k = Some bk -> cr_free bk <> Int64.zero ->
      x ∈ cap_frange (cap_table_abs t) k <-> k <= x /\ x < k + w2n (cr_free bk)).
    { intros k bk x Hk Hnk. unfold cap_frange. rewrite (Hget _ _ Hk Hnk). by rewrite elem_of_PropSet. }
    assert (Hj_empty : cap_get (cap_table_abs t) (i + w2n (cr_free b)) = Some None).
    { rewrite cap_get_abs, Hbj. cbn. by rewrite cap_abs_empty. }
    assert (Hj : i + w2n (cr_free b) ∈ cap_range (cap_table_abs t) i)
      by (rewrite (Hrange _ _ _ Hb Hnz); lia).
    destruct (Hcov _ _ Hj) as [k Hk].
    destruct (t !! k) as [bk|] eqn:Hbk.
    2: { unfold cap_frange in Hk. rewrite cap_get_abs, Hbk in Hk. cbn in Hk. set_solver. }
    destruct (decide (cr_free bk = Int64.zero)) as [Hzk|Hnk].
    { unfold cap_frange in Hk. rewrite cap_get_abs, Hbk in Hk. cbn in Hk.
      rewrite cap_abs_empty in Hk by done. set_solver. }
    pose proof (Hk' := Hk). rewrite (Hfr _ _ _ Hbk Hnk) in Hk'.
    pose proof (Hfree _ _ (Hget _ _ Hb Hnz)) as Hfb. cbn in Hfb.
    destruct (decide (k = i + w2n (cr_free b))) as [->|Hkj].
    { rewrite (Hget _ _ Hbk Hnk) in Hj_empty. done. }
    destruct (decide (k < i)).
    { assert (Hi : i ∈ cap_frange (cap_table_abs t) k) by (rewrite (Hfr _ _ _ Hbk Hnk); lia).
      assert (k <> i) as Hne by lia.
      pose proof (Hdisj k i (conj Hne Hi)) as E. rewrite (Hget _ _ Hb Hnz) in E. done. }
    destruct (decide (k = i)) as [->|Hki].
    { rewrite Hb in Hbk. injection Hbk as <-. lia. }
    assert (Hki' : k ∈ cap_frange (cap_table_abs t) i) by (rewrite (Hfr _ _ _ Hb Hnz); lia).
    assert (i <> k) as Hne by lia.
    pose proof (Hdisj i k (conj Hne Hki')) as E. rewrite (Hget _ _ Hbk Hnk) in E. done.
Qed.

(** The child read by revoke: the slot after the free extent of a non-empty
slot [b] that has children. It is not empty, its free extent fits in the
extent of [b], and it has the properties of the slots of the table. *)
Lemma ctable_inv_child sz P t i b bj :
  ctable_inv sz P t -> t !! i = Some b -> cr_free b <> Int64.zero ->
  w2n (cr_free b) < w2n (cr_size b) -> t !! (i + w2n (cr_free b)) = Some bj ->
  cap_abs bj = Some {| cowner := id_abs (cr_owner bj); cfree := w2n (cr_free bj);
                       csize := w2n (cr_size bj); cdata := cr_data bj |} /\
  cr_free bj <> Int64.zero /\
  w2n (cr_free b) + w2n (cr_free bj) <= w2n (cr_size b) /\
  i + w2n (cr_free b) + w2n (cr_size bj) <= length t /\
  w2n (cr_free bj) <= w2n (cr_size bj) /\
  P bj.
Proof.
  intros [Hwf _ Hslot] Hb Hne Hlt Hbj.
  pose proof (cap_wf_child_nonempty _ _ Hwf _ _ _ Hb Hne Hlt Hbj) as Hnej.
  split_and!.
  - by apply cap_abs_nonempty.
  - done.
  - exact (cap_wf_child _ _ Hwf _ _ _ Hb Hne Hlt Hbj Hnej).
  - exact (cap_wf_range _ _ Hwf _ _ Hbj).
  - exact (cap_wf_free_le _ _ Hwf _ _ Hbj).
  - exact (Hslot _ _ Hbj Hnej).
Qed.

End CapAbs.

(** ** Fields of updated capabilities of the specification

[cap_t] has a parameter, which [Barocq.record] does not handle. *)
Lemma cap_cowner_set_cowner {A} (c : cap_t A) (v : option nat) : (c <| (@cowner A) := v |>).(cowner) = v.
Proof. done. Qed.
Elpi Barocq.rewrite "records" cap_cowner_set_cowner.
Lemma cap_cowner_set_cfree {A} (c : cap_t A) (v : nat) : (c <| (@cfree A) := v |>).(cowner) = c.(cowner).
Proof. done. Qed.
Elpi Barocq.rewrite "records" cap_cowner_set_cfree.
Lemma cap_cowner_set_cdata {A} (c : cap_t A) (v : A) : (c <| (@cdata A) := v |>).(cowner) = c.(cowner).
Proof. done. Qed.
Elpi Barocq.rewrite "records" cap_cowner_set_cdata.
Lemma cap_cfree_set_cowner {A} (c : cap_t A) (v : option nat) : (c <| (@cowner A) := v |>).(cfree) = c.(cfree).
Proof. done. Qed.
Elpi Barocq.rewrite "records" cap_cfree_set_cowner.
Lemma cap_cfree_set_cfree {A} (c : cap_t A) (v : nat) : (c <| (@cfree A) := v |>).(cfree) = v.
Proof. done. Qed.
Elpi Barocq.rewrite "records" cap_cfree_set_cfree.
Lemma cap_cfree_set_cdata {A} (c : cap_t A) (v : A) : (c <| (@cdata A) := v |>).(cfree) = c.(cfree).
Proof. done. Qed.
Elpi Barocq.rewrite "records" cap_cfree_set_cdata.
Lemma cap_csize_set_cowner {A} (c : cap_t A) (v : option nat) : (c <| (@cowner A) := v |>).(csize) = c.(csize).
Proof. done. Qed.
Elpi Barocq.rewrite "records" cap_csize_set_cowner.
Lemma cap_csize_set_cfree {A} (c : cap_t A) (v : nat) : (c <| (@cfree A) := v |>).(csize) = c.(csize).
Proof. done. Qed.
Elpi Barocq.rewrite "records" cap_csize_set_cfree.
Lemma cap_csize_set_cdata {A} (c : cap_t A) (v : A) : (c <| (@cdata A) := v |>).(csize) = c.(csize).
Proof. done. Qed.
Elpi Barocq.rewrite "records" cap_csize_set_cdata.
Lemma cap_cdata_set_cowner {A} (c : cap_t A) (v : option nat) : (c <| (@cowner A) := v |>).(cdata) = c.(cdata).
Proof. done. Qed.
Elpi Barocq.rewrite "records" cap_cdata_set_cowner.
Lemma cap_cdata_set_cfree {A} (c : cap_t A) (v : nat) : (c <| (@cfree A) := v |>).(cdata) = c.(cdata).
Proof. done. Qed.
Elpi Barocq.rewrite "records" cap_cdata_set_cfree.
Lemma cap_cdata_set_cdata {A} (c : cap_t A) (v : A) : (c <| (@cdata A) := v |>).(cdata) = v.
Proof. done. Qed.
Elpi Barocq.rewrite "records" cap_cdata_set_cdata.

Elpi Barocq.record "mon_t".
Elpi Barocq.record "tsl_t".
Elpi Barocq.record "mem_t".
