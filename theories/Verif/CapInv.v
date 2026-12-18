From stdpp Require Import prelude propset.
From compcert Require Import Integers.
From S3K.ExecSem Require Import util config cap exec.
From S3K.Verif Require Import GenAbs Config CapAbs.
From S3K.Verif.Lib Require Import Word Wp WordZify Abs WpHooks.

Local Open Scope nat_scope.

(** * Capability Table Invariants *)

Section CapInv.

Context {B A : Type} `{!CapRepr B A}.

(** Representation well-formedness. If cfree is zero, then the capability
is zeroed. *)
Definition cap_repr_wf (t : list B) : Prop :=
  Forall (fun b => cr_free b = Int64.zero -> b = cr_zero) t.

(** Well-formedness present at the abstract level expressed concretely. *)
Record cap_wf (sz : int64) (t : list B) : Prop := {
  cap_wf_len : length t = w2n sz;
  cap_wf_empty : forall i b, t !! i = Some b ->
    cr_free b = Int64.zero -> cr_owner b = Int64.zero;
  cap_wf_owner : forall i b p, t !! i = Some b -> id_abs (cr_owner b) = Some p -> p < PROC_CNT;
  cap_wf_free_le : forall i b, t !! i = Some b -> w2n (cr_free b) <= w2n (cr_size b);
  cap_wf_range : forall i b, t !! i = Some b -> i + w2n (cr_size b) <= length t;
  cap_wf_child : forall i b bj, t !! i = Some b -> cr_free b <> Int64.zero ->
    w2n (cr_free b) < w2n (cr_size b) ->
    t !! (i + w2n (cr_free b)) = Some bj -> cr_free bj <> Int64.zero ->
    w2n (cr_free b) + w2n (cr_free bj) <= w2n (cr_size b);
  cap_wf_child_nonempty : forall i b bj, t !! i = Some b -> cr_free b <> Int64.zero ->
    w2n (cr_free b) < w2n (cr_size b) ->
    t !! (i + w2n (cr_free b)) = Some bj -> cr_free bj <> Int64.zero;
}.

(** Concrete capability table invariants: including general well-formeness,
representation well-formedness, and invariants about each capability slot. *)
Record ctable_inv (sz : int64) (P : B -> Prop) (t : list B) : Prop := {
  ctable_inv_wf : cap_wf sz t;
  ctable_inv_repr : cap_repr_wf t;
  ctable_inv_slot : forall i b, t !! i = Some b -> cr_free b <> Int64.zero -> P b;
}.

(* Concrete general well-formedness from abstraction wf and representation wf. *)
Lemma cap_wf_of_ctable_wf sz t :
  ctable_wf (cap_table_abs t) (w2n sz) -> cap_repr_wf t -> cap_wf sz t.
Proof.
  intros (Hfree & Hown & Hsize & Hidx & Hcov & Hsub & Hdisj) Hrepr.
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
  - (* an empty slot has no owner *)
    intros i b p Hb Hp. destruct (decide (cr_free b = Int64.zero)) as [Hz|Hnz].
    + rewrite (Forall_lookup_1 _ _ _ _ Hrepr Hb Hz), cr_zero_owner in Hp. done.
    + by apply (Hown i p _ (conj (Hget _ _ Hb Hnz) Hp)).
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

(** Invariants relating a capability and it's child *)
(* FIXME: cut down *)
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

(** ** Invariants of a slot looked up *)

Lemma cap_lookup_wf sz t i b :
  t !! i = Some b -> cap_wf sz t ->
  i + w2n (cr_size b) <= length t /\ w2n (cr_free b) <= w2n (cr_size b) /\
  length t = w2n sz.
Proof.
  intros Hb Hwf. split_and!;
    [exact (cap_wf_range _ _ Hwf _ _ Hb) | exact (cap_wf_free_le _ _ Hwf _ _ Hb)
    | exact (cap_wf_len _ _ Hwf)].
Qed.

Lemma cap_lookup_owner sz t i b :
  t !! i = Some b -> cap_wf sz t -> w2n (cr_owner b) <= PROC_CNT.
Proof.
  intros Hb Hwf. destruct (decide (cr_owner b = Int64.zero)) as [->|Hnz]; [word_lia|].
  pose proof (cap_wf_owner _ _ Hwf _ _ _ Hb (id_abs_nonzero _ Hnz)). word_lia.
Qed.

Lemma cap_lookup_slot sz P t i b :
  t !! i = Some b -> ctable_inv sz P t -> cr_free b <> Int64.zero -> P b.
Proof. intros Hb Hi Hne. exact (ctable_inv_slot _ _ _ Hi _ _ Hb Hne). Qed.

Lemma cap_lookup_abs (t : list B) i b :
  t !! i = Some b -> cr_free b <> Int64.zero ->
  cap_abs b = Some {| cowner := id_abs (cr_owner b); cfree := w2n (cr_free b);
                      csize := w2n (cr_size b); cdata := cr_data b |}.
Proof. intros _ Hne. exact (cap_abs_nonempty _ Hne). Qed.

End CapInv.

Elpi Barocq.lookup "cap_lookup_wf".
Elpi Barocq.lookup "cap_lookup_owner".
Elpi Barocq.lookup "cap_lookup_slot".
Elpi Barocq.lookup "cap_lookup_abs".
