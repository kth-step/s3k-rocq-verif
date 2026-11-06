From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import cap.
From S3K.Verif2 Require Import Wp WpTactics Abs CapAbs.

(** * Tactics for capability-table refinement

Generic over capability kinds: they only use the [CapRepr] interface and the
lemmas of [CapAbs]. Project-specific knowledge enters through a [fields]
tactic argument, which simplifies header projections of updated concrete
records (e.g. by unfolding the [CapRepr] instance and rewriting with the
generated record lemmas). *)

(** ** Abstract side

Rewrite the abstract side of a goal with what the concrete run established:
normalized indices, table correspondences [x = cap_table_abs t], lookups,
authorization results, and [cap_get] on abstracted tables. *)
Ltac abs_sync :=
  idx_norm;
  repeat match goal with
  | H : ?x = cap_table_abs _ |- context[?x] => rewrite H
  end;
  rewrite ?cap_get_abs, ?cap_table_abs_size;
  repeat match goal with
  | H : cap_owner_get ?t ?o ?i = _ |- context[cap_owner_get ?t ?o ?i] => rewrite H
  | H : ?t !! ?i = Some _ |- context[?t !! ?i] => rewrite H
  end;
  rewrite ?fmap_Some_eq;
  cbn [fst snd cowner cfree csize cdata].

(** ** Table equations

[cap_table_eq fields] proves [abstract table = cap_table_abs concrete table]
when both sides are the same table updated at the same indices: concrete
inserts are pushed through the abstraction, and each updated slot is rewritten
with the slot lemma matching what changed (emptied, owner set, free extent
set, or entirely overwritten). Side conditions of the slot lemmas are solved
by [fields; done]. *)
Ltac cap_slot_step fields :=
  match goal with
  | |- context[cap_abs ?b'] =>
    first [ rewrite (cap_abs_empty b') by (fields; done)
          | match goal with
            | Hc : cap_abs ?b = Some _ |- _ =>
              first [ rewrite (cap_abs_set_owner b b' _ Hc) by (fields; done)
                    | rewrite (cap_abs_set_free b b' _ Hc) by (fields; done) ]
            end
          | rewrite (cap_abs_nonempty b') by (fields; done) ]
  end.

Ltac cap_table_eq fields :=
  unfold cap_set;
  rewrite ?cap_table_abs_insert;
  repeat cap_slot_step fields;
  fields;
  idx_norm;
  repeat match goal with
  | H : id_abs ?w = _ |- context[id_abs ?w] => rewrite H
  end;
  reflexivity.

(** ** Slot facts

For every concrete slot [v] found by a lookup [t !! i = Some v] whose
abstraction is a capability [c] ([cap_abs v = Some c]), record what the
invariant [Hwf : cap_wf sz t] says about it (non-empty, in range, free extent
within size) and replace [c] by the capability given by the fields of [v]. *)
Ltac cap_slot_facts Hwf :=
  repeat match goal with
  | Hv : ?t !! ?i = Some ?v, Hc : cap_abs ?v = Some ?c |- _ =>
    is_var c;
    let Hne := fresh "Hne" in
    destruct (cap_abs_Some _ _ Hc) as [Hne ->];
    pose proof (cap_wf_range _ _ Hwf _ _ Hv Hne);
    pose proof (cap_wf_free_le _ _ Hwf _ _ Hv)
  end.
