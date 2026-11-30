From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util cap.
From S3K.Verif.Lib Require Import Word Wp WpTactics Gen Abs AbsTactics.
From S3K.Verif Require Import CapAbs.

(** * Tactics for capability-table refinement

Generic over capability kinds: they only use the [CapRepr] interface and the
lemmas of [CapAbs]. They read [CapRepr] projections through whatever instance
is used, and rewrite fields of updated records with the lemmas recorded in
[barocq.db], so that a new capability kind needs no tactic of its own. *)

(** ** Concrete fields

Read the generic projections [cr_owner], [cr_free], [cr_size] and [cr_data]
as the concrete record fields, whatever the [CapRepr] instance. *)
Ltac cr_unfold :=
  simpl cr_owner in *; simpl cr_free in *; simpl cr_size in *; simpl cr_data in *.

(** The same in the goal only. Usually followed by [field_norm] (in [Gen]),
for the fields of updated records that this exposes. *)
Ltac cr_unfold_goal :=
  simpl cr_owner; simpl cr_free; simpl cr_size; simpl cr_data.

(** ** Abstract side

[abs_sync] puts the abstract side of a goal in the normal form of the
abstraction (lemmas tagged "abs", then [cap_get] and the size of abstracted
tables) and rewrites it with what the concrete run established ([abs_rw]). *)
Ltac abs_sync :=
  idx_norm;
  barocq_simpl "abs" goal;
  rewrite ?cap_get_abs, ?cap_table_abs_size;
  abs_rw;
  rewrite ?fmap_Some_eq;
  cbn [fst snd cowner cfree csize cdata].

(** [abs_step] goes further: the decisions of the specification whose
condition the side condition solver can prove or refute are taken. *)
Ltac abs_decide :=
  repeat match goal with
  | |- context[decide ?P] =>
    first [ rewrite (decide_True (P:=P)) by wp_bound
          | rewrite (decide_False (P:=P)) by wp_bound ]
  end.

(** ** Reads of updated tables and children

[lookup_sync] reads through an update of a table at another index.
[cap_child_facts] records the facts of a child read by revoke
([ctable_inv_child]): a slot of a table with an invariant, at the index after
the free extent of another slot read. *)
Ltac lookup_sync :=
  repeat match goal with
  | H : <[?i := _]> ?t !! ?j = Some _ |- _ => rewrite list_lookup_insert_ne in H by wp_bound
  end.

Ltac split_hyp H :=
  repeat match type of H with
  | _ /\ _ => let H' := fresh "Hc" in destruct H as [H' H]
  end.

Ltac cap_child_facts :=
  repeat match goal with
  | Hi : ctable_inv _ _ ?t, Hb : ?t !! ?i = Some ?b, Hj : ?t !! ?k = Some ?bj |- _ =>
    assert_fails (constr_eq b bj);
    lazymatch goal with _ : cap_abs bj = Some _ |- _ => fail | _ => idtac end;
    let H := fresh "Hchild" in
    pose proof (ctable_inv_child _ _ _ _ _ _ Hi Hb ltac:(assumption) ltac:(wp_bound) Hj) as H;
    cr_unfold; split_hyp H; cbv beta in H; split_hyp H
  end.

(** ** Bounds

The fields of the capabilities are bounded by the size of the table
([cap_wf_range], [cap_wf_free_le]), which is small: sums of them do not
overflow.

[cap_table_facts] records, for every table with an invariant in the context,
its [cap_wf] and its length. It is part of [wp_bound_hook] (in
[KernelTactics]), so that every side condition knows them, before any slot is
looked up (e.g. the bound of the first read).

[cap_slot_bounds] records the bounds of every slot looked up in such a table.
A run does not need it: the slots it looks up come with their bounds
([cap_lookup_wf] etc., recorded with [Barocq.lookup]). It is for the lookups
that do not come from a run, e.g. in the final state ([cap_bounds] is both). *)
Ltac cap_table_facts :=
  (* the invariant of a table, from the invariant of the table with its slots *)
  repeat match goal with
  | Hi : ctable_inv ?sz _ ?t |- _ =>
    lazymatch goal with
    | _ : cap_wf sz t |- _ => fail
    | _ => pose proof (ctable_inv_wf _ _ _ Hi)
    end
  end;
  repeat match goal with
  | Hwf : cap_wf ?sz ?t |- _ =>
    lazymatch goal with
    | _ : length t = w2n sz |- _ => fail
    | _ => pose proof (cap_wf_len _ _ Hwf)
    end
  end.

Ltac cap_slot_bounds :=
  repeat match goal with
  | Hwf : cap_wf ?sz ?t, Hv : ?t !! ?i = Some ?v |- _ =>
    assert_fails (assert (i + w2n (cr_size v) <= length t) by assumption);
    lazymatch goal with
    | _ => let H1 := fresh "Hb" in let H2 := fresh "Hb" in
           pose proof (cap_wf_range _ _ Hwf _ _ Hv) as H1; pose proof (cap_wf_free_le _ _ Hwf _ _ Hv) as H2;
           simpl cr_size in H1, H2; simpl cr_free in H2
    end
  end.

Ltac cap_bounds := cap_table_facts; cap_slot_bounds.

(** A word computed from bounded fields is non-zero: a bound. *)
Ltac word_nonzero := first [ done | wp_bound ].

(** Fields of the abstract capabilities and of their data. *)
Ltac abs_fields :=
  cr_unfold_goal; barocq_simpl "records" goal;
  cbn [fst snd cowner cfree csize cdata mpid thart tbase tsize tfree mbase msize mslot mperm].

Ltac abs_step :=
  abs_sync; barocq_simpl "abs" goal; abs_fields; abs_rw;
  abs_decide; abs_fields.
