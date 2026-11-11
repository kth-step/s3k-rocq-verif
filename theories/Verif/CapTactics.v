From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util cap.
From S3K.Verif Require Import Wp WpTactics Gen Abs CapAbs.

(** * Tactics for capability-table refinement

Generic over capability kinds: they only use the [CapRepr] interface and the
lemmas of [CapAbs]. They read [CapRepr] projections through whatever instance
is used, and rewrite fields of updated records with the lemmas recorded in
[barocq.db], so that a new capability kind needs no tactic of its own. *)

(** ** Concrete fields

Read the generic projections [cr_owner], [cr_free], [cr_size] and [cr_data]
as the concrete record fields, whatever the [CapRepr] instance. *)
Ltac cap_repr_simpl :=
  simpl cr_owner in *; simpl cr_free in *; simpl cr_size in *; simpl cr_data in *.

Ltac cap_repr_simpl_goal :=
  simpl cr_owner; simpl cr_free; simpl cr_size; simpl cr_data.

(** ...and simplify fields of updated records with the generated lemmas,
leaving all other terms (in particular record updates) untouched. *)
Ltac cap_fields := cap_repr_simpl; barocq_simpl "records"; barocq_simpl "values".

(** The same in the goal only, for side conditions. *)
Ltac cap_fields_goal := cap_repr_simpl_goal; barocq_simpl "records" goal; barocq_simpl "values" goal.

(** ** Abstract side

Rewrite the abstract side of a goal with what the concrete run established:
normalized indices, fields of abstracted states (lemmas tagged "abs"), table
correspondences [x = cap_table_abs t], lookups, authorization results, results
of primitives ([a = Some _], [a = true], [a = false]), and [cap_get] on
abstracted tables. *)
(** [abs_rw] first merges two results of the same read ([a = Some x],
[a = Some y], with [y] a variable). It then rewrites the goal with the results that the steps established,
found by their shape: [a = Some _], [a = None], [a = true], [a = false]
(authorization results, lookups, results of the primitives of the
specification given by the specifications of the helpers), and reduces the
matches on them. Identifiers ([id_abs w = Some _]) are left alone, as other
results may be stated with their abstraction. *)
Ltac abs_merge :=
  repeat match goal with
  | H1 : ?a = Some ?x, H2 : ?a = Some ?y |- _ =>
    is_var y; assert_fails (constr_eq x y);
    rewrite H1 in H2; injection H2 as <-
  end.

Ltac abs_rw :=
  abs_merge;
  repeat match goal with
  | H : ?a = Some _ |- context[?a] =>
    lazymatch a with id_abs _ => fail | _ => progress rewrite H end
  | H : ?a = None |- context[?a] => progress rewrite H
  | H : ?a = true |- context[?a] => progress rewrite H
  | H : ?a = false |- context[?a] => progress rewrite H
  end;
  cbv iota.

(** Identifiers, which [abs_rw] leaves alone, for the final comparison. *)
Ltac abs_ids :=
  repeat match goal with H : id_abs ?w = _ |- context[id_abs ?w] => rewrite H end.

Ltac abs_sync :=
  idx_norm;
  barocq_simpl "abs" goal;
  repeat match goal with
  | H : ?x = cap_table_abs _ |- context[?x] => rewrite H
  end;
  rewrite ?cap_get_abs, ?cap_table_abs_size;
  abs_rw;
  rewrite ?fmap_Some_eq;
  cbn [fst snd cowner cfree csize cdata].

(** [abs_step] goes further: an authorized capability is owned by the caller
([cap_owner_get_owner]), and the decisions of the specification whose
condition the side condition solver can prove or refute are taken. *)
Ltac abs_owner :=
  repeat match goal with
  | H : cap_owner_get ?t ?o ?i = Some ?c |- _ =>
    let ow := eval cbn [cowner] in c.(cowner) in
    lazymatch goal with
    | _ : ow = Some o |- _ => fail
    | _ => let Ho := fresh "Hown" in
           assert (Ho : ow = Some o) by exact (cap_owner_get_owner _ _ _ _ H)
    end
  end.

Ltac abs_decide :=
  repeat match goal with
  | |- context[decide ?P] =>
    first [ rewrite (decide_True (P:=P)) by wp_side
          | rewrite (decide_False (P:=P)) by wp_side ]
  end.

(** ** Reads of updated tables and children

[lookup_sync] reads through an update of a table at another index.
[cap_child_facts] records the facts of a child read by revoke
([ctable_inv_child]): a slot of a table with an invariant, at the index after
the free extent of another slot read. *)
Ltac lookup_sync :=
  repeat match goal with
  | H : <[?i := _]> ?t !! ?j = Some _ |- _ => rewrite list_lookup_insert_ne in H by wp_side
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
    pose proof (ctable_inv_child _ _ _ _ _ _ Hi Hb ltac:(assumption) ltac:(wp_side) Hj) as H;
    cap_repr_simpl; split_hyp H; red in H; split_hyp H
  end.

(** ** Bounds

The fields of the capabilities are bounded by the size of the table
([cap_wf_range], [cap_wf_free_le]), which is small: sums of them do not
overflow. [cap_bounds] records these bounds for every slot looked up in a
table with an invariant in the context, and the size of the table. It is part
of [wp_side_hook] (below), so that every side condition knows them. *)
Ltac cap_bounds :=
  (* the invariant of a table, from the invariant of the table with its slots *)
  repeat match goal with
  | Hi : ctable_inv ?sz _ ?t |- _ =>
    lazymatch goal with
    | _ : cap_wf sz t |- _ => fail
    | _ => pose proof (ctable_inv_wf _ _ _ Hi)
    end
  end;
  repeat match goal with
  | Hwf : cap_wf ?sz ?t, Hv : ?t !! ?i = Some ?v |- _ =>
    assert_fails (assert (i + w2n (cr_size v) <= length t) by assumption);
    lazymatch goal with
    | _ => let H1 := fresh "Hb" in let H2 := fresh "Hb" in
           pose proof (cap_wf_range _ _ Hwf _ _ Hv) as H1; pose proof (cap_wf_free_le _ _ Hwf _ _ Hv) as H2;
           simpl cr_size in H1, H2; simpl cr_free in H2
    end
  end;
  repeat match goal with
  | Hwf : cap_wf ?sz ?t |- _ =>
    lazymatch goal with
    | _ : length t = w2n sz |- _ => fail
    | _ => pose proof (cap_wf_len _ _ Hwf)
    end
  end;
  (* a slot with an abstraction is not empty *)
  repeat match goal with
  | Hc : cap_abs ?v = Some _ |- _ =>
    assert_fails (assert (cr_free v <> Int64.zero) by assumption);
    lazymatch goal with
    | _ => let H := fresh "Hne" in pose proof (proj1 (cap_abs_Some _ _ Hc)) as H; simpl cr_free in H
    end
  end.

(** Side conditions mention header projections, the specification's
[int64_to_nat] (read as [w2n]), its configuration parameters (read as the
implementation's constants, "config") and configured sizes (whose values are
recorded under "words"). Set once, here: extend it by recording lemmas in
[barocq.db] (e.g. with [Barocq.rewrite]), not by redefining it, so that
independent abstraction files compose. *)
Ltac wp_side_hook ::=
  cap_bounds; cap_repr_simpl_goal; barocq_simpl "records" goal;
  change int64_to_nat with w2n; barocq_simpl "config".

(** Facts entering the context: their header projections and [int64_to_nat].
Not the configuration parameters: specifications state their preconditions with
them, which side conditions only read as the implementation's constants. *)
Ltac wp_hyp_hook H ::=
  simpl cr_owner in H; simpl cr_free in H; simpl cr_size in H; simpl cr_data in H;
  change int64_to_nat with w2n in H.

(** The values of constants, in the links of their [w2n] to [Int64.unsigned],
and in the goal. *)
Ltac wp_link_hook H ::= barocq_simpl "words" in H.
Ltac wp_side_hook_post ::= barocq_simpl "words" goal.

(** A word computed from bounded fields is non-zero: its value is, and the
computation does not wrap. *)
Ltac word_nonzero :=
  first [ done
        | apply sub_nonzero; wp_side
        | apply w2n_nonzero; wp_side
        | apply add_nonzero_l; [wp_side | word_nonzero] ].

(** ** Table equations

[cap_table_eq fields] proves [abstract table = cap_table_abs concrete table]
when both sides are the same table updated at the same indices: concrete
inserts are pushed through the abstraction, and each updated slot is rewritten
with the slot lemma matching what changed (emptied, owner set, free extent
set, or entirely overwritten). Side conditions of the slot lemmas are solved
by [fields] and [word_nonzero]. *)
Ltac cap_slot_step fields :=
  match goal with
  | |- context[cap_abs ?b'] =>
    first [ rewrite (cap_abs_empty b') by (fields; word_nonzero)
          | match goal with
            | Hc : cap_abs ?b = Some _ |- _ =>
              first [ rewrite (cap_abs_set_owner b b' _ Hc) by (fields; word_nonzero)
                    | rewrite (cap_abs_set_free b b' _ Hc) by (fields; word_nonzero) ]
            end
          | rewrite (cap_abs_nonempty b') by (fields; word_nonzero) ]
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

(** Primitives of the specification applied to abstractions, rewritten with
their commutation lemmas (tagged "prim"), whose hypotheses are in the context
or side conditions. *)
Ltac abs_prim := barocq_simpl "prim" erewrite.

(** Tests of the concrete code decided by a specification ([b = e], then cased
on): the abstract side tests [e]. *)
Ltac abs_bool :=
  repeat match goal with
  | H : ?b = ?e |- context[?e] =>
    lazymatch b with true => idtac | false => idtac end;
    lazymatch e with true => fail | false => fail | _ => rewrite <- H end
  end.

(** Fields of the abstract capabilities and of their data. *)
Ltac abs_fields :=
  cap_repr_simpl_goal; barocq_simpl "records" goal;
  cbn [fst snd cowner cfree csize cdata mpid thart tbase tsize tfree mbase msize mslot mperm].

Ltac abs_step :=
  abs_sync; abs_owner; abs_prim; barocq_simpl "abs" goal; abs_fields; abs_rw; abs_bool;
  abs_decide; abs_fields.
