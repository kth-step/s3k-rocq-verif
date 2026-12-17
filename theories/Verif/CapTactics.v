From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util cap.
From S3K.Verif.Lib Require Import Word Wp WpTactics Gen Abs AbsTactics.
From S3K.Verif Require Import GenAbs CapAbs CapInv.

(** * Tactics for capability-table refinement

Only use the generic [CapRepr] interface and the lemmas of [CapAbs]. *)

(** ** Children

[cap_child_facts] records the facts of a child read by [ctable_inv_child ]. *)
(* FIXME: remove facts that could be added by lookup. This should introduce facts relating the two elements only. *)
Ltac cap_child_facts :=
  repeat match goal with
  | Hi : ctable_inv _ _ ?t, Hb : ?t !! ?i = Some ?b, Hj : ?t !! ?k = Some ?bj |- _ =>
    assert_fails (constr_eq b bj);
    lazymatch goal with _ : cap_abs bj = Some _ |- _ => fail | _ => idtac end;
    let H := fresh "Hchild" in
    pose proof (ctable_inv_child _ _ _ _ _ _ Hi Hb ltac:(assumption) ltac:(wp_bound) Hj) as H;
    cbn in *; destruct_and! H
  end.

(** ** Bounds *)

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
