From stdpp Require Import prelude.
From S3K.Verif.Lib Require Import WpTactics.

(** * Tactics for the abstract side of a refinement *)

Ltac abs_decide_hook := idtac.

(** [abs_decide] takes the decisions of the specification whose condition the
side condition solver ([wp_bound]) proves or refutes. *)
Ltac abs_decide :=
  repeat match goal with
  | |- context[decide ?P] =>
    first [ rewrite (decide_True (P:=P)) by abs_decide_hook
          | rewrite (decide_False (P:=P)) by abs_decide_hook ]
  end.
