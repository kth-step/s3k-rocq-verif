From stdpp Require Import prelude.
From compcert Require Import Integers.
From S3K.Verif.Lib Require Import Word Wp Abs.

(** * Tactics for the abstract side of a refinement

Rewrite the abstract side of a goal with what the concrete run established,
found by shape. Generic: nothing here depends on a particular Barocq program or
on a kind of abstraction. *)

(** [abs_merge] merges two results of the same read ([a = Some x],
[a = Some y], with [y] a variable). *)
Ltac abs_merge :=
  repeat match goal with
  | H1 : ?a = Some ?x, H2 : ?a = Some ?y |- _ =>
    is_var y; assert_fails (constr_eq x y);
    rewrite H1 in H2; injection H2 as <-
  end.

(** [abs_rw] then rewrites the goal with the results that the steps
established, found by their shape: [a = Some _], [a = None], [a = true],
[a = false] (authorization results, lookups, results of the primitives of the
specification given by the specifications of the helpers), and reduces the
matches on them. Identifiers ([id_abs w = Some _]) are left alone, as other
results may be stated with their abstraction. *)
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

(** Results given by their abstraction, for the final comparison: a result
[r] of a step is a variable, of which the goal can only read the abstraction
[f r] that a specification states ([id_abs r = Some p],
[sched_abs r = sched_set ...]). *)
Ltac abs_results :=
  repeat match goal with
  | H : ?f ?r = ?e |- context[?f ?r] =>
    is_var r;
    lazymatch e with context[f r] => fail | _ => idtac end;
    progress rewrite H
  end.
