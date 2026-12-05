From stdpp Require Import prelude.
From compcert Require Import Integers.
From S3K.Verif.Lib Require Import Word Wp WpTactics Abs.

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

(** [abs_decide] takes the decisions of the specification whose condition the
side condition solver ([wp_bound]) proves or refutes. *)
Ltac abs_decide :=
  repeat match goal with
  | |- context[decide ?P] =>
    first [ rewrite (decide_True (P:=P)) by wp_bound
          | rewrite (decide_False (P:=P)) by wp_bound ]
  end.

(** Identifiers, which [abs_rw] leaves alone, for the final comparison. *)
Ltac abs_ids :=
  repeat match goal with H : id_abs ?w = _ |- context[id_abs ?w] => rewrite H end.

(** ** Branches of the specification on the abstraction of a word

The code tests a word, the specification matches on its abstraction: the code
tests [w = 0], the specification matches on [id_abs w]. Nothing in a run links
the two. At the end of a run, the abstraction of a word is decoded where the
context decides the test of the code. [abs_id_cases] does it for identifiers,
which this library knows: where the context shows that [w] is zero or not,
[id_abs w] is [None] or [Some (w2n w - 1)] ([id_abs_eq_zero],
[id_abs_nonzero], with [wp_bound]). The equation is kept, for [abs_ids]. Words
whose abstraction is already given by a hypothesis are left to [abs_ids].
Other abstractions are decoded the same way by the lemmas of the project
tagged "cond" (e.g. a capability slot is empty or not, by its free extent). *)
Ltac abs_id_cases :=
  repeat match goal with
  | |- context[id_abs ?w] =>
    lazymatch goal with _ : id_abs w = _ |- _ => fail | _ => idtac end;
    let H := fresh "Hid" in
    first [ assert (H : id_abs w = None) by (apply id_abs_eq_zero; wp_bound)
          | assert (H : id_abs w = Some (w2n w - 1)) by (apply id_abs_nonzero; wp_bound) ];
    rewrite H
  end.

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
