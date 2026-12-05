From stdpp Require Import prelude.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option.
From S3K.Vessel.Lib Require Import WordRel.

(** * A tactic for the functional step

Goals of the functional step relate a pure program (a vessel at an abstract
instance of its operations, an [option] computation) to a pure specification:
both are terms, compared by equality, without [wp]. [fs_run] steps the program
and the specification together: it reduces, rewrites lookups, records and
arithmetic, calls the lemmas of helpers, cases on the specification's
decisions and matches, and finishes with a project-specific tactic.

The project supplies the hooks below (by [Ltac ... ::= ...]). *)

(** ** Hooks *)

(** Reduction of the program's operations (e.g. [cbn] with the instance). *)
Ltac fs_reduce_hook := fail.
(** Facts about the elements looked up, added once (e.g. from an invariant). *)
Ltac fs_facts_hook := fail.
(** Further solving of side conditions. *)
Ltac fs_solve_hook := fail.
(** Calls of helpers with a lemma: rewrite them, possibly after instantiating
an existential lemma. *)
Ltac fs_call_hook := fail.
(** Matches of the specification with a case lemma. *)
Ltac fs_case_hook := fail.
(** Close the goal once both sides are values. *)
Ltac fs_finish_hook := fail.

(** ** Solving side conditions *)

Ltac fs_solve :=
  first [ done | eassumption | fs_solve_hook | rewrite ?modulus64 in *; lia ].

(** ** Steps *)

(** Binds and boolean connectives of known values. *)
Ltac fs_reduce := progress cbn [Option.bind Option.ret negb andb orb fst snd fmap option_fmap option_map].

(** A projection [pr] of a record update: the new value, or the old field.
Primitive projections are matched only when named, so the project lists its
projections in [fs_proj_hook], calling [fs_proj_at] for each. *)
Ltac fs_proj_at pr :=
  match goal with
  | |- context [pr (@set ?R ?T ?f ?inst ?g ?r)] =>
      let t := constr:(pr (@set R T f inst g r)) in
      first [ let v := eval cbv beta in (g (f r)) in progress change t with v
            | progress change t with (pr r) ]
  end.

Ltac fs_proj_hook := fail.
Ltac fs_proj := fs_proj_hook.

(** Literals of [WordRel], computed. *)
Ltac fs_lit :=
  match goal with
  | |- context [lit_n ?z] => let v := eval vm_compute in (lit_n z) in change (lit_n z) with v
  | |- context [lit_n32 ?z] => let v := eval vm_compute in (lit_n32 z) in change (lit_n32 z) with v
  end.

(** Lookups: known ones, in updated lists, and new ones of an index in range. *)
Ltac fs_lookup :=
  match goal with
  | H : ?t !! ?i = Some _ |- context [?t !! ?i] => rewrite H
  | |- context [<[?j := ?x]> ?t !! ?i] =>
      first [ rewrite (list_lookup_insert_ne t j i x) by fs_solve
            | rewrite (list_lookup_insert_eq t j x) by fs_solve ]
  end.

Ltac fs_new_lookup :=
  match goal with
  | |- context [?t !! ?i] =>
      lazymatch t with <[_ := _]> _ => fail | _ => idtac end;
      lazymatch goal with _ : t !! i = Some _ |- _ => fail | _ => idtac end;
      let H := fresh "Hl" in let x := fresh "x" in
      destruct (lookup_lt_is_Some_2 t i ltac:(fs_solve)) as [x H]
  end.

(** Arithmetic modulo [2^64], exact when in range. *)
Ltac fs_arith :=
  match goal with
  | |- context [add_n ?n ?m] => rewrite (add_n_small n m) by fs_solve
  | |- context [sub_n ?n ?m] => rewrite (sub_n_small n m) by fs_solve
  end.

(** Decisions: rewrite those the context decides, else case on one, first of
the specification ([decide]), then of the program ([bool_decide]); branches
contradicting the context are closed. *)
Ltac fs_decided :=
  match goal with
  | |- context [bool_decide ?P] =>
      first [ rewrite (bool_decide_eq_true_2 P) by fs_solve
            | rewrite (bool_decide_eq_false_2 P) by fs_solve ]
  | |- context [@decide ?P ?d] =>
      first [ rewrite (@decide_True _ P d) by fs_solve
            | rewrite (@decide_False _ P d) by fs_solve ]
  end.

Ltac fs_kill := try (exfalso; fs_solve).

Ltac fs_split :=
  match goal with
  | |- context [@decide ?P ?d] => let H := fresh "Hd" in destruct (@decide P d) as [H|H]; fs_kill
  | |- context [@bool_decide ?P ?d] =>
      let H := fresh "Hd" in destruct (@bool_decide_reflect P d) as [H|H]; fs_kill
  | |- context [match ?o with Some _ => _ | None => _ end] =>
      lazymatch o with Some _ => fail | None => fail | _ => idtac end;
      let H := fresh "Ho" in destruct o eqn:H; fs_kill
  | |- context [if ?b then _ else _] =>
      lazymatch b with true => fail | false => fail | _ => idtac end;
      let H := fresh "Hb" in destruct b eqn:H; fs_kill
  end.

(** ** The loop *)

Ltac fs_step :=
  first [ fs_reduce | fs_reduce_hook | fs_proj | fs_lit | fs_lookup | fs_facts_hook
        | fs_arith | fs_call_hook | fs_case_hook | fs_decided | fs_new_lookup | fs_split ].

Ltac fs_run := repeat (first [solve [fs_finish_hook] | fs_step]).
