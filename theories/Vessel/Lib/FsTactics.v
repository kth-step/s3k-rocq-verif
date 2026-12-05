From stdpp Require Import prelude.
From Stdlib Require Import Lia Zify.
From Ltac2 Require Import Ltac2.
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

The project supplies the rules of the hooks below. *)

(** ** Hooks

Each hook is an Ltac2 mutable definition [fs_*_rules], called through an
Ltac1 tactic [fs_*_hook]; it fails until the project sets it. A project sets
a hook with [#[export] Ltac2 Set], so its rules are active exactly where the
file that sets it is imported, and adds a rule after the existing ones with
[fs_or]:
[[
#[export] Ltac2 Set fs_call_rules as prev := fun () => fs_or prev (fun () => ltac1:(my_rule)).
]]
[fs_or t1 t2] runs [t1], and [t2] if [t1] fails, without backtracking into
either afterwards (as [first [t1 | t2]] in Ltac1). *)

Ltac2 fs_or (t1 : unit -> unit) (t2 : unit -> unit) : unit :=
  Control.once (fun () => Control.plus t1 (fun _ => t2 ())).

Ltac2 fs_no_rule () : unit := Control.zero (Tactic_failure None).

(** Reduction of the program's operations (e.g. [cbn] with the instance). *)
Ltac2 mutable fs_reduce_rules () : unit := fs_no_rule ().
(** Projections of record updates (see [fs_proj_at]). *)
Ltac2 mutable fs_proj_rules () : unit := fs_no_rule ().
(** Facts about the elements looked up, added once (e.g. from an invariant). *)
Ltac2 mutable fs_facts_rules () : unit := fs_no_rule ().
(** Further solving of side conditions. *)
Ltac2 mutable fs_solve_rules () : unit := fs_no_rule ().
(** Calls of helpers with a lemma: rewrite them, possibly after instantiating
an existential lemma. *)
Ltac2 mutable fs_call_rules () : unit := fs_no_rule ().
(** Matches of the specification with a case lemma. *)
Ltac2 mutable fs_case_rules () : unit := fs_no_rule ().
(** Close the goal once both sides are values. *)
Ltac2 mutable fs_finish_rules () : unit := fs_no_rule ().

Set Default Proof Mode "Classic".

Ltac fs_reduce_hook := ltac2:(fs_reduce_rules ()).
Ltac fs_proj_hook := ltac2:(fs_proj_rules ()).
Ltac fs_facts_hook := ltac2:(fs_facts_rules ()).
Ltac fs_solve_hook := ltac2:(fs_solve_rules ()).
Ltac fs_call_hook := ltac2:(fs_call_rules ()).
Ltac fs_case_hook := ltac2:(fs_case_rules ()).
Ltac fs_finish_hook := ltac2:(fs_finish_rules ()).

(** ** Solving side conditions *)

(** [lia] without the conversion of [/] and [mod] to equations, which
[ZifyNat] switches on for every [lia]: it scans the whole context at every
call, and the side conditions have no division. *)
Ltac fs_lia :=
  intros; Zify.zify_pre_hook; zify_elim_let; zify_op; (zify_iter_specs); zify_saturate;
  Zify.zify_post_hook; xlia zchecker.

(** [fast_done] first, and Std++'s [done] (costly when it fails) last; the
modulus as a hypothesis for [lia] rather than rewritten everywhere. *)
Ltac fs_solve :=
  first [ fast_done | eassumption | fs_solve_hook
        | let Hm := fresh "Hm" in pose proof modulus64 as Hm; fs_lia | done ].

(** ** Steps *)

(** Binds and boolean connectives of known values. *)
Ltac fs_reduce := progress cbn [Option.bind Option.ret negb andb orb fst snd fmap option_fmap option_map].

(** A projection [pr] of a record update: the new value, or the old field.
Primitive projections are matched only when named, so the project lists its
projections in [fs_proj_rules], calling [fs_proj_at] for each. *)
Ltac fs_proj_at pr :=
  match goal with
  | |- context [pr (@set ?R ?T ?f ?inst ?g ?r)] =>
      let t := constr:(pr (@set R T f inst g r)) in
      first [ let v := eval cbv beta in (g (f r)) in progress change t with v
            | progress change t with (pr r) ]
  end.

(** Only when the goal has a record update. *)
Ltac fs_proj := lazymatch goal with |- context [@set _ _ _ _ _ _] => fs_proj_hook end.

(** Literals of [WordRel], computed. *)
Ltac fs_lit :=
  match goal with
  | |- context [lit_n ?z] => let v := eval vm_compute in (lit_n z) in change (lit_n z) with v
  | |- context [lit_n32 ?z] => let v := eval vm_compute in (lit_n32 z) in change (lit_n32 z) with v
  end.

(** Lookups: known ones, in updated lists, and new ones of an index in range. *)
Ltac fs_lookup :=
  match goal with
  | H : ?t !! ?i = Some _ |- _ => lazymatch goal with |- context [t !! i] => rewrite H end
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

(** Arithmetic modulo [2^64], exact when in range. Guarded so that the
bounds are not attempted (and fail, at every step) before they can hold:
[add_n] only on arguments without [add_n]/[sub_n] (inner ones first),
[sub_n n m] only once a hypothesis mentions both [n] and [m] (unless [m] is a
numeral), e.g., after the specification decided [m <= n]. *)
Ltac fs_related a b :=
  match goal with H : context [a] |- _ => match type of H with context [b] => idtac end end.

Ltac fs_flat n := lazymatch n with context [add_n _ _] => fail | context [sub_n _ _] => fail | _ => idtac end.

Ltac fs_arith :=
  match goal with
  | |- context [add_n ?n ?m] => fs_flat n; fs_flat m; rewrite (add_n_small n m) by fs_solve
  | |- context [sub_n ?n ?m] =>
      first [ lazymatch m with O => idtac | S _ => idtac end | fs_related n m ];
      rewrite (sub_n_small n m) by fs_solve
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

Ltac fs_loop := repeat (first [solve [fs_finish_hook] | fs_step]).

(** The finish of goals that are not those of the project's finish:
equations (helper lemmas [F_G ops_A args = rhs]), their conjunctions and
existentials (the witness found by unification, then the rest stepped
again), and arithmetic, with the implications of the context specialized to
the hypotheses they need. Tried only once no step applies. *)
Ltac fs_close :=
  lazymatch goal with
  | |- _ /\ _ => split; fs_close
  | |- ex _ => eexists; fs_close
  | |- ?a = ?a => reflexivity
  | |- ret ?x = ?r => change (Some x = r); fs_close
  | |- Some _ = Some _ => f_equal; fs_close
  | |- _ =>
      first [ repeat match goal with H : ?P -> _, H' : ?P |- _ => specialize (H H') end; fs_solve
            | progress fs_loop; fs_close ]
  end.

Ltac fs_run := fs_loop; try solve [fs_close].
