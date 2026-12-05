From stdpp Require Import prelude.
From compcert Require Import Integers.
From BarocqComp Require Import Option Barray Intop.
From Ltac2 Require Ltac2.
From S3K.Verif.Lib Require Import Word Wp WordZify.

(** * Automation for weakest preconditions

[wp_run] executes a Barocq computation symbolically, one primitive at a time.
Each step is chosen by the head symbol of the computation, so the tactic does
no search and does not backtrack. What it cannot decide (concrete conditions
whose value is unknown) becomes a case split with the condition as hypothesis.
The leaves are the postcondition applied to the final concrete result. *)

(** ** Side conditions

Two kinds of side conditions arise in a run. Bounds ([wp_bound]): array
indices in bounds, values of sums and differences that do not wrap, non-zero
words. They are arithmetic, solved by [word_lia] (in [WordZify]), which knows
the meaning of words, their operations and, through instances that a project
declares, its constants. Preconditions of specifications ([wp_pre]): typically
invariants and equations of abstractions, found in the context or derived by
project-specific lemmas, else bounds.

[word_lia] uses only the facts in the context: project-specific facts that
invariants imply are added by [wp_bound_hook]. *)

(** Normalize word comparisons and index conversions to natural numbers, so
that facts and goals match syntactically (e.g. the conditions of a
specification).

The normal form of words is fixed here, not by the project: it is a property
of Barocq's machine words, which this library already gives a meaning to
([word_lia]). A project extends it in three ways only: the meaning of its pure
functions (tag "pure", in [Gen]), the reduction of its own projections
([wp_hyp_hook]), and further rules in [wp_norm] about words. *)
Create Rewrite HintDb wp_norm.
#[export] Hint Rewrite usize_to_nat_of_u64 ltu_nat cmpu_le_nat cmpu_ge_nat cmpu_gt_nat cmpu_ne_eq eq_dec_bool
  int_cmpu_ne_eq int_eq_dec_bool w2n_of_u32
  @length_insert I64_of_u64_id w2n_repr_0 w2n_repr_1 int_unsigned_repr_0 int_unsigned_repr_1 : wp_norm.
#[export] Hint Rewrite <- @bool_decide_not @bool_decide_or @bool_decide_and : wp_norm.

(** Turn [bool_decide] equations in the context into the propositions they decide. *)
Ltac wp_unfold_decisions :=
  repeat match goal with
  | H : bool_decide _ = true |- _ => apply bool_decide_eq_true_1 in H
  | H : bool_decide _ = false |- _ => apply bool_decide_eq_false_1 in H
  end.

(** Record the bound implied by every known lookup, once. *)
Ltac wp_lookup_bounds :=
  repeat match goal with
  | H : ?t !! ?i = Some _ |- _ =>
    lazymatch goal with
    | _ : i < length t |- _ => fail
    | _ => pose proof (lookup_lt_Some _ _ _ H)
    end
  end.

(** Project-specific preparation of bounds: facts that invariants imply, and
the reduction of terms that [word_lia] would read as atoms (e.g. projections of
updated records); extend with [::=]. *)
Ltac wp_bound_hook := idtac.

(** ** Normal form on entry

[wp_norm_hyp] puts a fact in normal form once, when a run introduces it into
the context: the condition of a branch, the result of a read of an array, and
the postcondition of a specification once opened ([wp_open]). Side conditions
then normalize their goal only ([wp_prepare]).

What it is for: the terms that instantiation introduces, which no statement
can put in normal form in advance.
- Terms of the code: conditions are the code's comparisons ([Int64.ltu] etc.);
  the index of a read, and the arguments of a specification, are the code's
  words ([USIZE.of_u64], sums, projections of updated records).
- Terms of an instance: a generic specification (e.g. [cap_read_post], over
  the fields of [CapRepr]) is stated with the projections of a class, which
  [wp_hyp_hook] reduces to the fields of the records of the instance.
Normal form: comparisons as propositions on [w2n] values, the pure functions
of the program as their meaning (tag "pure", in [Gen]), [usize] indices as
[w2n], [w2n] of sums and differences that do not wrap as sums and differences
([wp_norm]), and what the project's hook adds.

What it is not for:
- Specifications written outside normal form. A specification states its
  pre- and postconditions in normal form, in terms of its own variables;
  [wp_norm_hyp] only deals with what substituting the call's arguments and the
  instance introduces.
- Deriving facts. Bounds that invariants imply are added by [wp_bound_hook]
  where side conditions need them, not at entry.
- Unfolding definitions or computing: it rewrites with [wp_norm], the
  recorded pure functions and the hook only, towards the normal form above.
It runs on every fact a run introduces: what it does must stay cheap, and
idempotent on facts already in normal form. *)

(** Project-specific normalization of a fact entering the context (e.g. the
projections of a generic specification's class, reduced to the fields of the
instance's records); extend with [::=]. *)
Ltac wp_hyp_hook H := idtac.

(** The meaning of the pure functions of the program (e.g. checks, as the
propositions they decide), in a fact and in a side condition. Set by [Gen]
(tag "pure"). *)
Ltac wp_pure_hyp_hook H := idtac.
Ltac wp_pure_goal_hook := idtac.

Ltac wp_norm_hyp H :=
  wp_pure_hyp_hook H;
  autorewrite with wp_norm in H;
  (* [wp_norm] has turned [negb (bool_decide P)] into [bool_decide (¬ P)]
     ([bool_decide_not]); a false negation is [P], decidable *)
  lazymatch type of H with
  | bool_decide _ = true => apply bool_decide_eq_true_1 in H
  | bool_decide (¬ _) = false => apply bool_decide_eq_false_1, dec_stable in H
  | bool_decide _ = false => apply bool_decide_eq_false_1 in H
  | _ => idtac
  end;
  wp_hyp_hook H.

(** Prepare a bound: its goal only is normalized; the facts in the
context are already (see above). *)
Ltac wp_prepare :=
  wp_pure_goal_hook;
  autorewrite with wp_norm;
  wp_unfold_decisions;
  wp_lookup_bounds;
  wp_bound_hook.

(** Solve a bound, or fail. *)
Ltac wp_bound :=
  wp_prepare;
  first [ done | eassumption | word_lia | congruence ].

(** Project-specific solver of preconditions that are not bounds (e.g. an
invariant implied by the invariants in the context); extend with [::=]. It
must solve the goal or fail. *)
Ltac wp_pre_hook := fail.

(** Solve a precondition of a specification, or fail: from the context, by the
project's solver, or as a bound. *)
Ltac wp_pre :=
  first [ eassumption | done | solve [wp_pre_hook] | wp_bound ].

(** Decide a concrete condition [b = true] / [b = false], or fail. *)
Ltac wp_cond :=
  wp_prepare;
  first [ apply bool_decide_eq_true_2 | apply bool_decide_eq_false_2 | idtac ];
  first [ done | word_lia | congruence ].

(** ** Stepping *)

(** Project-specific steps for computations the core rules do not know, typically
unfolding a callee or applying its specification; extend with [::=]. *)
Ltac wp_hook := fail "wp: no rule for this computation".

(** The facts that come with the elements looked up (e.g. what the invariant
of a table says about one of its slots), for the lookups declared after the
hypothesis [M]: those that a read or an opened postcondition introduced. Set by
[Gen] ([wp_lookup_facts_since]), filled by recording lemmas with
[Barocq.lookup]. *)
Ltac wp_lookup_hook M := idtac.

Ltac wp_branch :=
  lazymatch goal with
  | |- wp (if ?b then _ else _) _ =>
    first [ (* a result variable (e.g. from a specification): case on it *)
            is_var b; destruct b
          | apply wp_if_true; [solve [wp_cond] |]
          | apply wp_if_false; [solve [wp_cond] |]
          | let H := fresh "Hcond" in apply wp_if; intros H; wp_norm_hyp H ]
  end.

Ltac wp_step :=
  cbv beta zeta;
  lazymatch goal with
  | |- wp (Option.ret _) _ => apply wp_ret
  | |- wp (Some _) _ => apply wp_ret
  | |- wp (Option.bind _ _) _ => apply wp_bind
  | |- wp (Option.bind2 _ _) _ => apply wp_bind2
  | |- wp (Barray.get _ _) _ =>
      first [ eapply wp_get; [solve [wp_bound] |]
            | let H := fresh "Hv" in let M := fresh "Hmark" in
              pose proof I as M; apply wp_get_lt;
              [solve [wp_bound] | intros ?v H; wp_norm_hyp H; wp_lookup_hook M; clear M]
            | fail 1 "wp: Barray.get: the index is not proved in bounds by wp_bound" ]
  | |- wp (Barray.set _ _ _) _ =>
      first [ apply wp_set; [solve [wp_bound] |]
            | fail 1 "wp: Barray.set: the index is not proved in bounds by wp_bound" ]
  | |- wp (if _ then _ else _) _ => wp_branch
  | |- wp _ _ => wp_hook
  end.

(** Split a postcondition hypothesis into its existential witnesses and conjuncts. *)
Ltac wp_open H :=
  (* the marker of the facts introduced: [destruct] puts the components of [H]
     where [H] is, so the marker goes just above it (in the order of the
     context, older first: [move M after H] does that) *)
  let M := fresh "Hmark" in pose proof I as M; move M after H;
  cbv beta zeta in H;
  repeat match type of H with
  | ex _ => destruct H as [? H]
  | _ /\ _ => let H' := fresh "Hpost" in destruct H as [H' H]; wp_norm_hyp H'
  end;
  try wp_norm_hyp H;
  wp_lookup_hook M; clear M.

(** Use a specification [spec : ... -> wp m P] for the computation [m] at hand.
Its preconditions not given as arguments are solved by assumption
(instantiating the specification's remaining arguments) or as side conditions.
The result is introduced as [r] and the postcondition is opened. A boolean
result is cased on immediately, since postconditions typically distinguish its
values; another result that the postcondition gives ([r = _]) is substituted.
Used by the specification database ([wp_hook], in [Gen]). *)
Ltac wp_use_spec spec :=
  let r := fresh "r" in
  let H := fresh "Hpost" in
  eapply wp_mono;
  [ eapply spec; solve [wp_pre]
  | intros r H;
    lazymatch type of r with
    | bool => destruct r; cbv beta zeta iota in H; wp_open H
    | _ => wp_open H;
           (* a result given by the postcondition is substituted *)
           repeat match goal with E : r = _ |- _ => subst r end
    end ].

(** The same by hand, for the computation at hand possibly under binds. *)
Ltac wp_apply spec :=
  cbv beta zeta;
  lazymatch goal with
  | |- wp (Option.bind _ _) _ => apply wp_bind; wp_apply spec
  | |- wp _ _ => wp_use_spec spec
  end.

(** ** Indices

Normalize array indices computed by the concrete code: [usize] conversions
become [w2n], and [w2n] of a sum or a difference becomes a sum or a difference
where it cannot wrap, and [w2n] of a remainder by a non-zero word becomes a
remainder ([w2n_add], [w2n_sub], [w2n_modu] in [wp_norm], with their premises
proved by [wp_bound]). [autorewrite] tries the first occurrence of each lemma
only: where its premise is not proved, it leaves that occurrence and the later
ones as they are. *)
#[export] Hint Rewrite w2n_add w2n_sub int_unsigned_sub_nat w2n_modu using wp_bound : wp_norm.

Ltac idx_norm := autorewrite with wp_norm in *.

(** ** Running

[wp_run_with init sync] runs until every goal is a postcondition. Its two
arguments are thunks ([fun _ => tac]) that let a caller simplify the
postcondition as the run goes, e.g. the abstract side of a refinement: [init]
before the run, and [sync] after each step that establishes a result (not
after binds and returns), with the result of the step. [wp_run] is the plain
run, which does neither. *)
Ltac wp_step_sync sync :=
  lazymatch goal with
  | |- wp (Option.ret _) _ => wp_step
  | |- wp (Some _) _ => wp_step
  | |- wp (Option.bind _ _) _ => wp_step
  | |- wp (Option.bind2 _ _) _ => wp_step
  | |- wp _ _ => wp_step; sync ()
  end.

(** Where a run stopped short of a postcondition, report the computation and
the error of its step, without changing the goal. In Ltac2, which can read the
message of a failure. *)
Module WpReport.
  Import Ltac2.Ltac2.
  Ltac2 Type exn ::= [ WpStepApplies ].

  (** The message of a failure, without the wrapper [Init.Internal err:( )]
  that Ltac2 puts around the errors of Ltac1. *)
  Ltac2 message_of_exn (e : exn) : string :=
    let s := Message.to_string (Message.of_exn e) in
    let n := String.length s in
    let pre := "err:(" in
    let k := String.length pre in
    let rec find i :=
      if Int.lt n (Int.add i (Int.add k 1)) then None
      else if String.equal (String.sub s i k) pre then Some (Int.add i k)
      else find (Int.add i 1) in
    match find 0 with
    | Some i => String.sub s i (Int.sub (Int.sub n i) 1)
    | None => s
    end.

  Ltac2 report (m : constr) (step : unit -> unit) :=
    match Control.case (fun () => step (); Control.zero WpStepApplies) with
    | Err WpStepApplies => ()
    | Err e =>
      Message.print
        (Message.concat (Message.of_string "wp_run: stopped at ")
          (Message.concat (Message.of_constr m)
            (Message.concat (Message.break 1 2) (Message.of_string (message_of_exn e)))))
    | Val _ => ()
    end.
  (** From Ltac1: the computation [m] and the [sync] thunk of the run. *)
  Ltac2 report1 (m : Ltac1.t) (sync : Ltac1.t) :=
    report (Option.get (Ltac1.to_constr m))
      (fun () => ltac1:(sync |- wp_step_sync sync) sync).
End WpReport.

Ltac wp_report sync :=
  lazymatch goal with
  | |- wp ?m _ => let rep := ltac2:(m sync |- WpReport.report1 m sync) in rep m sync
  end.

Ltac wp_run_with init sync :=
  init ();
  repeat (lazymatch goal with |- wp _ _ => wp_step_sync sync end);
  try wp_report sync; cbv beta.

Ltac wp_run := wp_run_with ltac:(fun _ => idtac) ltac:(fun _ => idtac).

(** ** Small helpers

[lookup_sync] reads through an update of a table at another index: a lookup
in [<[i := x]> t] at [j], with [i <> j] a bound, is a lookup in [t]. *)
Ltac lookup_sync :=
  repeat match goal with
  | H : <[?i := _]> ?t !! ?j = Some _ |- _ => rewrite list_lookup_insert_ne in H by wp_bound
  end.

(** Split the conjunctions of the hypothesis [H]. *)
Ltac split_hyp H :=
  repeat match type of H with
  | _ /\ _ => let H' := fresh "Hc" in destruct H as [H' H]
  end.

(** A word computed from bounded values is non-zero: a bound. *)
Ltac word_nonzero := first [ done | wp_bound ].
