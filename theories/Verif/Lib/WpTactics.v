From stdpp Require Import prelude.
From compcert Require Import Integers.
From BarocqComp Require Import Option Barray Intop.
From Ltac2 Require Ltac2.
From S3K.Verif.Lib Require Import Wp Arith.

(** * Automation for weakest preconditions

[wp_run] executes a Barocq computation symbolically, one primitive at a time.
Each step is chosen by the head symbol of the computation, so the tactic does
no search and does not backtrack. What it cannot decide (concrete conditions
whose value is unknown) becomes a case split with the condition as hypothesis.
The leaves are the postcondition applied to the final concrete result. *)

(** ** Side conditions *)

(** Normalize word comparisons and index conversions to natural numbers.
Comparisons with zero go first, as tests on values, before the general word
equality. *)
Create HintDb wp_norm0 discriminated.
#[export] Hint Rewrite eq_zero_nat : wp_norm0.
Create HintDb wp_norm discriminated.
#[export] Hint Rewrite usize_to_nat_of_u64 ltu_nat cmpu_le_nat cmpu_ge_nat cmpu_gt_nat cmpu_ne_eq eq_dec_bool
  @length_insert I64_of_u64_id w2n_repr_0 w2n_repr_1 : wp_norm.
#[export] Hint Rewrite <- @bool_decide_or @bool_decide_and : wp_norm.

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

(** Project-specific facts for side conditions (e.g. invariants); extend with [::=]. *)
Ltac wp_side_hook := idtac.

(** ** Normal form on entry

Facts are put in normal form once, when they enter the context: the conditions
of branches, reads of arrays, and the postconditions of specifications
([wp_norm_hyp]). Side conditions then normalize their goal only. *)

(** Project-specific normalization of one hypothesis (e.g. configuration
constants); extend with [::=]. *)
Ltac wp_hyp_hook H := idtac.

Ltac wp_norm_hyp H :=
  autorewrite with wp_norm0 in H;
  autorewrite with wp_norm in H;
  lazymatch type of H with
  | bool_decide _ = true => apply bool_decide_eq_true_1 in H
  | bool_decide _ = false => apply bool_decide_eq_false_1 in H
  | _ => idtac
  end;
  wp_hyp_hook H.

(** Project-specific rewriting of a new link of a value [w2n w] to
[Int64.unsigned w], e.g. the values of constants; extend with [::=]. *)
Ltac wp_link_hook H := idtac.

(** Link every value [w2n w] in the context to [Int64.unsigned w], once. *)
Ltac wp_w2n_facts :=
  repeat match goal with
  | |- context[w2n ?w] =>
    lazymatch goal with
    | _ : Z.of_nat (w2n w) = _ |- _ => fail
    | _ => let H := fresh "Hw" in pose proof (w2n_unsigned w) as H; wp_link_hook H
    end
  | _ : context[w2n ?w] |- _ =>
    lazymatch goal with
    | _ : Z.of_nat (w2n w) = _ |- _ => fail
    | _ => let H := fresh "Hw" in pose proof (w2n_unsigned w) as H; wp_link_hook H
    end
  end.

(** Project-specific rewriting of the goal after the links, e.g. the values of
constants; extend with [::=]. *)
Ltac wp_side_hook_post := idtac.

(** Record that every word known to be non-zero has a positive value, once. *)
Ltac wp_nonzero_facts :=
  repeat match goal with
  | H : ?w <> Int64.zero |- _ =>
    lazymatch goal with
    | _ : 0 < w2n w |- _ => fail
    | _ => pose proof (w2n_pos w H)
    end
  end.

(** Prepare a side condition: its goal only is normalized; the facts in the
context are already (see above). *)
Ltac wp_prepare :=
  autorewrite with wp_norm0;
  autorewrite with wp_norm;
  wp_unfold_decisions;
  wp_lookup_bounds;
  wp_nonzero_facts;
  wp_side_hook;
  wp_w2n_facts;
  wp_side_hook_post.

(** The values of differences and sums of small words in the goal: they do not
wrap, by the bounds in the context (e.g. of table indices and time slots).
Differences first, as sums may contain them. *)
Ltac small_word_facts :=
  repeat match goal with
  | |- context[Int64.sub ?a ?b] =>
    lazymatch goal with
    | _ : w2n (Int64.sub a b) = _ |- _ => fail
    | _ => assert (w2n (Int64.sub a b) = w2n a - w2n b)%nat by (apply w2n_sub; rep_lia)
    end
  end;
  wp_w2n_facts;
  repeat match goal with
  | |- context[Int64.add ?a ?b] =>
    lazymatch goal with
    | _ : w2n (Int64.add a b) = _ |- _ => fail
    | _ => assert (w2n (Int64.add a b) = w2n a + w2n b)%nat by (apply w2n_add; rep_lia)
    end
  end;
  wp_w2n_facts.

(** Solve a side condition, or fail. A word is non-zero if its value is
([w2n_nonzero]). *)
Ltac wp_side_base :=
  wp_prepare;
  first [ done | eassumption | rep_lia | (small_word_facts; rep_lia)
        | word_lia_goal_w2n w2n | congruence ].

Ltac wp_side :=
  first [ wp_side_base
        | lazymatch goal with |- _ <> Int64.zero => apply w2n_nonzero; wp_side_base end ].

(** Decide a concrete condition [b = true] / [b = false], or fail. *)
Ltac wp_cond :=
  wp_prepare;
  first [ apply bool_decide_eq_true_2 | apply bool_decide_eq_false_2 | idtac ];
  first [ done | rep_lia | (small_word_facts; rep_lia) | word_lia_goal_w2n w2n | congruence ].

(** ** Stepping *)

(** Project-specific steps for computations the core rules do not know, typically
unfolding a callee or applying its specification; extend with [::=]. *)
Ltac wp_hook := fail "wp: no rule for this computation".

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
      first [ eapply wp_get; [solve [wp_side] |]
            | let H := fresh "Hv" in apply wp_get_lt; [solve [wp_side] | intros ?v H; wp_norm_hyp H]
            | fail 1 "wp: Barray.get: the index is not proved in bounds by wp_side" ]
  | |- wp (Barray.set _ _ _) _ =>
      first [ apply wp_set; [solve [wp_side] |]
            | fail 1 "wp: Barray.set: the index is not proved in bounds by wp_side" ]
  | |- wp (if _ then _ else _) _ => wp_branch
  | |- wp _ _ => wp_hook
  end.

(** Split a postcondition hypothesis into its existential witnesses and conjuncts. *)
Ltac wp_open H :=
  cbv beta zeta in H;
  repeat match type of H with
  | ex _ => destruct H as [? H]
  | _ /\ _ => let H' := fresh "Hpost" in destruct H as [H' H]; wp_norm_hyp H'
  end;
  try wp_norm_hyp H.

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
  [ eapply spec; solve [ eassumption | done | wp_side ]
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
become [w2n], and [w2n] of a sum becomes a sum where it cannot wrap. *)
Ltac w2n_arith :=
  repeat match goal with
  | |- context[w2n (Int64.add ?a ?b)] => rewrite (w2n_add a b) by wp_side
  | H : context[w2n (Int64.add ?a ?b)] |- _ => rewrite (w2n_add a b) in H by wp_side
  | |- context[w2n (Int64.sub ?a ?b)] => rewrite (w2n_sub a b) by wp_side
  | H : context[w2n (Int64.sub ?a ?b)] |- _ => rewrite (w2n_sub a b) in H by wp_side
  end.

Ltac idx_norm := rewrite ?usize_to_nat_of_u64 in *; w2n_arith.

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
