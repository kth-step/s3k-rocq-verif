From stdpp Require Import prelude.
From compcert Require Import Integers.
From BarocqComp Require Import Option Barray Intop.
From S3K.Verif Require Import Wp Arith.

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
(** The values of the small constants of the code. *)
Lemma w2n_repr_0 : w2n (Int64.repr 0) = 0%nat.
Proof. done. Qed.
Lemma w2n_repr_1 : w2n (Int64.repr 1) = 1%nat.
Proof. done. Qed.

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

(** Solve a side condition, or fail. *)
Ltac wp_side :=
  wp_prepare;
  first [ done | eassumption | rep_lia | (small_word_facts; rep_lia)
        | word_lia_goal_w2n w2n | congruence ].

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
            | let H := fresh "Hv" in apply wp_get_lt; [solve [wp_side] | intros ?v H; wp_norm_hyp H] ]
  | |- wp (Barray.set _ _ _) _ => apply wp_set; [solve [wp_side] |]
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

(** Use a proved specification [spec : wp m P] for the computation [m] at
hand (possibly under binds). The result is introduced as [r] and the
postcondition is opened. A boolean result is cased on immediately, since
postconditions typically distinguish its values. *)
Ltac wp_apply spec :=
  cbv beta zeta;
  lazymatch goal with
  | |- wp (Option.bind _ _) _ => apply wp_bind; wp_apply spec
  | |- wp _ _ =>
    let r := fresh "r" in
    let H := fresh "Hpost" in
    eapply wp_mono; [apply spec | intros r H];
    lazymatch type of r with
    | bool => destruct r; cbv beta zeta iota in H; wp_open H
    | _ => wp_open H
    end
  end.

(** Use a specification whose preconditions are in the context: they are
solved by assumption (instantiating the specification's arguments) or as side
conditions. Used by the specification database ([wp_hook], in [Gen]). *)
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

(** Run until every goal is a postcondition. *)
Ltac wp_run :=
  repeat (lazymatch goal with |- wp _ _ => wp_step end); cbv beta.

(** Project-specific synchronization after each step of [wp_run_sync], e.g.
rewriting the other side of a refinement with what the step established;
extend with [::=]. *)
Ltac wp_sync_hook := idtac.

(** Run as [wp_run], synchronizing after each step that establishes a result
(not after binds and returns): the postcondition is then simplified as the run
goes, with the results of the steps. *)
Ltac wp_step_sync :=
  lazymatch goal with
  | |- wp (Option.ret _) _ => wp_step
  | |- wp (Some _) _ => wp_step
  | |- wp (Option.bind _ _) _ => wp_step
  | |- wp (Option.bind2 _ _) _ => wp_step
  | |- wp _ _ => wp_step; wp_sync_hook
  end.

Ltac wp_run_sync :=
  repeat (lazymatch goal with |- wp _ _ => wp_step_sync end); cbv beta.
