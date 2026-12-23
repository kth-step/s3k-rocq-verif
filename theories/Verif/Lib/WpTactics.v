From stdpp Require Import prelude.
From compcert Require Import Integers.
From BarocqComp Require Import Option Barray Intop.
From Ltac2 Require Ltac2.
From S3K.Verif.Lib Require Import Word Wp WordZify.

(** * Automation for weakest preconditions

[wp_run] unwinds the option-monadic fragment of Barocq, using the rules defined
in Wp.v. It tries to solve side conditions to the rules and normalizes branch
conditions introduced by conditionals. *)

(** ** Side conditions

Two kinds of side conditions need to be solved during a run. 1. Array size
in bounds ([wp_bound]) and 2. Preconditions of specifications ([wp_pre]). *)

(** [wp_norm] is used to either normalize an arithmeic goal or a branching
condition introduced as hypothesis to the context. *)

(* NOTE: remove now as it breaks 9.1 build *)
(* Create Rewrite HintDb wp_norm. *)

Create HintDb wp_norm.

#[export] Hint Rewrite usize_to_nat_of_u64 usize_to_nat_of_u32 w2n_of_u32
  @length_insert I64_of_u64_id w2n_repr_0 w2n_repr_1 w2n_int_repr_0 w2n_int_repr_1 : wp_norm.

#[export] Hint Unfold Int64.cmpu Int64.cmp Int.cmpu : wp_norm.

#[export] Hint Rewrite int64_ltu_true int64_ltu_false int64_eq_true int64_eq_false
  int_eq_true int_eq_false : wp_norm.

#[export] Hint Rewrite bool_decide_eq_true bool_decide_eq_false : wp_norm.

(** Boolean connectives into propositional ones, for branch conditions only
([wp_norm_cond]). *)

#[export] Hint Rewrite negb_true_iff negb_false_iff andb_true_iff andb_false_iff
  orb_true_iff orb_false_iff : wp_bool.

(** Record the bound implied by every known lookup once. *)
Ltac wp_lookup_bounds :=
  repeat match goal with
  | H : ?t !! ?i = Some _ |- _ =>
    lazymatch goal with
    | _ : i < length t |- _ => fail
    | _ => pose proof (lookup_lt_Some _ _ _ H)
    end
  end.

(** Project-specific preparation of bounds goal, e.g. posing invariants that
establish bounds conditions, and the reduction of terms that [word_lia] would
read as atoms (e.g. projections of updated records); extend with [::=]. *)
Ltac wp_bound_hook := idtac.

(** ** Normal form on entry

Branch conditions ([wp_norm_cond]) also make boolean connectives propositional;
postconditions ([wp_norm_post]) keep them, for [wp_post_rw]. *)

(** Project-specific normalization of a hypothesis entering the context. *)
Ltac wp_hyp_hook H := idtac.

(** Rewrite the pure functions of the program to their meaning. The project
fills the database [wp_pure]; [try] is for when it does not exist yet. *)
Ltac wp_norm_pure H := try autorewrite with wp_pure in H.

Ltac wp_norm_finish H :=
  autorewrite with wp_norm in H;
  rewrite ?bool_decide_spec in H;
  try apply dec_stable in H;
  wp_hyp_hook H.

Ltac wp_norm_post H :=
  wp_norm_pure H;
  autounfold with wp_norm in H;
  wp_norm_finish H.

(** A fact that a postcondition established, kept as a copy for [wp_post_rw]. *)
Inductive post_fact (P : Prop) : Prop := PostFact (_ : P).

Definition post_fact_get {P} (H : post_fact P) : P := match H with PostFact _ h => h end.

Ltac wp_mark_post H :=
  lazymatch type of H with
  | _ = _ => let H' := fresh "Hrw" in pose proof (PostFact _ H) as H'
  | _ => idtac
  end.

(** [wp_merge] merges two results of the same read ([a = Some x],
[a = Some y], with [y] a variable). *)
Ltac wp_merge :=
  repeat match goal with
  | H1 : ?a = Some ?x, H2 : ?a = Some ?y |- _ =>
    is_var y; assert_fails (constr_eq x y);
    rewrite H1 in H2; injection H2 as <-
  end.

(** [wp_post_rw] rewrites the equations that postconditions established
both in goal and in hypotheses. *)
Ltac wp_post_rw :=
  wp_merge;
  repeat match goal with
  | H : post_fact (?a = ?b) |- _ =>
    lazymatch b with context[a] => fail | _ => idtac end;
    first [ lazymatch goal with |- context[a] => progress rewrite (post_fact_get H) end
          | match goal with
            | H' : ?T |- _ =>
              assert_fails (constr_eq H' H);
              lazymatch T with
              | a = b => fail
              | context[a] => progress rewrite (post_fact_get H) in H'
              end
            end ]
  end;
  cbv iota.

Ltac wp_norm_cond H :=
  wp_norm_pure H;
  autounfold with wp_norm in H;
  autorewrite with wp_bool in H;
  wp_norm_finish H.

(** Prepare a side condition goal on bounds. *)
Ltac wp_bound_prep :=
  autorewrite with wp_norm;
  wp_lookup_bounds;
  wp_bound_hook.

(** Solve a bound side condition, or fail. *)
Ltac wp_bound :=
  wp_bound_prep;
  first [ done | eassumption | congruence | word_lia ].

#[export] Hint Rewrite w2n_add w2n_sub w2n_int_sub w2n_modu w2n_u32_of_u64 using wp_bound : wp_norm.

(** Project-specific solver of preconditions that are not bounds. It
must solve the goal or fail. *)
Ltac wp_pre_hook := fail.

(** Solve a precondition of a specification, or fail: from the context, by the
project's solver, or as a bound. *)
Ltac wp_pre :=
  first [ done | eassumption | solve [wp_pre_hook] | wp_bound ].

(** Decide a concrete condition [b = true] / [b = false], or fail. *)
Ltac wp_cond :=
  autounfold with wp_norm; autorewrite with wp_bool wp_norm;
  first [ done | word_lia | congruence ].

(** ** Stepping *)

(** Project-specific steps for computations the core rules do not know, e.g.
unfolding a callee or applying its specification. *)
Ltac wp_hook := fail "wp: no rule for this computation".

(** Set up facts that come with the elements looked up (e.g. what the
nvariant of a table says about one of its slots), for the lookups declared
after the hypothesis [M]. Set by [WpHooks], filled by recording lemmas with
[Barocq.lookup]. *)
Ltac wp_lookup_hook M := idtac.

Ltac wp_branch :=
  lazymatch goal with
  | |- wp (if ?b then _ else _) _ =>
    first [ (* a result variable (e.g. from a specification): case on it *)
            is_var b; destruct b
          | apply wp_if_true; [solve [wp_cond] |]
          | apply wp_if_false; [solve [wp_cond] |]
          | let H := fresh "Hcond" in apply wp_if; intros H; wp_norm_cond H ]
  end.

Ltac wp_step :=
  cbv beta zeta;
  lazymatch goal with
  | |- wp (Option.ret _) _ => apply wp_ret
  | |- wp (Some _) _ => apply wp_ret
  | |- wp (Option.bind _ _) _ => apply wp_bind
  | |- wp (Barray.get _ _) _ =>
      first [ eapply wp_get; [solve [wp_bound] |]
            | let H := fresh "Hv" in let M := fresh "Hmark" in
              pose proof I as M; apply wp_get_lt;
              [solve [wp_bound] | intros ?v H; wp_norm_post H; wp_mark_post H; wp_lookup_hook M; clear M]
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
  | _ /\ _ => let H' := fresh "Hpost" in destruct H as [H' H]; wp_norm_post H'; try wp_mark_post H'
  end;
  try wp_norm_post H; try wp_mark_post H;
  wp_lookup_hook M; clear M.

(** Use a specification [spec : ... -> wp m P] for the computation [m] at hand.
Its preconditions not given as arguments are solved by assumption
(instantiating the specification's remaining arguments) or as side conditions.
The result is introduced as [r] and the postcondition is opened. A boolean
result is cased on immediately, since postconditions typically distinguish its
values; another result that the postcondition gives ([r = _]) is substituted.
Used by the specification database ([wp_hook], in [WpHooks]). *)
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

Normalize array indices computed by the concrete code. *)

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
  | |- wp _ _ => wp_step; sync ()
  end.

(** Error report for [wp_run]. *)
Module WpReport.
  Import Ltac2.Ltac2.
  Ltac2 Type exn ::= [ WpStepApplies ].

  (** Enable with [#[local] Ltac2 Set WpReport.debug := true.] *)
  Ltac2 mutable debug : bool := false.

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
    if debug then
      match Control.case (fun () => step (); Control.zero WpStepApplies) with
      | Err WpStepApplies => ()
      | Err e =>
        Message.print
          (Message.concat (Message.of_string "wp_run: stopped at ")
            (Message.concat (Message.of_constr m)
              (Message.concat (Message.break 1 2) (Message.of_string (message_of_exn e)))))
      | Val _ => ()
      end
    else ().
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

