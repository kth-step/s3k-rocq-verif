From elpi Require Import elpi.
From stdpp Require Import prelude.
From S3K.Verif.Lib Require Import Wp WpTactics.

(** * Specifications and lookup facts used by [wp_run] *)

(** ** Specifications

[Barocq.spec L] records the specification [L : ... -> wp (C ...) Q] under the
constant [C] it specifies. [wp_run] then uses it on calls of [C]
([wp_hook] below), when its preconditions are in the context. *)

Elpi Db barocq.spec.db lp:{{
  pred barocq.spec o:constant, o:constant.
}}.

Elpi Command Barocq.spec.
Elpi Accumulate Db barocq.spec.db.
Elpi Accumulate lp:{{
  pred head i:term, o:constant.
  head (app [global (const C) | _]) C :- !.
  head (global (const C)) C.

  % The constant whose call the statement [... -> wp (C ...) Q] specifies,
  % computed under the binders of the statement.
  pred wp-head i:term, o:constant.
  wp-head (prod N T F) C :- !, @pi-decl N T x\ wp-head (F x) C.
  wp-head (app [global (const W), _, M, _]) C :-
    coq.locate "wp" (const W), head M C.

  main [str LName] :-
    coq.locate LName (const L),
    coq.env.typeof (const L) Ty,
    std.assert! (wp-head Ty C) "Barocq.spec: not a wp statement on a call",
    coq.elpi.accumulate _ "barocq.spec.db" (clause _ _ (barocq.spec C L)).
}}.

Elpi Tactic wp_spec.
Elpi Accumulate Db barocq.spec.db.
Elpi Accumulate lp:{{
  pred head i:term, o:constant.
  head (app [global (const C) | _]) C :- !.
  head (global (const C)) C.

  pred spec-name i:prop, o:string.
  spec-name (barocq.spec _ L) N :- coq.gref->id (const L) N.

  % Use the first of the specifications [Specs] of [CName] that applies, or
  % fail naming them.
  pred use-spec i:list prop, i:string, i:goal, o:list sealed-goal.
  use-spec Specs _ G GL :-
    std.mem Specs (barocq.spec _ L),
    coq.ltac.call "wp_use_spec" [trm (global (const L))] G GL, !.
  use-spec Specs CName _ _ :-
    std.map Specs spec-name Ns, std.string.concat ", " Ns S,
    coq.ltac.fail _ {calc ("wp_spec: no specification of " ^ CName ^ " applies (tried " ^ S ^
      "): its call does not match, or a precondition is not proved by wp_pre")}.

  solve (goal _ _ (app [global (const _), _, M, _]) _ [] as G) GL :-
    head M C, !,
    coq.gref->id (const C) CName,
    std.findall (barocq.spec C _) Specs,
    if (Specs = [])
       (coq.ltac.fail _ {calc ("wp_spec: no specification of " ^ CName ^ " is recorded (Barocq.spec)")})
       (use-spec Specs CName G GL).
  solve _ _ :- coq.ltac.fail _ "wp: no rule for this computation, and it is not a call of a constant".
}}.

(** The specifications recorded are the rule of [wp_run] for calls. *)
Ltac wp_hook ::= elpi wp_spec.

(** ** Facts from lookups

An element looked up in a table comes with what the invariants of the table
say about it, and with its relation to the abstract element. [Barocq.lookup L]
records a lemma [L : ... -> t !! i = Some v -> ... -> Q] about lookup facts
for the element v.

Only the lookups that the step introduced are considered, once its facts are
all in the context (e.g. the later conjuncts of the same postcondition); a
lookup already in the context is not considered again. [wp_lookup_facts]
considers all the lookups in the context, for those that do not come from a
run. *)

Elpi Db barocq.lookup.db lp:{{
  % A lemma giving the facts of a lookup.
  pred barocq.lookup o:constant.
}}.

Elpi Command Barocq.lookup.
Elpi Accumulate Db barocq.lookup.db.
Elpi Accumulate lp:{{
  main [str LName] :-
    coq.locate LName (const L),
    coq.elpi.accumulate _ "barocq.lookup.db" (clause _ _ (barocq.lookup L)).
}}.

(** Remove the fact [H] if the context already has it. *)
Ltac wp_fact_dedup H :=
  let T := type of H in
  try (match goal with H' : T |- _ => assert_fails (constr_eq H H'); clear H end).

(** Add the fact [H]: its conjuncts, each in normal form, unless known. *)
Ltac wp_fact_add H :=
  cbv beta in H;
  lazymatch type of H with
  | _ /\ _ =>
    let H1 := fresh "Hl" in let H2 := fresh "Hl" in
    destruct H as [H1 H2]; wp_fact_add H1; wp_fact_add H2
  | _ => wp_norm_post H; wp_fact_dedup H
  end.

(** The facts of the lemma [L] for the lookup [H], if its other premises are
in the context; nothing otherwise. *)
Ltac wp_lookup_use L H :=
  try (let H0 := fresh "Hl" in
       pose proof H as H0;
       eapply L in H0; [ idtac | solve [eassumption] .. ];
       lazymatch type of H0 with ?T => assert_fails (has_evar T) end;
       wp_fact_add H0).

Elpi Tactic wp_lookup_facts.
Elpi Accumulate Db barocq.lookup.db.
Elpi Accumulate lp:{{
  pred is-lookup i:term.
  is-lookup {{ @eq _ (@lookup _ _ _ _ _ _) (Some _) }}.

  % [lookups Ctx M Ss]: the names of the lookups of the context [Ctx] (the
  % most recent first) declared after the hypothesis [M], all of them if [M]
  % is not given. A lookup is found again by its name in the goals that the
  % lemmas before produce.
  pred lookups i:list prop, i:option term, o:list id.
  lookups [] _ [].
  lookups [decl X _ _|_] (some M) [] :- X = M, !.
  lookups [decl _ N T|Ds] M [S|Ss] :- is-lookup T, !, coq.name->id N S, lookups Ds M Ss.
  lookups [_|Ds] M Ss :- lookups Ds M Ss.

  pred hyp-named i:list prop, i:id, o:term.
  hyp-named Ctx S X :- std.mem Ctx (decl X N _), coq.name->id N S, !.

  % [use-all Pairs G GL]: [wp_lookup_use] for each lemma and lookup.
  pred use-all i:list (pair constant id), i:sealed-goal, o:list sealed-goal.
  use-all [] G [G].
  use-all [pr L S|Ps] G GL :-
    coq.ltac.open (g\ gl\ sigma Ctx X\ g = goal Ctx _ _ _ _, hyp-named Ctx S X,
      coq.ltac.call "wp_lookup_use" [trm (global (const L)), trm X] g gl ok) G [G1], !,
    use-all Ps G1 GL.

  pred run i:goal, i:option term, o:list sealed-goal.
  run (goal Ctx _ _ _ _ as G) M GL :-
    lookups Ctx M Ss,
    if (Ss = []) (GL = [seal G]) (
      std.findall (barocq.lookup _) Cl,
      std.map Cl (c\ l\ c = barocq.lookup l) Ls,
      std.fold Ls [] (l\ acc\ acc'\ sigma P\ std.map Ss (s\ p\ p = pr l s) P, std.append acc P acc') Ps,
      use-all Ps (seal G) GL).

  solve (goal _ _ _ _ [trm M] as G) GL :- !, run G (some M) GL.
  solve (goal _ _ _ _ [] as G) GL :- run G none GL.
}}.

Ltac wp_lookup_facts := elpi wp_lookup_facts.

Ltac wp_lookup_facts_since M := elpi wp_lookup_facts ltac_term:(M).

Ltac wp_lookup_hook M ::= wp_lookup_facts_since M.

