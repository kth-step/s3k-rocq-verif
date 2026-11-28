From elpi Require Import elpi.
From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From Stdlib Require ZifyClasses.
From S3K.Verif.Lib Require Import Word Wp WordZify WpTactics.

(** * Generators for Barocq boilerplate

Commands that derive the lemmas every refinement proof about a Barocq program
needs about its types and constants, from the shallow embedding itself:

- [Barocq.words M "prefix"]: the value of each closed word constant of module
  [M] whose name starts with [prefix], as a lemma [C_unsigned] and as a Zify
  instance [C_zify], to be registered with [Add Zify CstOp C_zify] (Elpi
  cannot issue that command);
- [Barocq.rewrite "tag" L]: record an existing equation [L] (e.g. one written
  by hand, such as the projections of a type class instance);
- [Barocq.pure L]: record the meaning [L : ... -> f xs = R xs] of a function
  [f] outside the option monad, which runs then rewrite with.

The lemmas are recorded in the data base [barocq.db], tagged; the tactic
[barocq_simpl] rewrites with them. Fields of updated records
(RecordUpdate's [r <| g := v |>]) need no lemmas: [barocq_simpl "records"]
reduces them directly. Tactics extend what they simplify by
recording lemmas under a tag, not by redefining a tactic, so that independent
files compose. Generic: nothing here depends on a particular Barocq program. *)

Elpi Db barocq.db lp:{{
  % A rewriting lemma and a tag saying what it is about: the tag that
  % [Barocq.rewrite] or [Barocq.abs] gave it.
  pred barocq.rewrite o:string, o:constant.
  % The constants a lemma's left-hand side mentions: the lemma can only rewrite
  % where they all occur.
  pred barocq.mentions o:constant, o:list gref.
  % [barocq.lhs F L P]: the left-hand side of lemma [L] has head constant [F]
  % and skeleton [P]: its variables and lambda-terms (e.g. type class
  % instances, not normalized the same way everywhere) are [barocq_hole].
  pred barocq.lhs o:constant, o:constant, o:term.
}}.

(** The wildcard of the skeletons of left-hand sides. *)
Definition barocq_hole : unit := tt.

Elpi File barocq.gen lp:{{

  % [register Tags L Ms] records lemma [L] under each of [Tags], as only
  % rewriting where the constants [Ms] occur.
  pred register i:list string, i:constant, i:list gref.
  register Tags L Ms :-
    std.forall Tags (t\ coq.elpi.accumulate _ "barocq.db" (clause _ _ (barocq.rewrite t L))),
    coq.elpi.accumulate _ "barocq.db" (clause _ _ (barocq.mentions L Ms)),
    coq.env.typeof (const L) Ty,
    if (lhs-skel Ty P, skel-head P F)
       (coq.elpi.accumulate _ "barocq.db" (clause _ _ (barocq.lhs F L P)))
       true.

  pred skel-head i:term, o:constant.
  skel-head (app [global (const F) | _]) F :- !.
  skel-head (global (const F)) F.

  pred hole o:term.
  hole {{ barocq_hole }}.

  pred skel i:term, o:term.
  skel (fun _ _ _) H :- !, hole H.
  skel (app L) (app L') :- !, std.map L skel L'.
  skel T T.

  pred lhs-skel i:term, o:term.
  lhs-skel (prod _ _ F) P :- !, hole H, lhs-skel (F H) P.
  lhs-skel (app [_, _, Lhs, _]) P :- skel Lhs P.

  % The constants of the left-hand side of the equation [... -> lhs = rhs],
  % computed under the binders of the statement.
  pred lhs-deps i:term, o:list gref.
  lhs-deps (prod N T F) Ms :- !, @pi-decl N T x\ lhs-deps (F x) Ms.
  lhs-deps Eq Ms :-
    coq.unify-eq Eq {{ @eq _ lp:Lhs _ }} ok,
    coq.env.term-dependencies Lhs S,
    coq.gref.set.elements S Ms.

  pred prefix? i:string, i:string.
  prefix? P S :-
    PL is size P, SL is size S, PL =< SL, P is substring S 0 PL.

  % ** Word constants

  % [word-value C] derives [C_unsigned : Int64.unsigned C = n] and the Zify
  % instance [C_zify : CstOp C] of value [n].
  pred word-value i:constant.
  word-value C :-
    T = {{ Int64.unsigned lp:{{ global (const C) }} }},
    coq.reduction.vm.norm T {{ Z }} V,
    Stmt = {{ lp:T = lp:V }},
    coq.elaborate-skeleton {{ eq_refl }} Stmt Bo ok,
    Name is {coq.gref->id (const C)} ^ "_unsigned",
    coq.env.add-const Name Bo Stmt @opaque! L,
    Inst = {{ @ZifyClasses.mkcst int64 Z lp:{{ global (const C) }} Inj_int64_Z lp:V lp:{{ global (const L) }} }},
    std.assert-ok! (coq.typecheck Inst ITy) "Barocq.words: ill-typed Zify instance",
    IName is {coq.gref->id (const C)} ^ "_zify",
    coq.env.add-const IName Inst ITy @transparent! _.

  pred word? i:constant.
  word? C :- coq.env.typeof (const C) Ty, coq.unify-eq Ty {{ int64 }} ok.

  % Derive the value of a module item if it is a word constant named with the
  % prefix.
  pred word-item i:string, i:module-item.
  word-item P (gref (const C)) :-
    prefix? P {coq.gref->id (const C)}, word? C, !, word-value C.
  word-item _ _.

  pred somes i:list (option constant), o:list constant.
  somes [] [].
  somes [some C|Cs] [C|Ds] :- !, somes Cs Ds.
  somes [_|Cs] Ds :- somes Cs Ds.
}}.

(** ** Word constants *)

Elpi Command Barocq.words.
Elpi Accumulate Db barocq.db.
Elpi Accumulate File barocq.gen.
Elpi Accumulate lp:{{
  main [str M, str P] :-
    coq.locate-module M MP,
    coq.env.module MP Items,
    std.forall Items (word-item P).
}}.

(** ** Abstraction functions

[Barocq.abs F], for an abstraction function [F : S -> T] between records,
defined field by field as [fun x => {| P1 := A1 x; ...; Pn := An x |}] where
each [Ai] reads [x] only through its fields, derives
- for every field [P] of [T], [F_P : P (F x) = A x], what [P] reads in an
  abstraction;
- for every field [g] of [S], [F_set_g : F (x <| g := v |>) = F x <| P := A' |>
  ...], how the abstraction changes when [g] does: the fields of [T] that read
  [g] are updated (with [g x] replaced by [v] in their definition), and none
  otherwise ([F (x <| g := v |>) = F x]).

The lemmas are tagged with the name of [F] and "abs". *)

Elpi Command Barocq.abs.
Elpi Accumulate Db barocq.db.
Elpi Accumulate File barocq.gen.
Elpi Accumulate lp:{{

  % [proj-eq FT PT A X E]: E is [P (F x) = A x].
  pred proj-eq i:term, i:term, i:(term -> term), i:term, o:term.
  proj-eq FT PT A X {{ lp:PT (lp:FT lp:X) = lp:AX }} :- AX = A X.

  % [set-rhs G X V Ps As R0 R]: R0 updated at the fields Ps whose definitions As
  % read field G of X, with [G X] replaced by V.
  pred set-rhs i:constant, i:term, i:term, i:list (option constant), i:list term, i:term, o:term.
  set-rhs _ _ _ [] [] R R.
  set-rhs G X V [some P|Ps] [A|As] R0 R :-
    ((copy (app [global (const G), X]) V :- !) => copy A A'),
    if (A' = A) (R1 = R0)
       (R1 = {{ RecordSet.set lp:{{ global (const P) }} (fun _ => lp:A') lp:R0 }}),
    set-rhs G X V Ps As R1 R.
  set-rhs G X V [none|Ps] [_|As] R0 R :- set-rhs G X V Ps As R0 R.

  % [add-lemma FName Name Stmt Proof Ms]: the proof is [Proof], by computation.
  pred add-lemma i:string, i:string, i:term, i:term, i:list gref.
  add-lemma FName Name Stmt Proof Ms :-
    std.assert-ok! (coq.elaborate-skeleton Stmt _ Stmt1) "Barocq.abs: ill-typed statement",
    std.assert-ok! (coq.elaborate-skeleton Proof Stmt1 Bo) "Barocq.abs: not by computation",
    coq.env.add-const Name Bo Stmt1 @opaque! L,
    register [FName, "abs"] L Ms.

  main [str FStr] :-
    coq.locate FStr (const F), FT = global (const F), FName = {coq.gref->id (const F)},
    coq.env.const F (some (fun _ S Body)) _,
    coq.env.typeof (const F) (prod _ _ (_\ global (indt TI))),
    S = global (indt SI),
    coq.env.projections TI TPs,
    coq.env.projections SI SPs0, somes SPs0 SPs,
    % the definitions of the fields of [T], as functions of [x]
    (pi x\ Body x = app [global (indc _) | Args x]),
    % field projections
    std.length TPs NT, std.iota NT Ns,
    std.forall2 TPs Ns (po\ n\ sigma P PName Name A E\
      if (po = some P)
        ((pi x\ std.nth n (Args x) (A x)),
         (pi x\ proj-eq FT (global (const P)) A x (E x)),
         coq.gref->id (const P) PName,
         Name is FName ^ "_" ^ PName,
         add-lemma FName Name (prod `x` S E) {{ fun _ => eq_refl }} [const F, const P])
        true),
    % updates of the fields of [S]
    std.forall SPs (g\ sigma TG Eq Name\
      coq.env.typeof (const g) (prod _ _ (_\ TG)),
      (pi x v\ sigma R\
        set-rhs g x v TPs (Args x) {{ lp:FT lp:x }} R,
        Eq x v = {{ lp:FT (RecordSet.set lp:{{ global (const g) }} (fun _ => lp:v) lp:x) = lp:R }}),
      Name is FName ^ "_set_" ^ {coq.gref->id (const g)},
      add-lemma FName Name (prod `x` S x\ prod `v` TG v\ Eq x v) {{ fun _ _ => eq_refl }}
        [const F, const g]).
}}.

(** ** Hand-written lemmas *)

(** [Barocq.rewrite "tag" L] records the equation [L] under [tag]. It rewrites
where the constants of its left-hand side occur. *)
Elpi Command Barocq.rewrite.
Elpi Accumulate Db barocq.db.
Elpi Accumulate File barocq.gen.
Elpi Accumulate lp:{{
  main [str Tag, str LName] :-
    coq.locate LName (const L),
    coq.env.typeof (const L) Ty,
    std.assert! (lhs-deps Ty Ms) "Barocq.rewrite: not an equation",
    register [Tag] L Ms.
}}.

(** ** Pure functions

Not every function of a Barocq program is in the option monad: checks
([... : bool]) and computations on words are plain functions. Their
specification is an equation [L : ... -> f xs = R xs], where [R] is the
meaning of [f]: typically a [bool_decide] of a proposition on [w2n] values,
or the function of the specification that [f] implements.

[Barocq.pure L] records [L] (tagged "pure"). [wp_run] rewrites with it in the
facts it introduces (the conditions of branches, in particular) and in the
side conditions it proves ([wp_pure_hyp_hook], [wp_pure_goal_hook] below),
when its premises are proved by [wp_pre]; [barocq_simpl "pure" erewrite]
rewrites with it in a goal. A lemma whose premises are not proved does not
rewrite. Its left-hand side must match the terms of the code syntactically:
state it on variables or on the fields of records, not on the projections of
a type class. *)

Elpi Command Barocq.pure.
Elpi Accumulate Db barocq.db.
Elpi Accumulate File barocq.gen.
Elpi Accumulate lp:{{
  main [str LName] :-
    coq.locate LName (const L),
    coq.env.typeof (const L) Ty,
    std.assert! (lhs-deps Ty Ms) "Barocq.pure: not an equation",
    register ["pure"] L Ms.
}}.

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
Ltac wp_db := elpi wp_spec.
Ltac wp_hook ::= wp_db.

(** ** Facts of lookups

An element looked up in a table comes with what the invariants of the table
say about it, and with its relation to the abstract element. [Barocq.lookup L]
records a lemma [L : ... -> t !! i = Some v -> ... -> Q] whose other premises
(the invariants, or facts about [v]) are found in the context. When a run
introduces lookups ([wp_lookup_hook]: after a read, and after a postcondition
is opened), the facts [Q] of every recorded lemma that applies to them are
added, split and in normal form; a lemma whose premises are not in the context
adds nothing. Specifications then need not state these facts.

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
  | _ => wp_norm_hyp H; wp_fact_dedup H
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



(** ** Rewriting with the recorded lemmas *)

Ltac barocq_rw H := rewrite ?H in *.
Ltac barocq_rw_goal H := rewrite ?H.
Ltac barocq_rw_in L H := rewrite ?L in H.
Ltac barocq_change_goal T := change T.
Ltac barocq_change_hyp H T := change T in H.
(* For lemmas with hypotheses that determine variables of the right-hand
   side (e.g. a lookup), found in the context or proved as side conditions. *)
Ltac barocq_erw_goal H := try (erewrite H by wp_pre).
Ltac barocq_erw_in L H := try (erewrite L in H by wp_pre).

(** [barocq_simpl] rewrites, in the goal and all hypotheses, with every lemma
recorded in [barocq.db]; [barocq_simpl "tag"] only with those tagged [tag];
[barocq_simpl "tag" goal] only in the goal, which is much cheaper;
[barocq_simpl "tag" in H] only in the hypothesis [H]. *)
Elpi Tactic barocq_simpl.
Elpi Accumulate Db barocq.db.
Elpi Accumulate lp:{{

  % [rewrite-all Tac Lemmas G GL] calls the Ltac rewriting tactic [Tac] with each lemma.
  pred rewrite-all i:string, i:list constant, i:sealed-goal, o:list sealed-goal.
  rewrite-all _ [] G [G].
  rewrite-all Tac [C|Cs] G GL :-
    coq.ltac.open (g\ gl\ coq.ltac.call Tac [trm (global (const C))] g gl ok) G [G1], !,
    rewrite-all Tac Cs G1 GL.

  % The same in the hypothesis named [N]. It is looked up by its name in each
  % goal: a rewrite replaces the hypothesis, so that the term that stood for
  % it in one goal is not in the context of the next.
  pred hyp-named i:list prop, i:id, o:term.
  hyp-named [decl X Na _ | _] N X :- coq.name->id Na N, !.
  hyp-named [def X Na _ _ | _] N X :- coq.name->id Na N, !.
  hyp-named [_ | Ds] N X :- hyp-named Ds N X.

  pred rewrite-all-in i:string, i:list constant, i:id, i:sealed-goal, o:list sealed-goal.
  rewrite-all-in _ [] _ G [G].
  rewrite-all-in Tac [C|Cs] N G GL :-
    coq.ltac.open (g\ gl\ sigma Ctx X\ g = goal Ctx _ _ _ _, hyp-named Ctx N X,
      coq.ltac.call Tac [trm (global (const C)), trm X] g gl ok) G [G1], !,
    rewrite-all-in Tac Cs N G1 GL.

  % The name of the hypothesis [H] of the context [Ctx].
  pred hyp-name i:list prop, i:term, o:id.
  hyp-name [decl X Na _ | _] H N :- X == H, !, coq.name->id Na N.
  hyp-name [def X Na _ _ | _] H N :- X == H, !, coq.name->id Na N.
  hyp-name [_ | Ds] H N :- hyp-name Ds H N.

  pred undup i:list constant, o:list constant.
  undup [] [].
  undup [C|Cs] Ds :- std.mem! Cs C, !, undup Cs Ds.
  undup [C|Cs] [C|Ds] :- undup Cs Ds.

  % One-way matching of a skeleton against a term: [barocq_hole] matches any
  % term; nothing of the term is instantiated (its unification variables are
  % Coq evars).
  pred pat-match i:term, i:term.
  pat-match {{ barocq_hole }} _ :- !.
  pat-match _ T :- var T, !, fail.
  pat-match (app Ps) (app Ts) :- !,
    std.length Ps N, std.length Ts N, std.forall2 Ps Ts pat-match.
  pat-match (global G) (global G') :- !, G = G'.
  pat-match (app _) _ :- !, fail.
  pat-match (global _) _ :- !, fail.
  pat-match P T :- not (not (P = T)).

  % The subterms of a term that are applications of, or are, constants.
  pred redex i:term, o:term.
  redex T _ :- var T, !, fail.
  redex (app [global (const _) | _] as T) T.
  redex (global (const _) as T) T.
  redex (app L) S :- std.mem L X, redex X S.
  redex (fun _ Ty F) S :- redex Ty S ; pi x\ redex (F x) S.
  redex (prod _ Ty F) S :- redex Ty S ; pi x\ redex (F x) S.
  redex (let _ Ty B F) S :- redex Ty S ; redex B S ; pi x\ redex (F x) S.
  redex (match T R Bs) S :- redex T S ; redex R S ; std.mem Bs B, redex B S.

  pred redex-head i:term, o:constant.
  redex-head (app [global (const F) | _]) F :- !.
  redex-head (global (const F)) F.

  % [relevant Tag Where Cs]: the lemmas tagged [Tag] whose left-hand side
  % matches a subterm of one of the terms [Where]. Failed rewrites are
  % expensive; the lemmas are indexed by the head constant of their
  % left-hand side.
  pred relevant-lemma i:string, i:list term, o:constant.
  relevant-lemma Tag Where L :-
    std.mem Where W, redex W N, redex-head N F,
    barocq.lhs F L P, barocq.rewrite Tag L, pat-match P N.

  pred relevant i:string, i:list term, o:list constant.
  relevant Tag Where Cs :-
    std.findall (relevant-lemma Tag Where _) Sols,
    std.map Sols (s\ l\ s = relevant-lemma _ _ l) All0,
    undup All0 Cs.

  pred hyp-types i:list prop, o:list term.
  hyp-types [] [].
  hyp-types [decl _ _ T|Ds] [T|Ts] :- !, hyp-types Ds Ts.
  hyp-types [def _ _ T _|Ds] [T|Ts] :- !, hyp-types Ds Ts.
  hyp-types [_|Ds] Ts :- hyp-types Ds Ts.

  % The tag "records": projections of updated records, [proj (set g f r)],
  % reduced to [f (proj r)] if [proj] is [g], to [proj r] otherwise. By a
  % traversal of the term, without lemmas: trying lemmas on large terms is
  % slow.
  pred set-app i:term, o:term, o:term, o:term.
  set-app (app [global (const S), _, _, Proj, _, F, R]) Proj F R :-
    coq.locate "RecordSet.set" (const S).

  pred proj-head i:term, o:constant, o:list term, o:term.
  proj-head (app [global (const P) | Args]) P Ps X :-
    coq.env.projection? P N, std.length Args K, K is N + 1, !,
    std.split-at N Args Ps [X].

  pred same-proj i:constant, i:list term, i:term.
  same-proj P [] (global (const P)) :- !.
  same-proj P Ps (app [global (const P) | Ps]).

  pred beta i:term, i:term, o:term.
  beta (fun _ _ B) X (B X) :- !.
  beta F X (app [F, X]).

  % [rec-step T T']: one reduction at the root of [T].
  pred rec-step i:term, o:term.
  rec-step T T' :-
    proj-head T P Ps X, set-app X G F R,
    std.append Ps [R] Args, coq.mk-app (global (const P)) Args PR,
    if (same-proj P Ps G) (beta F PR T') (T' = PR).

  % [rec-simp T T']: everywhere in [T], bottom-up.
  pred rec-simp i:term, o:term.
  rec-simp (app L) T' :- !, std.map L rec-simp L', rec-root (app L') T'.
  rec-simp (fun N Ty F) (fun N Ty' F') :- !, rec-simp Ty Ty', pi x\ rec-simp (F x) (F' x).
  rec-simp (prod N Ty F) (prod N Ty' F') :- !, rec-simp Ty Ty', pi x\ rec-simp (F x) (F' x).
  rec-simp (let N Ty B F) (let N Ty' B' F') :- !,
    rec-simp Ty Ty', rec-simp B B', pi x\ rec-simp (F x) (F' x).
  rec-simp (match T R Bs) (match T' R' Bs') :- !,
    rec-simp T T', rec-simp R R', std.map Bs rec-simp Bs'.
  rec-simp T T.

  pred rec-root i:term, o:term.
  rec-root T T'' :- rec-step T T', !, rec-simp T' T''.
  rec-root T T.

  % The first hypothesis that simplifies, and its simplified type.
  pred rec-hyp i:list prop, o:term, o:term.
  rec-hyp [decl X _ Ty | _] X Ty' :- rec-simp Ty Ty', not (Ty' = Ty), !.
  rec-hyp [_ | Ds] X Ty' :- rec-hyp Ds X Ty'.

  solve (goal _ _ Ty _ [str "records", str "goal"] as G) GL :- !,
    rec-simp Ty Ty',
    if (Ty' = Ty) (GL = [seal G])
       (coq.ltac.open (g\ gl\ coq.ltac.call "barocq_change_goal" [trm Ty'] g gl ok) (seal G) GL).
  solve (goal _ _ _ _ [str "records", str "hyp", trm H] as G) GL :- !,
    coq.typecheck H HTy ok, rec-simp HTy HTy',
    if (HTy' = HTy) (GL = [seal G])
       (coq.ltac.open (g\ gl\ coq.ltac.call "barocq_change_hyp" [trm H, trm HTy'] g gl ok) (seal G) GL).
  % Everywhere: the goal, or else one hypothesis; [barocq_simpl] repeats.
  solve (goal Ctx _ Ty _ [str "records"] as G) GL :- !,
    rec-simp Ty Ty',
    if (not (Ty' = Ty))
       (coq.ltac.open (g\ gl\ coq.ltac.call "barocq_change_goal" [trm Ty'] g gl ok) (seal G) GL)
       (if (rec-hyp Ctx X HTy')
           (coq.ltac.open (g\ gl\ coq.ltac.call "barocq_change_hyp" [trm X, trm HTy'] g gl ok) (seal G) GL)
           (GL = [seal G])).

  solve (goal _ _ Ty _ [str Tag, str "goal"] as G) GL :- !,
    relevant Tag [Ty] Cs, rewrite-all "barocq_rw_goal" Cs (seal G) GL.
  solve (goal Ctx _ _ _ [str Tag, str "hyp", trm H] as G) GL :- !,
    coq.typecheck H HTy ok, relevant Tag [HTy] Cs, hyp-name Ctx H N,
    rewrite-all-in "barocq_rw_in" Cs N (seal G) GL.
  solve (goal Ctx _ _ _ [str Tag, str "erewrite", str "hyp", trm H] as G) GL :- !,
    coq.typecheck H HTy ok, relevant Tag [HTy] Cs, hyp-name Ctx H N,
    rewrite-all-in "barocq_erw_in" Cs N (seal G) GL.
  solve (goal _ _ Ty _ [str Tag, str "erewrite"] as G) GL :- !,
    relevant Tag [Ty] Cs, rewrite-all "barocq_erw_goal" Cs (seal G) GL.
  solve (goal Ctx _ Ty _ [str Tag] as G) GL :- !,
    hyp-types Ctx Hs, relevant Tag [Ty|Hs] Cs, rewrite-all "barocq_rw" Cs (seal G) GL.
  solve (goal Ctx _ Ty _ [] as G) GL :-
    hyp-types Ctx Hs, relevant _ [Ty|Hs] Cs, rewrite-all "barocq_rw" Cs (seal G) GL.
}}.

(** Ltac entry points, so that users need not import Elpi themselves. *)
(** Repeated until nothing changes: on nested record updates, rewriting the
outer projection exposes the next one. *)
Tactic Notation "barocq_simpl" := repeat progress (elpi barocq_simpl).
Tactic Notation "barocq_simpl" string(tag) :=
  repeat progress (elpi barocq_simpl ltac_string:(tag)).
Tactic Notation "barocq_simpl" string(tag) "goal" :=
  repeat progress (elpi barocq_simpl ltac_string:(tag) "goal").
Tactic Notation "barocq_simpl" string(tag) "erewrite" :=
  repeat progress (elpi barocq_simpl ltac_string:(tag) "erewrite").
Tactic Notation "barocq_simpl" string(tag) "in" hyp(H) :=
  repeat progress (elpi barocq_simpl ltac_string:(tag) "hyp" ltac_term:(H)).
Tactic Notation "barocq_simpl" string(tag) "erewrite" "in" hyp(H) :=
  repeat progress (elpi barocq_simpl ltac_string:(tag) "erewrite" "hyp" ltac_term:(H)).

(** The pure functions recorded ([Barocq.pure]) are rewritten in the facts
that a run introduces and in its side conditions. *)
Ltac wp_pure_hyp_hook H ::= barocq_simpl "pure" erewrite in H.
Ltac wp_pure_goal_hook ::= barocq_simpl "pure" erewrite.

(** Fields of updated records ("records"), then the values of abstractions of
words ("values"), leaving all other terms (in particular record updates)
untouched; [field_norm_goal] in the goal only. *)
Ltac field_norm := barocq_simpl "records"; barocq_simpl "values".
Ltac field_norm_goal := barocq_simpl "records" goal; barocq_simpl "values" goal.

(** Lemmas with premises are tagged "cond", and rewritten with
[barocq_simpl "cond" erewrite]: in the goal only, where their premises are
found in the context or proved by [wp_pre]. For example, the values of sums
and differences of words, where they do not wrap. *)
Elpi Barocq.rewrite "cond" w2n_add.
Elpi Barocq.rewrite "cond" w2n_sub.
