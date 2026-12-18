From elpi Require Import elpi.
From stdpp Require Import prelude.
From RecordUpdate Require Import RecordUpdate.
From S3K.Verif.Lib Require Import Wp WpTactics.

(** * Custom rewrite databases and conversion for records *)

Elpi Db barocq.db lp:{{
  % A rewriting lemma and a tag saying what it is about: the tag that
  % [Barocq.rewrite] or [Barocq.abs] gave it.
  pred barocq.rewrite o:string, o:constant.
  % [barocq.lhs F L P]: the left-hand side of lemma [L] has head constant [F]
  % and skeleton [P]: its variables and lambda-terms (e.g. type class
  % instances, not normalized the same way everywhere) are [barocq_hole].
  pred barocq.lhs o:constant, o:constant, o:term.
}}.

(** The wildcard of the skeletons of left-hand sides. *)
Definition barocq_hole : unit := tt.

Elpi File barocq.register lp:{{

  % [register Tag L] records the equation [L] under [Tag], indexed by the
  % head constant and the skeleton of its left-hand side.
  pred register i:string, i:constant.
  register Tag L :-
    coq.env.typeof (const L) Ty,
    std.assert! (lhs-skel Ty P, skel-head P F)
      "Barocq: not an equation whose left-hand side is headed by a constant",
    coq.elpi.accumulate _ "barocq.db" (clause _ _ (barocq.rewrite Tag L)),
    coq.elpi.accumulate _ "barocq.db" (clause _ _ (barocq.lhs F L P)).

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
}}.

(** ** Hand-written lemmas *)

(** [Barocq.rewrite "tag" L] records the equation [L] under [tag]. It rewrites
where its left-hand side matches. *)

(* FIXME handle tags other than "abs" with plain hint rewrite dbs *)

Elpi Command Barocq.rewrite.
Elpi Accumulate Db barocq.db.
Elpi Accumulate File barocq.register.
Elpi Accumulate lp:{{
  main [str Tag, str LName] :-
    coq.locate LName (const L),
    register Tag L.
}}.

(** ** Rewriting with the recorded lemmas *)

Ltac barocq_rw_all L := rewrite ?L in *.
Ltac barocq_rw_goal L := rewrite ?L.
Ltac barocq_rw_in L H := rewrite ?L in H.
Ltac barocq_erw_goal L := try (erewrite L by wp_pre).
Ltac barocq_erw_in L H := try (erewrite L in H by wp_pre).

(** [barocq_simpl "tag"] rewrites with the lemmas recorded in [barocq.db]
under [tag]; [barocq_esimpl "tag"] also with lemmas whose premises are proved
by [wp_pre]. Both take the location [in H] or [in *]; the default is the goal. *)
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

  pred hyp-names i:list prop, o:list (pair id term).
  hyp-names [] [].
  hyp-names [decl _ Na Ty | Ds] [pr N Ty | Ns] :- !, coq.name->id Na N, hyp-names Ds Ns.
  hyp-names [_ | Ds] Ns :- hyp-names Ds Ns.

  % [simpl Mode Tag Loc G GL]: Mode is "rw" or "erw"; Loc is the goal, a
  % hypothesis or everywhere.
  pred simpl i:string, i:string, i:argument, i:goal, o:list sealed-goal.
  simpl Mode Tag (str "goal") (goal _ _ Ty _ _ as G) GL :- !,
    relevant Tag [Ty] Cs,
    if (Mode = "rw") (Tac = "barocq_rw_goal") (Tac = "barocq_erw_goal"),
    rewrite-all Tac Cs (seal G) GL.
  simpl Mode Tag (trm H) (goal Ctx _ _ _ _ as G) GL :- !,
    coq.typecheck H HTy ok, relevant Tag [HTy] Cs, hyp-name Ctx H N,
    if (Mode = "rw") (Tac = "barocq_rw_in") (Tac = "barocq_erw_in"),
    rewrite-all-in Tac Cs N (seal G) GL.
  simpl "rw" Tag (str "*") (goal Ctx _ Ty _ _ as G) GL :- !,
    hyp-types Ctx Hs, relevant Tag [Ty|Hs] Cs, rewrite-all "barocq_rw_all" Cs (seal G) GL.
  simpl "erw" Tag (str "*") (goal Ctx _ _ _ _ as G) GL :- !,
    hyp-names Ctx Ns,
    simpl "erw" Tag (str "goal") G GL0,
    std.fold Ns GL0 (p\ gs\ gs'\ sigma N HTy Cs\ p = pr N HTy,
      relevant Tag [HTy] Cs,
      std.map gs (g\ g'\ rewrite-all-in "barocq_erw_in" Cs N g g') Gss,
      std.flatten Gss gs') GL.

  solve (goal _ _ _ _ [str Mode, str Tag, Loc] as G) GL :- simpl Mode Tag Loc G GL.
}}.

Tactic Notation "barocq_simpl" string(tag) :=
  repeat progress (elpi barocq_simpl "rw" ltac_string:(tag) "goal").

Tactic Notation "barocq_simpl" string(tag) "in" hyp(H) :=
  repeat progress (elpi barocq_simpl "rw" ltac_string:(tag) ltac_term:(H)).

Tactic Notation "barocq_simpl" string(tag) "in" "*" :=
  repeat progress (elpi barocq_simpl "rw" ltac_string:(tag) "*").

Tactic Notation "barocq_esimpl" string(tag) :=
  repeat progress (elpi barocq_simpl "erw" ltac_string:(tag) "goal").

Tactic Notation "barocq_esimpl" string(tag) "in" hyp(H) :=
  repeat progress (elpi barocq_simpl "erw" ltac_string:(tag) ltac_term:(H)).

Tactic Notation "barocq_esimpl" string(tag) "in" "*" :=
  repeat progress (elpi barocq_simpl "erw" ltac_string:(tag) "*").

(** ** Projections of updated records

[record_simpl] reduces [proj (set g f r)] to [f (proj r)] if [proj] is [g], to
[proj r] otherwise. By a traversal of the term: trying lemmas on large terms is
slow. It takes the location [in H] or [in *]; the default is the goal. *)

Ltac record_change_goal T := change T.

Ltac record_change_hyp H T := change T in H.

Elpi Tactic record_simpl.
Elpi Accumulate lp:{{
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

  pred call-change i:string, i:list argument, i:goal, o:list sealed-goal.
  call-change Tac Args G GL :-
    coq.ltac.open (g\ gl\ coq.ltac.call Tac Args g gl ok) (seal G) GL.

  solve (goal _ _ Ty _ [] as G) GL :- !,
    rec-simp Ty Ty',
    if (Ty' = Ty) (GL = [seal G]) (call-change "record_change_goal" [trm Ty'] G GL).
  solve (goal _ _ _ _ [trm H] as G) GL :- !,
    coq.typecheck H HTy ok, rec-simp HTy HTy',
    if (HTy' = HTy) (GL = [seal G]) (call-change "record_change_hyp" [trm H, trm HTy'] G GL).
  % The goal, or else one hypothesis; the Ltac entry points repeat.
  solve (goal Ctx _ Ty _ [str "*"] as G) GL :- !,
    rec-simp Ty Ty',
    if (not (Ty' = Ty)) (call-change "record_change_goal" [trm Ty'] G GL)
       (if (rec-hyp Ctx X HTy') (call-change "record_change_hyp" [trm X, trm HTy'] G GL)
           (GL = [seal G])).
}}.

Tactic Notation "record_simpl" := repeat progress (elpi record_simpl).

Tactic Notation "record_simpl" "in" hyp(H) := repeat progress (elpi record_simpl ltac_term:(H)).

Tactic Notation "record_simpl" "in" "*" := repeat progress (elpi record_simpl "*").

(** The pure functions recorded (tag "pure") are rewritten in the facts
that a run introduces and in its side conditions. *)
Ltac wp_pure_hyp_hook H ::= barocq_esimpl "pure" in H.

