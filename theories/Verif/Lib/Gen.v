From elpi Require Import elpi.
From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.Verif.Lib Require Import Wp WpTactics.

(** * Generators for Barocq boilerplate

Commands that derive the lemmas every refinement proof about a Barocq program
needs about its types and constants, from the shallow embedding itself:

- [Barocq.words M "prefix"]: the value of each closed word constant of module
  [M] whose name starts with [prefix];
- [Barocq.types M]: [Barocq.enum] for every enumeration of [M] (an inductive
  [E] with Barocq's [E_to_Z] and [E_of_Z]);
- [Barocq.enum E]: that decoding inverts encoding for an enumeration [E], that
  the encoding is injective, and that every number below the number of
  constructors decodes;
- [Barocq.rewrite "tag" L]: record an existing equation [L] (e.g. one written
  by hand, such as the projections of a type class instance).

The lemmas are recorded in the data base [barocq.db], tagged; the tactic
[barocq_simpl] rewrites with them. Fields of updated records
(RecordUpdate's [r <| g := v |>]) need no lemmas: [barocq_simpl "records"]
reduces them directly. Tactics extend what they simplify by
recording lemmas under a tag, not by redefining a tactic, so that independent
files compose. Generic: nothing here depends on a particular Barocq program. *)

Elpi Db barocq.db lp:{{
  % A rewriting lemma and a tag saying what it is about. A lemma can have
  % several tags: "words" for word constants, "enums" and the enumeration name for enumeration
  % lemmas, and whatever tag [Barocq.rewrite] was given.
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

(** Used by the generated enumeration lemmas. An encoding with a left inverse
is injective. *)
Lemma enum_to_Z_inj {A} (f : A -> Z) (g : Z -> option A) :
  (forall a, g (f a) = Some a) -> forall a b, f a = f b -> a = b.
Proof. intros H a b E. apply (inj Some). by rewrite <- (H a), <- (H b), E. Qed.

Ltac barocq_enum_roundtrip := intros []; reflexivity.

(** Every number below the number of constructors decodes: by cases on the
number, as many as there are constructors. *)
Ltac barocq_enum_total :=
  intros z Hz;
  assert (Hn : exists n, z = Z.of_nat n) by (exists (Z.to_nat z); lia);
  destruct Hn as [n ->];
  repeat (destruct n as [|n]; [eexists; split; reflexivity |]);
  lia.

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

  pred prefix? i:string, i:string.
  prefix? P S :-
    PL is size P, SL is size S, PL =< SL, P is substring S 0 PL.

  % ** Word constants

  % [word-value C] derives [C_unsigned : Int64.unsigned C = n].
  pred word-value i:constant.
  word-value C :-
    T = {{ Int64.unsigned lp:{{ global (const C) }} }},
    coq.reduction.vm.norm T {{ Z }} V,
    Stmt = {{ lp:T = lp:V }},
    coq.elaborate-skeleton {{ eq_refl }} Stmt Bo ok,
    Name is {coq.gref->id (const C)} ^ "_unsigned",
    coq.env.add-const Name Bo Stmt @opaque! L,
    register ["words"] L [const C].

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

  % ** Enumerations

  pred nat-of i:int, o:term.
  nat-of 0 {{ O }} :- !.
  nat-of N {{ S lp:M }} :- N1 is N - 1, nat-of N1 M.

  % [enum-lemmas I ToZ OfZ] derives [E_of_Z_to_Z], [E_to_Z_inj] and [E_of_Z_total].
  pred enum-lemmas i:inductive, i:gref, i:gref.
  enum-lemmas I ToZR OfZR :-
    EName = {coq.gref->id (indt I)},
    E = global (indt I), ToZ = global ToZR, OfZ = global OfZR,
    % [E_of_Z_to_Z : forall e, E_of_Z (E_to_Z e) = Some e], by computation on
    % each constructor
    coq.elaborate-skeleton {{ forall e : lp:E, lp:OfZ (lp:ToZ e) = Some e }} _ Stmt ok,
    coq.elaborate-skeleton _ Stmt Bo1 ok,
    coq.ltac.collect-goals Bo1 [G] [],
    coq.ltac.open (g\ gl\ coq.ltac.call "barocq_enum_roundtrip" [] g gl ok) G [],
    coq.env.add-const {calc (EName ^ "_of_Z_to_Z")} Bo1 Stmt @opaque! RT,
    register [EName, "enums"] RT [OfZR, ToZR],
    % [E_to_Z_inj : forall a b, E_to_Z a = E_to_Z b -> a = b]
    coq.elaborate-skeleton {{ enum_to_Z_inj lp:ToZ lp:OfZ lp:{{ global (const RT) }} }} TyInj BoInj ok,
    coq.env.add-const {calc (EName ^ "_to_Z_inj")} BoInj TyInj @opaque! _,
    % [E_of_Z_total : forall z, (0 <= z < N)%Z -> exists e, E_of_Z z = Some e /\ E_to_Z e = z],
    % with [N] the number of constructors
    coq.env.indt I _ _ _ _ Ks _, std.length Ks N, nat-of N NN, NZ = {{ Z.of_nat lp:NN }},
    coq.elaborate-skeleton
      {{ forall z : Z, (0 <= z < lp:NZ)%Z -> exists e : lp:E, lp:OfZ z = Some e /\ lp:ToZ e = z }}
      _ StmtT ok,
    coq.elaborate-skeleton _ StmtT BoT ok,
    coq.ltac.collect-goals BoT [GT] [],
    coq.ltac.open (g\ gl\ coq.ltac.call "barocq_enum_total" [] g gl ok) GT [],
    coq.env.add-const {calc (EName ^ "_of_Z_total")} BoT StmtT @opaque! _.

  % ** Modules

  % The constant of module items [Items] named [Name].
  pred item-named i:list module-item, i:string, o:gref.
  item-named Items Name (const C) :-
    std.mem Items (gref (const C)), coq.gref->id (const C) Name, !.

  % Derive the lemmas of a module item if it is a record or an enumeration.
  pred type-item i:list module-item, i:module-item.
  type-item Items (gref (indt I)) :-
    EName = {coq.gref->id (indt I)},
    item-named Items {calc (EName ^ "_to_Z")} ToZ,
    item-named Items {calc (EName ^ "_of_Z")} OfZ, !,
    enum-lemmas I ToZ OfZ.
  type-item _ _.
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

(** ** Enumerations *)

Elpi Command Barocq.enum.
Elpi Accumulate Db barocq.db.
Elpi Accumulate File barocq.gen.
Elpi Accumulate lp:{{
  main [str EName] :-
    coq.locate EName (indt I),
    ToZName is EName ^ "_to_Z", OfZName is EName ^ "_of_Z",
    coq.locate ToZName ToZ, coq.locate OfZName OfZ,
    enum-lemmas I ToZ OfZ.
}}.

(** ** All types of a module *)

Elpi Command Barocq.types.
Elpi Accumulate Db barocq.db.
Elpi Accumulate File barocq.gen.
Elpi Accumulate lp:{{
  main [str M] :-
    coq.locate-module M MP,
    coq.env.module MP Items,
    std.forall Items (type-item Items).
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
  % The constants of the left-hand side of the equation [... -> lhs = rhs],
  % computed under the binders of the statement.
  pred lhs-deps i:term, o:list gref.
  lhs-deps (prod N T F) Ms :- !, @pi-decl N T x\ lhs-deps (F x) Ms.
  lhs-deps Eq Ms :-
    coq.unify-eq Eq {{ @eq _ lp:Lhs _ }} ok,
    coq.env.term-dependencies Lhs S,
    coq.gref.set.elements S Ms.

  main [str Tag, str LName] :-
    coq.locate LName (const L),
    coq.env.typeof (const L) Ty,
    std.assert! (lhs-deps Ty Ms) "Barocq.rewrite: not an equation",
    register [Tag] L Ms.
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

  solve (goal _ _ (app [global (const _), _, M, _]) _ [] as G) GL :-
    head M C,
    barocq.spec C L,
    coq.ltac.call "wp_use_spec" [trm (global (const L))] G GL.
  solve _ _ :- coq.ltac.fail _ "wp_spec: no specification applies".
}}.

(** The specifications recorded are the rule of [wp_run] for calls. *)
Ltac wp_db := elpi wp_spec.
Ltac wp_hook ::= wp_db.

(** ** Rewriting with the recorded lemmas *)

Ltac barocq_rw H := rewrite ?H in *.
Ltac barocq_rw_goal H := rewrite ?H.
Ltac barocq_rw_in L H := rewrite ?L in H.
Ltac barocq_change_goal T := change T.
Ltac barocq_change_hyp H T := change T in H.
(* For lemmas with hypotheses that determine variables of the right-hand
   side (e.g. a lookup), found in the context or proved as side conditions. *)
Ltac barocq_erw_goal H := try (erewrite H by first [eassumption | wp_side]).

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

  % The same in one hypothesis [H].
  pred rewrite-all-in i:list constant, i:term, i:sealed-goal, o:list sealed-goal.
  rewrite-all-in [] _ G [G].
  rewrite-all-in [C|Cs] H G GL :-
    coq.ltac.open (g\ gl\ coq.ltac.call "barocq_rw_in" [trm (global (const C)), trm H] g gl ok) G [G1], !,
    rewrite-all-in Cs H G1 GL.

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
  solve (goal _ _ _ _ [str Tag, str "hyp", trm H] as G) GL :- !,
    coq.typecheck H HTy ok, relevant Tag [HTy] Cs, rewrite-all-in Cs H (seal G) GL.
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

(** Fields of updated records ("records"), then the values of abstractions of
words ("values"), leaving all other terms (in particular record updates)
untouched; [field_norm_goal] in the goal only. *)
Ltac field_norm := barocq_simpl "records"; barocq_simpl "values".
Ltac field_norm_goal := barocq_simpl "records" goal; barocq_simpl "values" goal.

(** Lemmas with premises are tagged "cond", and rewritten with
[barocq_simpl "cond" erewrite]: in the goal only, where their premises are
found in the context or proved by [wp_side]. For example, the values of sums
and differences of words, where they do not wrap. *)
Elpi Barocq.rewrite "cond" w2n_add.
Elpi Barocq.rewrite "cond" w2n_sub.
