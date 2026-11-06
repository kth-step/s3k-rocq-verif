From elpi Require Import elpi.
From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.

(** * Generators for Barocq boilerplate

Commands that derive the lemmas every refinement proof about a Barocq program
needs about its types and constants, from the shallow embedding itself:

- [Barocq.words M "prefix"]: the value of each closed word constant of module
  [M] whose name starts with [prefix];
- [Barocq.record R]: for every pair of fields [f], [g] of record [R], what [f]
  reads after an update of [g] (RecordUpdate's [r <| g := v |>]);
- [Barocq.enum E]: that decoding inverts encoding for an enumeration [E] with
  Barocq's [E_to_Z] and [E_of_Z], and that the encoding is injective.

The generated lemmas are recorded in the data base [barocq.db]; the tactic
[barocq_simpl] rewrites with all of them. Generic: nothing here depends on a
particular Barocq program. *)

Elpi Db barocq.db lp:{{
  % A generated rewriting lemma, tagged with what it is about: "words" for word
  % constants, the record or enumeration name otherwise.
  pred barocq.rewrite o:string, o:constant.
  % The constants a lemma's left-hand side mentions: the lemma can only rewrite
  % where they all occur.
  pred barocq.mentions o:constant, o:list gref.
}}.

(** ** Word constants *)

Elpi Command Barocq.words.
Elpi Accumulate Db barocq.db.
Elpi Accumulate lp:{{

  pred prefix? i:string, i:string.
  prefix? P S :-
    PL is size P, SL is size S, PL =< SL, P is substring S 0 PL.

  % [word-value C] derives [C_unsigned : Int64.unsigned C = n].
  pred word-value i:constant.
  word-value C :-
    coq.env.typeof (const C) Ty,
    coq.unify-eq Ty {{ int64 }} ok,
    T = {{ Int64.unsigned lp:{{ global (const C) }} }},
    coq.reduction.vm.norm T {{ Z }} V,
    Stmt = {{ lp:T = lp:V }},
    coq.elaborate-skeleton {{ eq_refl }} Stmt Bo ok,
    Name is {coq.gref->id (const C)} ^ "_unsigned",
    coq.env.add-const Name Bo Stmt @opaque! L,
    coq.elpi.accumulate _ "barocq.db" (clause _ _ (barocq.rewrite "words" L)),
    coq.elpi.accumulate _ "barocq.db" (clause _ _ (barocq.mentions L [const C])).

  % Derive the value of a module item if it is a constant named with the prefix.
  pred word-item i:string, i:module-item.
  word-item P (gref (const C)) :- prefix? P {coq.gref->id (const C)}, !, word-value C.
  word-item _ _.

  main [str M, str P] :-
    coq.locate-module M MP,
    coq.env.module MP Items,
    std.forall Items (word-item P).
}}.

(** ** Records *)

Elpi Command Barocq.record.
Elpi Accumulate Db barocq.db.
Elpi Accumulate lp:{{

  % [get-set Tag R PI PJ] derives [PI_set_PJ], what [PI] reads after updating [PJ].
  pred get-set i:string, i:term, i:constant, i:constant.
  get-set Tag R PI PJ :-
    coq.env.typeof (const PJ) (prod _ _ (_\ TJ)),
    FI = global (const PI), FJ = global (const PJ),
    if (PI = PJ)
       (Stmt = {{ forall (r : lp:R) (v : lp:TJ), lp:FI (RecordSet.set lp:FJ (fun _ => v) r) = v }})
       (Stmt = {{ forall (r : lp:R) (v : lp:TJ), lp:FI (RecordSet.set lp:FJ (fun _ => v) r) = lp:FI r }}),
    coq.elaborate-skeleton Stmt _ Stmt1 ok,
    coq.elaborate-skeleton {{ fun _ _ => eq_refl }} Stmt1 Bo ok,
    Name is {coq.gref->id (const PI)} ^ "_set_" ^ {coq.gref->id (const PJ)},
    coq.env.add-const Name Bo Stmt1 @opaque! L,
    coq.elpi.accumulate _ "barocq.db" (clause _ _ (barocq.rewrite Tag L)),
    coq.elpi.accumulate _ "barocq.db" (clause _ _ (barocq.mentions L [const PI, const PJ])).

  pred somes i:list (option constant), o:list constant.
  somes [] [].
  somes [some C|Cs] [C|Ds] :- !, somes Cs Ds.
  somes [_|Cs] Ds :- somes Cs Ds.

  main [str RName] :-
    coq.locate RName (indt I),
    coq.env.projections I Ps, somes Ps Fs,
    R = global (indt I),
    std.forall Fs (fi\ std.forall Fs (fj\ get-set RName R fi fj)).
}}.

(** ** Enumerations *)

(** An encoding with a left inverse is injective. *)
Lemma enum_to_Z_inj {A} (f : A -> Z) (g : Z -> option A) :
  (forall a, g (f a) = Some a) -> forall a b, f a = f b -> a = b.
Proof. intros H a b E. apply (inj Some). by rewrite <- (H a), <- (H b), E. Qed.

Ltac barocq_enum_roundtrip := intros []; reflexivity.

Elpi Command Barocq.enum.
Elpi Accumulate Db barocq.db.
Elpi Accumulate lp:{{

  main [str EName] :-
    coq.locate EName (indt I),
    E = global (indt I),
    ToZ = global {coq.locate {calc (EName ^ "_to_Z")} },
    OfZ = global {coq.locate {calc (EName ^ "_of_Z")} },
    % [E_of_Z_to_Z : forall e, E_of_Z (E_to_Z e) = Some e], by computation on
    % each constructor
    coq.elaborate-skeleton {{ forall e : lp:E, lp:OfZ (lp:ToZ e) = Some e }} _ Stmt ok,
    coq.elaborate-skeleton _ Stmt Bo1 ok,
    coq.ltac.collect-goals Bo1 [G] [],
    coq.ltac.open (g\ gl\ coq.ltac.call "barocq_enum_roundtrip" [] g gl ok) G [],
    coq.env.add-const {calc (EName ^ "_of_Z_to_Z")} Bo1 Stmt @opaque! RT,
    coq.elpi.accumulate _ "barocq.db" (clause _ _ (barocq.rewrite EName RT)),
    OfZ = global OfZR, ToZ = global ToZR,
    coq.elpi.accumulate _ "barocq.db" (clause _ _ (barocq.mentions RT [OfZR, ToZR])),
    % [E_to_Z_inj : forall a b, E_to_Z a = E_to_Z b -> a = b]
    coq.elaborate-skeleton {{ enum_to_Z_inj lp:ToZ lp:OfZ lp:{{ global (const RT) }} }} TyInj BoInj ok,
    coq.env.add-const {calc (EName ^ "_to_Z_inj")} BoInj TyInj @opaque! _.
}}.

(** ** Rewriting with the generated lemmas *)

Ltac barocq_rw H := rewrite ?H in *.
Ltac barocq_rw_goal H := rewrite ?H.

(** [barocq_simpl] rewrites, in the goal and all hypotheses, with every lemma
recorded in [barocq.db]; [barocq_simpl "tag"] only with those tagged [tag];
[barocq_simpl "tag" goal] only in the goal, which is much cheaper. *)
Elpi Tactic barocq_simpl.
Elpi Accumulate Db barocq.db.
Elpi Accumulate lp:{{

  % [rewrite-all Tac Lemmas G GL] calls the Ltac rewriting tactic [Tac] with each lemma.
  pred rewrite-all i:string, i:list constant, i:sealed-goal, o:list sealed-goal.
  rewrite-all _ [] G [G].
  rewrite-all Tac [C|Cs] G GL :-
    coq.ltac.open (g\ gl\ coq.ltac.call Tac [trm (global (const C))] g gl ok) G [G1], !,
    rewrite-all Tac Cs G1 GL.

  % [relevant Tag Where Cs]: the lemmas tagged [Tag] whose mentioned constants
  % all occur in one of the terms [Where].
  pred relevant i:string, i:list term, o:list constant.
  relevant Tag Where Cs :-
    std.map Where (w\ d\ coq.env.term-dependencies w d) Deps,
    std.findall (barocq.rewrite Tag _) Rs,
    std.map Rs (r\ c\ r = barocq.rewrite _ c) All,
    std.filter All (c\ sigma Ms\ barocq.mentions c Ms,
                       std.exists Deps (d\ std.forall Ms (m\ coq.gref.set.mem m d))) Cs.

  pred hyp-types i:list prop, o:list term.
  hyp-types [] [].
  hyp-types [decl _ _ T|Ds] [T|Ts] :- !, hyp-types Ds Ts.
  hyp-types [def _ _ T _|Ds] [T|Ts] :- !, hyp-types Ds Ts.
  hyp-types [_|Ds] Ts :- hyp-types Ds Ts.

  solve (goal _ _ Ty _ [str Tag, str "goal"] as G) GL :- !,
    relevant Tag [Ty] Cs, rewrite-all "barocq_rw_goal" Cs (seal G) GL.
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
