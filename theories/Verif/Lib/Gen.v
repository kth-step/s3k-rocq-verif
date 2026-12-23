From elpi Require Import elpi.
From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From Stdlib Require ZifyClasses.
From S3K.Verif.Lib Require Import Word WordZify Simpl.

(** * Generators for boilerplate *)

Elpi File barocq.gen lp:{{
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

(** ** Word constants 


[Barocq.words M "prefix"]: For Barocq word constants of module [M] whose name
start with [prefix], generate a lemma [C_unsigned] relating its value with [Z].
*)

Elpi Command Barocq.words.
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

[barocq_abs] rewrites with these lemmas. *)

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

  % [add-lemma Name Stmt Proof L]: the proof is [Proof], by computation.
  pred add-lemma i:string, i:term, i:term, o:constant.
  add-lemma Name Stmt Proof L :-
    std.assert-ok! (coq.elaborate-skeleton Stmt _ Stmt1) "Barocq.abs: ill-typed statement",
    std.assert-ok! (coq.elaborate-skeleton Proof Stmt1 Bo) "Barocq.abs: not by computation",
    coq.env.add-const Name Bo Stmt1 @opaque! L.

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
    std.forall2 TPs Ns (po\ n\ sigma P PName Name A E L\
      if (po = some P)
        ((pi x\ std.nth n (Args x) (A x)),
         (pi x\ proj-eq FT (global (const P)) A x (E x)),
         coq.gref->id (const P) PName,
         Name is FName ^ "_" ^ PName,
         add-lemma Name (prod `x` S E) {{ fun _ => eq_refl }} L,
         coq.elpi.accumulate _ "barocq.db" (clause _ _ (barocq.abs-proj P F L)))
        true),
    % updates of the fields of [S]
    std.forall SPs (g\ sigma TG Eq Name L\
      coq.env.typeof (const g) (prod _ _ (_\ TG)),
      (pi x v\ sigma R\
        set-rhs g x v TPs (Args x) {{ lp:FT lp:x }} R,
        Eq x v = {{ lp:FT (RecordSet.set lp:{{ global (const g) }} (fun _ => lp:v) lp:x) = lp:R }}),
      Name is FName ^ "_set_" ^ {coq.gref->id (const g)},
      add-lemma Name (prod `x` S x\ prod `v` TG v\ Eq x v) {{ fun _ _ => eq_refl }} L,
      coq.elpi.accumulate _ "barocq.db" (clause _ _ (barocq.abs-set F g L))).
}}.
