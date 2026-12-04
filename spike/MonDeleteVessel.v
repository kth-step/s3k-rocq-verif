(** * Spike: CoqEAL-style refinement of [Mon_delete]

A generic version of [Mon_delete] (the "vessel") is instantiated twice:

- at the Barocq types and operations, where it is convertible to the
  generated [Mon_delete] ([Mon_delete_C_eq], by [reflexivity]);
- at the ExecSem types ([kernel_t], [cap_t mon_t], [nat]), giving an
  intermediate program [Mon_delete_A] with Barocq's control flow.

The data step (Barocq refines [Mon_delete_A]) is the parametricity theorem
[Mon_delete_G_R] from [derive.param2], applied to one relatedness lemma per
primitive. The functional step ([Mon_delete_A] against [exec_mon_delete]) is
pure reasoning on ExecSem data. [mon_delete_spec'] composes them into the
statement of [MonSpec.mon_delete_spec].

Not part of the build. Compile from the repository root, after [dune build]:
  rocq c -Q _build/default/theories S3K spike/MonDeleteVessel.v *)

From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From elpi.apps Require Import derive.param2.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util config cap kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Wp Abs WordZify.
From S3K.Verif Require Import Config CapAbs MonAbs KernelAbs KernelInv CapSpec.

Import BarrayNotations.
Local Open Scope nat_scope.
Local Open Scope option_monad_scope.

(** ** Parametricity of the building blocks *)

Elpi derive.param2 bool.
Elpi derive.param2 option.
Elpi derive.param2 list.
Elpi derive.param2 Option.ret.
Elpi derive.param2 Option.bind.

(** ** The vessel *)

Section Vessel.

Context {K T C I O E : Type}.
Context (idx_ok : I -> bool).
Context (tget : T -> I -> option C) (tset : T -> I -> C -> option T).
Context (owner_is : C -> O -> bool) (clear_owner : C -> C).
Context (mon_tbl : K -> T) (set_mon_tbl : K -> T -> K) (set_err : K -> E -> K).
Context (e_ok e_acc : E).

Definition Mon_valid_access_G (ks : K) (owner : O) (i : I) : option bool :=
  if idx_ok i then
    let* b1 := tget (mon_tbl ks) i in
    ret (owner_is b1 owner)
  else
    ret false.

Definition Mon_delete_G (ks : K) (owner : O) (i : I) : option K :=
  let* b1 := Mon_valid_access_G ks owner i in
  if b1 then
    let mon_table := mon_tbl ks in
    let* cap :=
      let* b2 := tget mon_table i in
      ret (clear_owner b2)
    in
    let* mon_table := tset mon_table i cap in
    let ks := set_mon_tbl ks mon_table in
    ret (set_err ks e_ok)
  else
    ret (set_err ks e_acc).

End Vessel.

Elpi derive.param2 Mon_valid_access_G.
Elpi derive.param2 Mon_delete_G.

(** ** Concrete instance: the generated code *)

Definition Mon_delete_C : Types_kstate -> u64 -> u64 -> option Types_kstate :=
  Mon_delete_G
    (fun i => Int64.ltu i Config_mon_table_size)
    (fun (t : list Types_mon_t) (i : u64) => t.[i])
    (fun (t : list Types_mon_t) (i : u64) b => t.[i <- b])
    (fun b o => Int64.eq b.(types_mon_t_owner) o)
    (fun b => b <| types_mon_t_owner := Int64.repr 0%Z |>)
    types_kstate_mon_table
    (fun ks t => ks <| types_kstate_mon_table := t |>)
    (fun ks e => ks <| types_kstate_errcode := e |>)
    Error_success Error_invalid_access.

(** The link to the generated code: if [src/] changes and [S3K_ShallowR.v] is
regenerated, this fails rather than the vessel silently drifting. *)
Lemma Mon_delete_C_eq : Mon_delete_C = Mon_delete.
Proof. reflexivity. Qed.

(** ** Abstract instance: ExecSem data, Barocq control flow *)

(** The control fields that [kabs] forgets, carried along unchanged. *)
Definition ctl_t : Type := (u64 * bool)%type.
Definition ctl (kb : Types_kstate) : ctl_t :=
  (kb.(types_kstate_active_pid), kb.(types_kstate_reload)).

Definition kstate_A : Type := (kernel_t * int64 * ctl_t)%type.

Definition tset_A (τ : mon_table_t) (i : nat) (c : option (cap_t mon_t))
  : option mon_table_t :=
  if decide (i < length τ) then Some (<[ i := c ]> τ) else None.

Definition owner_is_A (c : option (cap_t mon_t)) (o : nat) : bool :=
  match c with
  | Some ci => bool_decide (ci.(cowner) = Some o)
  | None => false
  end.

Definition clear_owner_A (c : option (cap_t mon_t)) : option (cap_t mon_t) :=
  (fun ci => ci <| (@cowner mon_t) := None |>) <$> c.

Definition Mon_delete_A : kstate_A -> nat -> nat -> option kstate_A :=
  Mon_delete_G
    (fun i => bool_decide (i < MON_TBL_SZ))
    (fun (τ : mon_table_t) i => τ !! i)
    tset_A owner_is_A clear_owner_A
    (fun k : kstate_A => k.1.1.(kmon_tbl))
    (fun k τ => (k.1.1 <| kmon_tbl := τ |>, k.1.2, k.2))
    (fun k e => (k.1.1, e, k.2))
    Error_success Error_invalid_access.

(** ** Relations *)

(** What the abstraction of a slot forgets and the operations need: an empty
slot is the zero record ([cap_repr_wf]), and [mon_cap_repr_wf]. Both are
local to the slot, so they can live in the relation. *)
Definition slot_ok (b : Types_mon_t) : Prop :=
  (cr_free b = Int64.zero -> b = cr_zero) /\ mon_cap_repr_wf b.

Definition R_C (b : Types_mon_t) (c : option (cap_t mon_t)) : Type :=
  mon_abs b = c /\ slot_ok b.
Definition R_T : list Types_mon_t -> mon_table_t -> Type := list_R _ _ R_C.
Definition R_I (i : u64) (n : nat) : Type := w2n i = n.
Definition R_O (o : u64) (n : nat) : Type := id_abs o = Some n.
Definition R_E (e e' : int64) : Type := e = e'.
Definition R_K (kb : Types_kstate) (k : kstate_A) : Type :=
  kabs kb = k.1.1 /\ kb.(types_kstate_errcode) = k.1.2 /\ ctl kb = k.2 /\ repr_wf kb.

(** ** Relatedness of the primitives *)

Lemma bool_R_of_eq b b' : b = b' -> bool_R b b'.
Proof. intros ->. destruct b'; constructor. Qed.

Lemma R_T_of t : Forall slot_ok t -> R_T t (mon_table_abs t).
Proof.
  induction t as [|b t IH]; intros Hok; [constructor|].
  apply Forall_cons in Hok as [Hb Ht]. constructor; [split; done | by apply IH].
Qed.

Lemma R_T_to t τ : R_T t τ -> mon_table_abs t = τ /\ Forall slot_ok t.
Proof.
  induction 1 as [|b c Hbc t τ _ [IH1 IH2]]; [done|].
  destruct Hbc as [<- Hb]. split; [by rewrite <- IH1 | by constructor].
Qed.

Lemma R_T_length t τ : R_T t τ -> length t = length τ.
Proof. induction 1; simpl; congruence. Qed.

Lemma R_T_lookup t τ n : R_T t τ -> option_R _ _ R_C (t !! n) (τ !! n).
Proof.
  intros H. revert n. induction H as [|b c Hbc t τ _ IH]; intros [|n]; simpl.
  all: try constructor; auto.
Qed.

Lemma R_T_insert t τ n b c :
  R_T t τ -> R_C b c -> R_T (<[ n := b ]> t) (<[ n := c ]> τ).
Proof.
  unfold R_T. intros H Hbc. revert n. induction H as [|b' c' Hbc' t τ Ht IH]; intros [|n]; simpl.
  all: constructor; auto.
Qed.

Lemma idx_ok_R i n :
  R_I i n -> bool_R (Int64.ltu i Config_mon_table_size) (bool_decide (n < MON_TBL_SZ)).
Proof.
  unfold R_I. intros <-. apply bool_R_of_eq. rewrite MON_TBL_SZ_def.
  unfold Int64.ltu. destruct (Coqlib.zlt _ _); symmetry.
  - apply bool_decide_eq_true_2. unfold w2n. pose proof (Int64.unsigned_range i). lia.
  - apply bool_decide_eq_false_2. unfold w2n.
    pose proof (Int64.unsigned_range i). pose proof (Int64.unsigned_range Config_mon_table_size). lia.
Qed.

Lemma tget_R t τ i n :
  R_T t τ -> R_I i n -> option_R _ _ R_C (t.[i]) (τ !! n).
Proof.
  unfold R_I. intros H <-. rewrite get_lookup.
  rewrite usize_to_nat_of_u64. by apply R_T_lookup.
Qed.

Lemma set_out_of_bounds {A} (t : list A) (i : usize) (v : A) :
  ~ usize_to_nat i < length t -> t.[i <- v] = None.
Proof.
  intros Hge. unfold set, valid_index, usize_to_nat, Barray.Zlength in *.
  rewrite Zlength_correct.
  replace (Intsize.unsigned i <? Z.of_nat (length t))%Z with false; [done|].
  symmetry. apply Z.ltb_ge. pose proof (Intsize.unsigned_range i). lia.
Qed.

Lemma tset_R t τ i n b c :
  R_T t τ -> R_I i n -> R_C b c -> option_R _ _ R_T (t.[i <- b]) (tset_A τ n c).
Proof.
  unfold R_I. intros H <- Hbc. unfold tset_A. pose proof (R_T_length _ _ H) as Hlen.
  case_decide as Hlt.
  - rewrite set_insert, usize_to_nat_of_u64 by (rewrite usize_to_nat_of_u64; lia).
    constructor. by apply R_T_insert.
  - rewrite set_out_of_bounds by (rewrite usize_to_nat_of_u64; lia).
    constructor.
Qed.

Lemma owner_is_R b c o n :
  R_C b c -> R_O o n -> bool_R (Int64.eq b.(types_mon_t_owner) o) (owner_is_A c n).
Proof.
  unfold R_C, R_O. intros [<- [Hzero _]] Ho. apply bool_R_of_eq.
  unfold cap_abs, owner_is_A. simpl cr_free. simpl cr_owner.
  destruct (Int64.eq (types_mon_t_cfree b) Int64.zero) eqn:Hf.
  - apply Int64.same_if_eq in Hf. rewrite (Hzero Hf). simpl.
    apply id_abs_Some_nonzero in Ho.
    destruct (Int64.eq Int64.zero o) eqn:E; [|done].
    apply Int64.same_if_eq in E. congruence.
  - simpl. pose proof (id_abs_inj (types_mon_t_owner b) o n Ho) as Hinj.
    destruct (Int64.eq (types_mon_t_owner b) o) eqn:E.
    + apply Int64.same_if_eq in E. symmetry. apply bool_decide_eq_true_2. by apply Hinj.
    + symmetry. apply bool_decide_eq_false_2. intros Hp. apply Hinj in Hp. subst.
      by rewrite Int64.eq_true in E.
Qed.

Lemma clear_owner_R b c :
  R_C b c -> R_C (b <| types_mon_t_owner := Int64.repr 0%Z |>) (clear_owner_A c).
Proof.
  unfold R_C. intros [<- [Hzero Hpid]]. split; [|split].
  - unfold cap_abs, clear_owner_A. simpl.
    by destruct (Int64.eq (types_mon_t_cfree b) Int64.zero).
  - simpl. intros Hf. rewrite (Hzero Hf). done.
  - exact Hpid.
Qed.

Lemma mon_tbl_R kb k :
  R_K kb k -> R_T kb.(types_kstate_mon_table) k.1.1.(kmon_tbl).
Proof.
  intros (<- & _ & _ & Hrepr). apply R_T_of.
  pose proof (repr_wf_mon _ Hrepr) as H1. pose proof (repr_wf_mon_cap _ Hrepr) as H2.
  unfold cap_repr_wf in H1. rewrite Forall_forall in H1, H2 |- *.
  intros b Hb. split; auto.
Qed.

Lemma set_mon_tbl_R kb k t τ :
  R_K kb k -> R_T t τ ->
  R_K (kb <| types_kstate_mon_table := t |>) (k.1.1 <| kmon_tbl := τ |>, k.1.2, k.2).
Proof.
  intros (Hk & He & Hc & Hrepr) Ht. apply R_T_to in Ht as [<- Hok].
  split; [|split; [|split]]; simpl.
  - rewrite <- Hk. by destruct kb.
  - exact He.
  - exact Hc.
  - apply repr_wf_set_mon_table; [| |done]; unfold cap_repr_wf;
      eapply Forall_impl; [exact Hok| |exact Hok|]; by intros ? [].
Qed.

Lemma set_err_R kb k e e' :
  R_K kb k -> R_E e e' -> R_K (kb <| types_kstate_errcode := e |>) (k.1.1, e', k.2).
Proof.
  unfold R_E. intros (Hk & _ & Hc & Hrepr) <-. split; [|split; [|split]]; simpl.
  - rewrite <- Hk. by destruct kb.
  - done.
  - rewrite <- Hc. by destruct kb.
  - by apply repr_wf_set_errcode.
Qed.

(** ** Data step: by parametricity *)

Theorem Mon_delete_data kb k ob oa ib ia :
  R_K kb k -> R_O ob oa -> R_I ib ia ->
  option_R _ _ R_K (Mon_delete kb ob ib) (Mon_delete_A k oa ia).
Proof.
  intros HK HO HI. rewrite <- Mon_delete_C_eq.
  unfold Mon_delete_C, Mon_delete_A.
  eapply (Mon_delete_G_R _ _ R_K _ _ R_T _ _ R_C _ _ R_I _ _ R_O _ _ R_E).
  all: try eassumption; try reflexivity.
  all: intros; first
    [ by apply idx_ok_R | by apply tget_R | by apply tset_R | by apply owner_is_R
    | by apply clear_owner_R | by apply mon_tbl_R | by apply set_mon_tbl_R
    | by apply set_err_R ].
Qed.

(** ** Functional step: on ExecSem data only *)

Theorem Mon_delete_func ks e c oa ia :
  length ks.(kmon_tbl) = MON_TBL_SZ ->
  Mon_delete_A (ks, e, c) oa ia =
    Some ((exec_mon_delete ks oa ia).1, (exec_mon_delete ks oa ia).2, c).
Proof.
  intros Hlen.
  unfold Mon_delete_A, Mon_delete_G, Mon_valid_access_G, exec_mon_delete,
    cap_owner_get, cap_get, tset_A, cap_set; simpl.
  case_bool_decide as Hlt.
  - destruct (lookup_lt_is_Some_2 ks.(kmon_tbl) ia ltac:(lia)) as [x Hx].
    rewrite Hx. cbn. destruct x as [ci|]; cbn; [|reflexivity].
    destruct (decide (cowner ci = Some oa)) as [Ho|Ho].
    + rewrite bool_decide_eq_true_2 by done. cbn.
      rewrite decide_True by lia. reflexivity.
    + rewrite bool_decide_eq_false_2 by done. reflexivity.
  - rewrite lookup_ge_None_2 by lia. reflexivity.
Qed.

(** ** Composition: the statement of [MonSpec.mon_delete_spec] *)

Lemma option_R_Some_r {A B} (R : A -> B -> Type) m b :
  option_R _ _ R m (Some b) -> { a & ((m = Some a) * R a b)%type }.
Proof.
  intros H. destruct m as [a|]; [|inversion H].
  exists a. split; [done|]. by inversion H.
Qed.

Theorem mon_delete_spec' kb oa ob ia ib :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  cap_op_spec kb (Mon_delete kb ob ib) (Some (exec_mon_delete (kabs kb) oa ia)).
Proof.
  intros Hinv Hob Hib.
  assert (HK : R_K kb (kabs kb, kb.(types_kstate_errcode), ctl kb))
    by (split; [done|split; [done|split; [done|apply Hinv]]]).
  pose proof (Mon_delete_data _ _ ob oa ib ia HK Hob Hib) as HR.
  rewrite Mon_delete_func in HR.
  2:{ pose proof (cap_wf_len _ _ (kinv_mon_wf _ Hinv)) as Hl.
      rewrite kabs_kmon_tbl. unfold cap_table_abs. rewrite array_abs_length, Hl.
      by rewrite MON_TBL_SZ_def. }
  destruct (option_R_Some_r _ _ _ HR) as (kb' & Hm & Hk & He & Hc & Hrepr).
  exists kb'. split; [done|]. simpl in *. split; [|split; [done|]].
  - destruct (exec_mon_delete (kabs kb) oa ia). simpl in *. by subst.
  - unfold ctl, ctl_same in *. by injection Hc as -> ->.
Qed.
