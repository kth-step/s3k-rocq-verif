(** * Spike: CoqEAL-style refinement of [Mon_revoke]

Same pattern as [MonDeleteVessel.v], with one change forced by revoke. The
abstract slot is not ExecSem's [option (cap_t mon_t)] but a decoded record
[slot_A] (words read as numbers, the owner as an optional process), with no
notion of emptiness. Revoke updates [cfree] of a slot to a sum: on an empty slot,
or with a zero sum, the concrete result is no valid encoding, so no abstract
operation on [option (cap_t mon_t)] is related to it for all related inputs, as
parametricity requires. Emptiness ([enc]: a slot with no free extent is none)
moves to the functional step.

Word arithmetic is related exactly: the abstract [add_A]/[sub_A] compute modulo
[2^64]. The functional step shows that no wrap occurs, from the well-formedness
of the table.

Not part of the build. Compile from the repository root, after [dune build]:
  rocq c -Q _build/default/theories S3K spike/MonRevokeVessel.v *)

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

Elpi derive.param2 bool.
Elpi derive.param2 option.
Elpi derive.param2 list.
Elpi derive.param2 Option.ret.
Elpi derive.param2 Option.bind.

(** ** The vessel *)

Section Vessel.

Context {K T C N O E : Type}.
Context (idx_ok : N -> bool).
Context (tget : T -> N -> option C) (tset : T -> N -> C -> option T).
Context (owner_is : C -> O -> bool).
Context (mon_tbl : K -> T) (set_mon_tbl : K -> T -> K) (set_err : K -> E -> K).
Context (lt : N -> N -> bool) (add sub : N -> N -> N).
Context (get_free get_size : C -> N) (set_free : C -> N -> C) (clear_slot : C -> C).
Context (to_err : N -> E) (e_ok e_acc : E).

Definition Mon_valid_access_G (ks : K) (owner : O) (i : N) : option bool :=
  if idx_ok i then
    let* b1 := tget (mon_tbl ks) i in
    ret (owner_is b1 owner)
  else
    ret false.

Definition Mon_revoke_once_G (ks : K) (i : N) : option K :=
  let mon_table := mon_tbl ks in
  let* b1 := tget mon_table i in
  let* b2 := tget mon_table i in
  if lt (get_free b1) (get_size b2) then
    let* j :=
      let* b3 := tget mon_table i in
      ret (add i (get_free b3))
    in
    let* j_cfree :=
      let* b4 := tget mon_table j in
      ret (get_free b4)
    in
    let* cap_i := tget mon_table i in
    let cap_i := set_free cap_i (add (get_free cap_i) j_cfree) in
    let errcode := sub (get_size cap_i) (get_free cap_i) in
    let* mon_table := tset mon_table i cap_i in
    let* mon_table :=
      let* b5 := tget mon_table j in
      tset mon_table j (clear_slot b5)
    in
    ret (set_err (set_mon_tbl ks mon_table) (to_err errcode))
  else
    ret (set_err ks e_ok).

Definition Mon_revoke_G (ks : K) (owner : O) (i : N) : option K :=
  let* b1 := Mon_valid_access_G ks owner i in
  if b1 then
    Mon_revoke_once_G ks i
  else
    ret (set_err ks e_acc).

End Vessel.

Elpi derive.param2 Mon_valid_access_G.
Elpi derive.param2 Mon_revoke_once_G.
Elpi derive.param2 Mon_revoke_G.

(** ** Concrete instance *)

Definition Mon_revoke_C : Types_kstate -> u64 -> u64 -> option Types_kstate :=
  Mon_revoke_G
    (fun i => Int64.ltu i Config_mon_table_size)
    (fun (t : list Types_mon_t) (i : u64) => t.[i])
    (fun (t : list Types_mon_t) (i : u64) b => t.[i <- b])
    (fun b o => Int64.eq b.(types_mon_t_owner) o)
    types_kstate_mon_table
    (fun ks t => ks <| types_kstate_mon_table := t |>)
    (fun ks e => ks <| types_kstate_errcode := e |>)
    Int64.ltu Int64.add Int64.sub
    types_mon_t_cfree types_mon_t_csize
    (fun b w => b <| types_mon_t_cfree := w |>)
    (fun b => (((b <| types_mon_t_owner := Int64.repr 0%Z |>)
                  <| types_mon_t_cfree := Int64.repr 0%Z |>)
                  <| types_mon_t_csize := Int64.repr 0%Z |>)
                  <| types_mon_t_pid := Int64.repr 0%Z |>)
    I64.of_u64 Error_success Error_invalid_access.

Lemma Mon_revoke_C_eq : Mon_revoke_C = Mon_revoke.
Proof. reflexivity. Qed.

(** ** Abstract instance: decoded slots, numbers in [nat] *)

Record slot_A := mk_slot_A {
  sowner : option nat;
  sfree : nat;
  ssize : nat;
  spid : nat;
}.

Definition zero_A : slot_A := mk_slot_A None 0 0 0.

Definition set_sfree (s : slot_A) (n : nat) : slot_A :=
  mk_slot_A s.(sowner) n s.(ssize) s.(spid).

Definition ctl_t : Type := (u64 * bool)%type.
Definition ctl (kb : Types_kstate) : ctl_t :=
  (kb.(types_kstate_active_pid), kb.(types_kstate_reload)).

(** The abstract state: the kernel state without its monitor table (the
[kmon_tbl] field of [ka_k] is ignored), the decoded monitor table, the error
code and the control fields. *)
Record kstate_A := mk_kstate_A {
  ka_k : kernel_t;
  ka_mon : list slot_A;
  ka_err : int64;
  ka_ctl : ctl_t;
}.

(** Arithmetic modulo [2^64], computed in [Z] to keep the modulus out of [nat]. *)
Definition add_A (a b : nat) : nat :=
  Z.to_nat ((Z.of_nat a + Z.of_nat b) mod Int64.modulus).
Definition sub_A (a b : nat) : nat :=
  Z.to_nat ((Z.of_nat a - Z.of_nat b) mod Int64.modulus).

Definition tset_A (τ : list slot_A) (i : nat) (s : slot_A) : option (list slot_A) :=
  if decide (i < length τ) then Some (<[ i := s ]> τ) else None.

Definition Mon_revoke_A : kstate_A -> nat -> nat -> option kstate_A :=
  Mon_revoke_G
    (fun i => bool_decide (i < MON_TBL_SZ))
    (fun (τ : list slot_A) i => τ !! i)
    tset_A
    (fun s o => bool_decide (s.(sowner) = Some o))
    ka_mon
    (fun k τ => mk_kstate_A k.(ka_k) τ k.(ka_err) k.(ka_ctl))
    (fun k e => mk_kstate_A k.(ka_k) k.(ka_mon) e k.(ka_ctl))
    (fun a b => bool_decide (a < b)) add_A sub_A
    sfree ssize set_sfree (fun _ => zero_A)
    nat_to_int64 Error_success Error_invalid_access.

(** ** Relations *)

Definition slot_abs (b : Types_mon_t) : slot_A :=
  mk_slot_A (id_abs b.(types_mon_t_owner)) (w2n b.(types_mon_t_cfree))
    (w2n b.(types_mon_t_csize)) (w2n b.(types_mon_t_pid)).

(** The meaning of a decoded slot in ExecSem: no free extent means empty. *)
Definition enc (s : slot_A) : option (cap_t mon_t) :=
  if decide (s.(sfree) = 0) then None
  else Some {| cowner := s.(sowner); cfree := s.(sfree); csize := s.(ssize);
               cdata := {| mpid := s.(spid) - 1 |} |}.

Definition kA_abs (k : kstate_A) : kernel_t :=
  k.(ka_k) <| kmon_tbl := enc <$> k.(ka_mon) |>.

Definition R_C (b : Types_mon_t) (s : slot_A) : Type := slot_abs b = s.
Definition R_T : list Types_mon_t -> list slot_A -> Type := list_R _ _ R_C.
Definition R_N (w : u64) (n : nat) : Type := w2n w = n.
Definition R_O (o : u64) (n : nat) : Type := id_abs o = Some n.
Definition R_E (e e' : int64) : Type := e = e'.
(** The representation invariant of everything but the monitor table is carried
along; that of the monitor table is a property of the decoded table. *)
Definition R_K (kb : Types_kstate) (k : kstate_A) : Type :=
  (kabs kb = kA_abs k) * (R_T kb.(types_kstate_mon_table) k.(ka_mon) *
  ((kb.(types_kstate_errcode) = k.(ka_err)) * ((ctl kb = k.(ka_ctl)) *
  repr_wf (kb <| types_kstate_mon_table := [] |>)))).

(** ** Lemmas on the relations *)

Ltac rk_split := split; [|split; [|split; [|split]]].

Lemma bool_R_of_eq b b' : b = b' -> bool_R b b'.
Proof. intros ->. destruct b'; constructor. Qed.

Lemma R_T_iff t τ : R_T t τ -> slot_abs <$> t = τ.
Proof. induction 1 as [|b s Hbs t τ _ IH]; [done|]. by rewrite fmap_cons, Hbs, IH. Qed.

Lemma R_T_of t : R_T t (slot_abs <$> t).
Proof. induction t; constructor; [done | apply IHt]. Qed.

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

Lemma cap_abs_enc b : mon_abs b = enc (slot_abs b).
Proof.
  unfold cap_abs, enc, slot_abs. simpl.
  destruct (Int64.eq (types_mon_t_cfree b) Int64.zero) eqn:E.
  - apply Int64.same_if_eq in E. rewrite E. done.
  - rewrite decide_False; [done|]. intros H. unfold w2n in H.
    pose proof (Int64.unsigned_range (types_mon_t_cfree b)).
    assert (Int64.unsigned (types_mon_t_cfree b) = 0%Z) as Hz by lia.
    assert (types_mon_t_cfree b = Int64.zero) as Hw.
    { rewrite <- (Int64.repr_unsigned (types_mon_t_cfree b)), Hz. done. }
    rewrite Hw, Int64.eq_true in E. done.
Qed.

Lemma w2n_zero_inv w : w2n w = 0 -> w = Int64.zero.
Proof.
  unfold w2n. intros H. pose proof (Int64.unsigned_range w).
  rewrite <- (Int64.repr_unsigned w). f_equal. lia.
Qed.

(** ** Relatedness of the primitives *)

Lemma idx_ok_R i n :
  R_N i n -> bool_R (Int64.ltu i Config_mon_table_size) (bool_decide (n < MON_TBL_SZ)).
Proof.
  unfold R_N. intros <-. apply bool_R_of_eq. rewrite MON_TBL_SZ_def.
  unfold Int64.ltu, w2n. pose proof (Int64.unsigned_range i).
  pose proof (Int64.unsigned_range Config_mon_table_size).
  destruct (Coqlib.zlt _ _); symmetry; [apply bool_decide_eq_true_2 | apply bool_decide_eq_false_2]; lia.
Qed.

Lemma lt_R a n b m : R_N a n -> R_N b m -> bool_R (Int64.ltu a b) (bool_decide (n < m)).
Proof.
  unfold R_N. intros <- <-. apply bool_R_of_eq.
  unfold Int64.ltu, w2n. pose proof (Int64.unsigned_range a). pose proof (Int64.unsigned_range b).
  destruct (Coqlib.zlt _ _); symmetry; [apply bool_decide_eq_true_2 | apply bool_decide_eq_false_2]; lia.
Qed.

Lemma add_R a n b m : R_N a n -> R_N b m -> R_N (Int64.add a b) (add_A n m).
Proof.
  unfold R_N, add_A, w2n. intros <- <-. unfold Int64.add.
  rewrite Int64.unsigned_repr_eq.
  pose proof (Int64.unsigned_range a). pose proof (Int64.unsigned_range b).
  rewrite !Z2Nat.id by lia. done.
Qed.

Lemma sub_R a n b m : R_N a n -> R_N b m -> R_N (Int64.sub a b) (sub_A n m).
Proof.
  unfold R_N, sub_A, w2n. intros <- <-. unfold Int64.sub.
  rewrite Int64.unsigned_repr_eq.
  pose proof (Int64.unsigned_range a). pose proof (Int64.unsigned_range b).
  rewrite !Z2Nat.id by lia. done.
Qed.

Lemma tget_R t τ i n : R_T t τ -> R_N i n -> option_R _ _ R_C (t.[i]) (τ !! n).
Proof.
  unfold R_N. intros H <-. rewrite get_lookup, usize_to_nat_of_u64. by apply R_T_lookup.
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
  R_T t τ -> R_N i n -> R_C b c -> option_R _ _ R_T (t.[i <- b]) (tset_A τ n c).
Proof.
  unfold R_N. intros H <- Hbc. unfold tset_A. pose proof (R_T_length _ _ H) as Hlen.
  case_decide as Hlt.
  - rewrite set_insert, usize_to_nat_of_u64 by (rewrite usize_to_nat_of_u64; lia).
    constructor. by apply R_T_insert.
  - rewrite set_out_of_bounds by (rewrite usize_to_nat_of_u64; lia). constructor.
Qed.

Lemma owner_is_R b s o n :
  R_C b s -> R_O o n -> bool_R (Int64.eq b.(types_mon_t_owner) o) (bool_decide (s.(sowner) = Some n)).
Proof.
  unfold R_C, R_O. intros <- Ho. apply bool_R_of_eq. simpl.
  pose proof (id_abs_inj (types_mon_t_owner b) o n Ho) as Hinj.
  destruct (Int64.eq (types_mon_t_owner b) o) eqn:E.
  - apply Int64.same_if_eq in E. symmetry. apply bool_decide_eq_true_2. by apply Hinj.
  - symmetry. apply bool_decide_eq_false_2. intros Hp. apply Hinj in Hp. subst.
    by rewrite Int64.eq_true in E.
Qed.

Lemma get_free_R b s : R_C b s -> R_N b.(types_mon_t_cfree) s.(sfree).
Proof. unfold R_C, R_N. by intros <-. Qed.

Lemma get_size_R b s : R_C b s -> R_N b.(types_mon_t_csize) s.(ssize).
Proof. unfold R_C, R_N. by intros <-. Qed.

Lemma set_free_R b s w n :
  R_C b s -> R_N w n -> R_C (b <| types_mon_t_cfree := w |>) (set_sfree s n).
Proof. unfold R_C, R_N. by intros <- <-. Qed.

Lemma clear_slot_R b s :
  R_C b s ->
  R_C ((((b <| types_mon_t_owner := Int64.repr 0%Z |>) <| types_mon_t_cfree := Int64.repr 0%Z |>)
          <| types_mon_t_csize := Int64.repr 0%Z |>) <| types_mon_t_pid := Int64.repr 0%Z |>) zero_A.
Proof. done. Qed.

Lemma to_err_R w n : R_N w n -> R_E (I64.of_u64 w) (nat_to_int64 n).
Proof.
  unfold R_N, R_E, nat_to_int64, w2n. intros <-. unfold I64.of_u64.
  pose proof (Int64.unsigned_range w). rewrite Z2Nat.id by lia. done.
Qed.

Lemma mon_tbl_R kb k : R_K kb k -> R_T kb.(types_kstate_mon_table) k.(ka_mon).
Proof. by intros (_ & H & _). Qed.

Lemma set_mon_tbl_R kb k t τ :
  R_K kb k -> R_T t τ ->
  R_K (kb <| types_kstate_mon_table := t |>) (mk_kstate_A k.(ka_k) τ k.(ka_err) k.(ka_ctl)).
Proof.
  intros (Hk & _ & He & Hc & Hrepr) Ht. pose proof (R_T_iff _ _ Ht) as Hτ.
  rk_split; simpl; try done.
  - unfold kA_abs in *. simpl. rewrite <- Hτ.
    transitivity (kabs kb <| kmon_tbl := mon_table_abs t |>); [by destruct kb|].
    rewrite Hk. unfold cap_table_abs, array_abs. rewrite <- list_fmap_compose.
    replace (cap_abs <$> t) with ((enc ∘ slot_abs) <$> t)
      by (apply list_fmap_ext; intros; symmetry; apply cap_abs_enc).
    by destruct (ka_k k).
Qed.

Lemma set_err_R kb k e e' :
  R_K kb k -> R_E e e' ->
  R_K (kb <| types_kstate_errcode := e |>) (mk_kstate_A k.(ka_k) k.(ka_mon) e' k.(ka_ctl)).
Proof.
  unfold R_E. intros (Hk & Ht & _ & Hc & Hrepr) <-. unfold kA_abs in Hk. rk_split; simpl.
  - unfold kA_abs. simpl. rewrite <- Hk. by destruct kb.
  - by destruct kb.
  - done.
  - rewrite <- Hc. by destruct kb.
  - exact (repr_wf_set_errcode _ e Hrepr).
Qed.

(** ** Data step: by parametricity *)

Theorem Mon_revoke_data kb k ob oa ib ia :
  R_K kb k -> R_O ob oa -> R_N ib ia ->
  option_R _ _ R_K (Mon_revoke kb ob ib) (Mon_revoke_A k oa ia).
Proof.
  intros HK HO HI. rewrite <- Mon_revoke_C_eq.
  unfold Mon_revoke_C, Mon_revoke_A.
  eapply (Mon_revoke_G_R _ _ R_K _ _ R_T _ _ R_C _ _ R_N _ _ R_O _ _ R_E).
  all: try eassumption; try reflexivity.
  all: intros; first
    [ by apply idx_ok_R | by apply tget_R | by apply tset_R | by apply owner_is_R
    | by apply set_mon_tbl_R | by apply set_err_R | by apply mon_tbl_R
    | by apply lt_R | by apply add_R | by apply sub_R
    | by apply get_free_R | by apply get_size_R | by apply set_free_R
    | by apply clear_slot_R | by apply to_err_R ].
Qed.

(** ** Functional step: decoded data against ExecSem *)

(** What the functional step needs of the decoded table: the slot-local
representation invariant and the facts of [cap_wf] that revoke uses, in terms
of decoded slots. *)
Definition slot_ok_A (s : slot_A) : Prop :=
  (s.(sfree) = 0 -> s = zero_A) /\ (s.(sfree) <> 0 -> s.(spid) <> 0).

Record raw_wf (τ : list slot_A) : Prop := {
  raw_len : length τ = MON_TBL_SZ;
  raw_slot : Forall slot_ok_A τ;
  raw_range : forall i s, τ !! i = Some s -> i + s.(ssize) <= length τ;
  raw_child : forall i s sj, τ !! i = Some s -> s.(sfree) <> 0 -> s.(sfree) < s.(ssize) ->
    τ !! (i + s.(sfree)) = Some sj -> sj.(sfree) <> 0 /\ s.(sfree) + sj.(sfree) <= s.(ssize);
}.

Lemma MON_TBL_SZ_lt : (Z.of_nat MON_TBL_SZ < Int64.modulus)%Z.
Proof.
  rewrite MON_TBL_SZ_def. unfold w2n. pose proof (Int64.unsigned_range Config_mon_table_size). lia.
Qed.

Lemma add_A_small a b : (Z.of_nat (a + b) < Int64.modulus)%Z -> add_A a b = a + b.
Proof. intros H. unfold add_A. rewrite Z.mod_small by lia. lia. Qed.

Lemma sub_A_small a b : b <= a -> (Z.of_nat a < Int64.modulus)%Z -> sub_A a b = a - b.
Proof. intros ? H. unfold sub_A. rewrite Z.mod_small by lia. lia. Qed.

Lemma enc_nonempty s : s.(sfree) <> 0 ->
  enc s = Some {| cowner := s.(sowner); cfree := s.(sfree); csize := s.(ssize);
                  cdata := {| mpid := s.(spid) - 1 |} |}.
Proof. intros H. unfold enc. by rewrite decide_False. Qed.

Lemma enc_empty s : s.(sfree) = 0 -> enc s = None.
Proof. intros H. unfold enc. by rewrite decide_True. Qed.

Theorem Mon_revoke_func k oa ia :
  raw_wf k.(ka_mon) ->
  exists k', Mon_revoke_A k oa ia = Some k' /\
    exec_mon_revoke (kA_abs k) oa ia = Some (kA_abs k', k'.(ka_err)) /\
    k'.(ka_k) = k.(ka_k) /\ k'.(ka_ctl) = k.(ka_ctl) /\ Forall slot_ok_A k'.(ka_mon).
Proof.
  destruct k as [ks τ e c]. intros Hwf. cbn [ka_mon] in Hwf. pose proof MON_TBL_SZ_lt as Hmod.
  pose proof (raw_len _ Hwf) as Hlen. pose proof (raw_slot _ Hwf) as Hok.
  unfold kA_abs, Mon_revoke_A, Mon_revoke_G, Mon_valid_access_G, Mon_revoke_once_G,
    exec_mon_revoke, cap_owner_get, cap_get, tset_A.
  cbn [ka_k ka_mon ka_err ka_ctl].
  change (kmon_tbl (ks <| kmon_tbl := enc <$> τ |>)) with (enc <$> τ).
  rewrite list_lookup_fmap.
  destruct (decide (ia < MON_TBL_SZ)) as [Hia|Hia]; cycle 1.
  { (* out of bounds *)
    rewrite bool_decide_eq_false_2 by exact Hia.
    cbn. eexists; split_and!; [done| |done|done|done].
    rewrite (lookup_ge_None_2 τ ia) by lia. done. }
  rewrite bool_decide_eq_true_2 by done.
  destruct (lookup_lt_is_Some_2 τ ia ltac:(lia)) as [s Hs]. rewrite Hs.
  cbn [Option.bind Option.ret fmap option_fmap option_map].
  pose proof (Forall_lookup_1 _ _ _ _ Hok Hs) as [Hz Hpid].
  destruct (decide (s.(sowner) = Some oa)) as [Ho|Ho]; cycle 1.
  { (* not the owner *)
    rewrite bool_decide_eq_false_2 by done.
    destruct (decide (s.(sfree) = 0)) as [Hf|Hf].
    - rewrite enc_empty by done. eexists; split_and!; done.
    - rewrite enc_nonempty by done. cbn. rewrite decide_False by done.
      eexists; split_and!; done. }
  rewrite bool_decide_eq_true_2 by done.
  assert (Hne : s.(sfree) <> 0) by (intros Hf; rewrite (Hz Hf) in Ho; done).
  rewrite enc_nonempty by done. cbn [cowner cfree csize].
  rewrite decide_True by done. cbn [cfree csize cowner].
  destruct (decide (s.(sfree) < s.(ssize))) as [Hlt|Hlt]; cycle 1.
  { (* no child *)
    rewrite bool_decide_eq_false_2 by done. eexists; split_and!; done. }
  rewrite bool_decide_eq_true_2 by done.
  pose proof (raw_range _ Hwf _ _ Hs) as Hrange.
  rewrite add_A_small by lia.
  destruct (lookup_lt_is_Some_2 τ (ia + s.(sfree)) ltac:(lia)) as [sj Hsj].
  destruct (raw_child _ Hwf _ _ _ Hs Hne Hlt Hsj) as [Hnej Hle].
  rewrite list_lookup_fmap, Hsj. cbn [fmap option_fmap option_map].
  rewrite (enc_nonempty sj) by done.
  cbn [Option.bind Option.ret fmap option_fmap option_map cfree].
  rewrite add_A_small by lia. rewrite decide_True by lia.
  cbn [Option.bind Option.ret].
  rewrite list_lookup_insert_ne by lia. rewrite Hsj. cbn [Option.bind Option.ret].
  rewrite decide_True by (rewrite length_insert; lia). cbn [Option.bind Option.ret].
  eexists; split_and!; [done| |done|done|].
  - unfold set_sfree. cbn [ssize sfree sowner spid]. rewrite sub_A_small by lia.
    cbn [ka_k ka_mon ka_err]. unfold cap_set.
    rewrite !list_fmap_insert, (enc_empty zero_A) by done.
    rewrite (enc_nonempty (mk_slot_A _ _ _ _)) by (cbn; lia). cbn [sowner sfree ssize spid].
    f_equal. f_equal. unfold err_success. f_equal. lia.
  - apply Forall_insert; [apply Forall_insert; [done|]|].
    + unfold slot_ok_A, set_sfree. cbn. split; [lia|]. intros _. by apply Hpid.
    + split; [done|]. done.
Qed.

(** ** Composition: the statement of [MonSpec.mon_revoke_spec] *)

Lemma option_R_Some_r {A B} (R : A -> B -> Type) m b :
  option_R _ _ R m (Some b) -> { a & ((m = Some a) * R a b)%type }.
Proof.
  intros H. destruct m as [a|]; [|inversion H].
  exists a. split; [done|]. by inversion H.
Qed.

(** The decoded table of a well-formed concrete table is well formed. *)
Lemma raw_wf_of t :
  mon_wf t -> cap_repr_wf t -> Forall mon_cap_repr_wf t -> raw_wf (slot_abs <$> t).
Proof.
  intros Hwf Hrepr Hpid. split.
  - rewrite length_fmap, (cap_wf_len _ _ Hwf). by rewrite MON_TBL_SZ_def.
  - apply Forall_fmap. eapply Forall_impl; [apply Forall_and; split; [exact Hrepr|exact Hpid]|].
    intros b [Hz Hp]. unfold slot_ok_A, slot_abs. cbn. split.
    + intros Hf. apply w2n_zero_inv in Hf. rewrite (Hz Hf). done.
    + intros Hf Hp0. apply Hp; [intros E; apply Hf; by rewrite E|]. by apply w2n_zero_inv.
  - intros i s Hs. rewrite list_lookup_fmap in Hs.
    destruct (t !! i) as [b|] eqn:Hb; [|done]. injection Hs as <-.
    rewrite length_fmap. exact (cap_wf_range _ _ Hwf _ _ Hb).
  - intros i s sj Hs Hne Hlt Hsj. rewrite list_lookup_fmap in Hs, Hsj.
    destruct (t !! i) as [b|] eqn:Hb; [|done]. injection Hs as <-.
    destruct (t !! (i + sfree (slot_abs b))) as [bj|] eqn:Hbj; [|done]. injection Hsj as <-. cbn in *.
    assert (Hb0 : cr_free b <> Int64.zero) by (cbn; intros E; apply Hne; rewrite E; done).
    pose proof (cap_wf_child_nonempty _ _ Hwf _ _ _ Hb Hb0 Hlt Hbj) as Hj0.
    split.
    + intros E. apply Hj0. by apply w2n_zero_inv.
    + exact (cap_wf_child _ _ Hwf _ _ _ Hb Hb0 Hlt Hbj Hj0).
Qed.

Theorem mon_revoke_spec' kb oa ob ia ib :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  cap_op_spec kb (Mon_revoke kb ob ib) (exec_mon_revoke (kabs kb) oa ia).
Proof.
  intros Hinv Hob Hib. pose proof (proj1 Hinv) as Hrepr.
  set (k := mk_kstate_A (kabs kb) (slot_abs <$> kb.(types_kstate_mon_table))
                        kb.(types_kstate_errcode) (ctl kb)).
  assert (Hk : kabs kb = kA_abs k).
  { unfold kA_abs, k. cbn. rewrite <- list_fmap_compose.
    replace ((enc ∘ slot_abs) <$> _) with (mon_table_abs kb.(types_kstate_mon_table)).
    - by destruct kb.
    - unfold cap_table_abs, array_abs. apply list_fmap_ext. intros. apply cap_abs_enc. }
  assert (HK : R_K kb k).
  { rk_split; try done.
    - exact (R_T_of _).
    - apply repr_wf_set_mon_table; [constructor | constructor | exact Hrepr]. }
  pose proof (Mon_revoke_data _ _ ob oa ib ia HK Hob Hib) as HR.
  destruct (Mon_revoke_func k oa ia) as (k' & Hm & Hex & Hkk & Hc & Hok').
  { apply raw_wf_of; [apply kinv_mon_wf, Hinv | apply Hrepr | apply Hrepr]. }
  rewrite Hm in HR.
  destruct (option_R_Some_r _ _ _ HR) as (kb' & Hm' & Hk' & Ht' & He' & Hc' & Hrest).
  exists kb'. split; [done|]. split_and!.
  - by rewrite Hk, Hex, Hk', He'.
  - (* the representation invariant of the final state: the rest is carried,
       the monitor table follows from the decoded table *)
    apply R_T_iff in Ht'. rewrite <- Ht', Forall_fmap in Hok'.
    replace kb' with (kb' <| types_kstate_mon_table := [] |>
                          <| types_kstate_mon_table := kb'.(types_kstate_mon_table) |>)
      by (by destruct kb').
    apply repr_wf_set_mon_table; [| |done].
    + unfold cap_repr_wf. eapply Forall_impl; [exact Hok'|]. intros b [Hz _] Hf.
      cbn in Hf, Hz. unfold slot_abs in Hz. cbn in Hz. rewrite Hf in Hz.
      specialize (Hz eq_refl).
      pose proof (f_equal sowner Hz) as Ho. pose proof (f_equal ssize Hz) as Hs.
      pose proof (f_equal spid Hz) as Hp. cbn in Ho, Hs, Hp.
      apply id_abs_None in Ho. apply w2n_zero_inv in Hs. apply w2n_zero_inv in Hp.
      destruct b; cbn in *; subst. done.
    + eapply Forall_impl; [exact Hok'|]. intros b [_ Hp] Hf Hp0. apply Hp; cbn.
      * intros E. apply Hf. by apply w2n_zero_inv.
      * by rewrite Hp0.
  - unfold ctl_same. unfold ctl in Hc'. cbn in Hc. rewrite Hc in Hc'.
    by injection Hc' as -> ->.
Qed.
