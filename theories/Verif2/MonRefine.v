From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util config cap kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif2 Require Import Wp Arith WpTactics.

(** * Refinement of monitor operations, using weakest preconditions

The concrete state is related to the abstract one by a total abstraction
function on the monitor table and an invariant on the concrete table. How
the rest of the state is related is left as a parameter. *)

(** ** Abstraction *)

(** Process identifiers are stored one-based; zero means none. *)
Definition pid_abs (w : int64) : option nat :=
  if Int64.eq w Int64.zero then None else Some (int64_to_nat w - 1).

Lemma pid_abs_inj w w' p :
  pid_abs w' = Some p -> pid_abs w = Some p <-> w = w'.
Proof.
  unfold pid_abs, int64_to_nat.
  destruct (Int64.eq w' Int64.zero) eqn:E'; [done|].
  intros [= <-]. split; [|by intros ->; rewrite E'].
  destruct (Int64.eq w Int64.zero) eqn:E; [done|].
  intros [= Hw].
  rewrite eq_dec_bool in E, E'.
  apply bool_decide_eq_false_1 in E, E'.
  assert (Int64.unsigned w <> 0)%Z
    by (intros Hz; apply E; rewrite <- (Int64.repr_unsigned w), Hz; done).
  assert (Int64.unsigned w' <> 0)%Z
    by (intros Hz; apply E'; rewrite <- (Int64.repr_unsigned w'), Hz; done).
  pose proof (Int64.unsigned_range w). pose proof (Int64.unsigned_range w').
  rewrite <- (Int64.repr_unsigned w), <- (Int64.repr_unsigned w').
  f_equal; lia.
Qed.

Lemma pid_abs_zero : pid_abs Int64.zero = None.
Proof. done. Qed.

(** A slot with no free extent is empty, as in HOL's [wmon_cap_abs]. *)
Definition mon_abs (b : Types_mon_t) : option (cap_t mon_t) :=
  if Int64.eq b.(types_mon_t_cfree) Int64.zero then None
  else Some {| cowner := pid_abs b.(types_mon_t_owner);
               cfree := int64_to_nat b.(types_mon_t_cfree);
               csize := int64_to_nat b.(types_mon_t_csize);
               cdata := {| mpid := int64_to_nat b.(types_mon_t_pid) - 1 |} |}.

Definition mon_table_abs (t : list Types_mon_t) : mon_table_t := mon_abs <$> t.

(** ** Invariant *)

Record mon_wf (t : list Types_mon_t) : Prop := {
  mon_wf_len : length t = int64_to_nat Config_mon_table_size;
  mon_wf_empty : forall i b, t !! i = Some b ->
    b.(types_mon_t_cfree) = Int64.zero -> b.(types_mon_t_owner) = Int64.zero;
  (* The following follow from HOL's [ctable_wf] ([cap_get_bound] and nesting). *)
  mon_wf_range : forall i b, t !! i = Some b -> b.(types_mon_t_cfree) <> Int64.zero ->
    i + int64_to_nat b.(types_mon_t_csize) <= length t;
  mon_wf_child : forall i b bj, t !! i = Some b -> b.(types_mon_t_cfree) <> Int64.zero ->
    int64_to_nat b.(types_mon_t_cfree) < int64_to_nat b.(types_mon_t_csize) ->
    t !! (i + int64_to_nat b.(types_mon_t_cfree)) = Some bj ->
    bj.(types_mon_t_cfree) <> Int64.zero ->
    int64_to_nat b.(types_mon_t_cfree) + int64_to_nat bj.(types_mon_t_cfree)
      <= int64_to_nat b.(types_mon_t_csize);
}.

(** The configured table size is small. *)
Lemma mon_cfg_size : Int64.unsigned Config_mon_table_size = 32%Z.
Proof. reflexivity. Qed.

(** ** Commuting lemmas *)

(** Authorization on the abstract table follows the concrete check of
[Mon_valid_access]: the slot exists and its owner word matches. *)
Lemma mon_owner_get_abs t o ob i :
  pid_abs ob = Some o ->
  cap_owner_get (mon_table_abs t) o i =
  match t !! i with
  | Some b => if Int64.eq b.(types_mon_t_owner) ob then mon_abs b else None
  | None => None
  end.
Proof.
  intros Hob.
  unfold cap_owner_get, cap_get, mon_table_abs.
  (* [setoid_rewrite]: the lookup is typed at [cap_table_t], not [list]. *)
  setoid_rewrite list_lookup_fmap.
  destruct (t !! i) as [b|]; [|done]; simpl.
  rewrite (eq_dec_bool (types_mon_t_owner b)).
  unfold mon_abs.
  destruct (Int64.eq (types_mon_t_cfree b) Int64.zero); simpl.
  - (* empty slot: abstractly absent whoever the owner word is *)
    by case_bool_decide.
  - case_decide as Hown; case_bool_decide as Heq; try done.
    + exfalso. apply Heq. by apply (pid_abs_inj _ _ _ Hob).
    + exfalso. apply Hown. by apply (pid_abs_inj _ _ _ Hob).
Qed.

(** Updating a concrete slot updates the abstract table pointwise. *)
Lemma mon_table_abs_insert t i b :
  mon_table_abs (<[ i := b ]> t) = <[ i := mon_abs b ]> (mon_table_abs t).
Proof. apply list_fmap_insert. Qed.

(** Setting the owner word of a non-empty slot sets the abstract owner. *)
Lemma mon_abs_set_owner b c w :
  mon_abs b = Some c ->
  mon_abs (b <| types_mon_t_owner := w |>) = Some (c <| (@cowner mon_t) := pid_abs w |>).
Proof. unfold mon_abs; simpl. by destruct (Int64.eq _ _); intros [= <-]. Qed.

(** Clearing a slot's owner and free extent empties it. *)
Lemma mon_abs_cleared b :
  mon_abs (b <| types_mon_t_owner := Int64.repr 0 |> <| types_mon_t_cfree := Int64.repr 0 |>)
  = None.
Proof. reflexivity. Qed.

(** Setting a non-zero free extent of a non-empty slot sets the abstract one. *)
Lemma mon_abs_set_cfree b c w :
  mon_abs b = Some c -> w <> Int64.zero ->
  mon_abs (b <| types_mon_t_cfree := w |>) = Some (c <| (@cfree mon_t) := int64_to_nat w |>).
Proof.
  unfold mon_abs; simpl. destruct (Int64.eq (types_mon_t_cfree b) Int64.zero); [done|].
  intros [= <-] Hw. by rewrite eq_dec_bool, bool_decide_eq_false_2.
Qed.

(** A non-empty slot and its abstract capability. *)
Lemma mon_abs_Some b c :
  mon_abs b = Some c ->
  b.(types_mon_t_cfree) <> Int64.zero /\
  c = {| cowner := pid_abs b.(types_mon_t_owner);
         cfree := int64_to_nat b.(types_mon_t_cfree);
         csize := int64_to_nat b.(types_mon_t_csize);
         cdata := {| mpid := int64_to_nat b.(types_mon_t_pid) - 1 |} |}.
Proof.
  unfold mon_abs. destruct (Int64.eq _ _) eqn:E; [done|].
  rewrite eq_dec_bool in E; apply bool_decide_eq_false_1 in E.
  by intros [= <-].
Qed.

(** A slot owned by a valid process is not empty, by the invariant. *)
Lemma mon_abs_owned t i b o :
  mon_wf t -> t !! i = Some b -> pid_abs b.(types_mon_t_owner) = Some o ->
  exists c, mon_abs b = Some c /\ c.(cowner) = Some o.
Proof.
  intros Hwf Hb Ho. unfold mon_abs.
  destruct (Int64.eq _ _) eqn:Hfree.
  - rewrite eq_dec_bool in Hfree; apply bool_decide_eq_true_1 in Hfree.
    rewrite (mon_wf_empty _ Hwf _ _ Hb Hfree), pid_abs_zero in Ho. done.
  - by eexists.
Qed.

(** ** Specifications of concrete helpers *)

(** Side conditions mention the specification's [int64_to_nat] and the
configured table size. *)
Ltac wp_side_hook ::= unfold int64_to_nat in *; rewrite ?mon_cfg_size in *.

(** [Mon_valid_access] decides abstract authorization. When it succeeds, it
also exposes the concrete slot and its abstract capability to the caller. *)
Lemma Mon_valid_access_spec ks ob o i :
  mon_wf ks.(types_kstate_mon_table) ->
  pid_abs ob = Some o ->
  wp (Mon_valid_access ks ob i) (fun b =>
    let t := ks.(types_kstate_mon_table) in
    if b then
      exists v c, t !! int64_to_nat i = Some v /\ mon_abs v = Some c /\
                  cap_owner_get (mon_table_abs t) o (int64_to_nat i) = Some c
    else cap_owner_get (mon_table_abs t) o (int64_to_nat i) = None).
Proof.
  intros Hwf Hob.
  pose proof (mon_wf_len _ Hwf).
  unfold Mon_valid_access.
  wp_run.
  all: rewrite ?usize_to_nat_of_u64 in *;
       change (Z.to_nat (Int64.unsigned ?x)) with (int64_to_nat x) in *;
       rewrite (mon_owner_get_abs _ _ _ _ Hob).
  - (* in range *)
    rewrite Hv.
    destruct (Int64.eq (types_mon_t_owner v) ob) eqn:Howner; [|done].
    rewrite eq_dec_bool in Howner; apply bool_decide_eq_true_1 in Howner; subst ob.
    destruct (mon_abs_owned _ _ _ _ Hwf Hv Hob) as (c & Hc & _).
    by exists v, c.
  - (* out of range *)
    by rewrite lookup_ge_None_2 by wp_side.
Qed.

(** ** State correspondence *)

Section MonRefine.

(** Correspondence of the parts of the state monitor operations do not touch. *)
Variable Rrest : kernel_t -> Types_kstate -> Prop.

Hypothesis Rrest_mon : forall ka kb t t',
  Rrest ka kb -> Rrest (ka <| kmon_tbl := t |>) (kb <| types_kstate_mon_table := t' |>).

Hypothesis Rrest_err : forall ka kb e,
  Rrest ka kb -> Rrest ka (kb <| types_kstate_errcode := e |>).

Record Rks (ka : kernel_t) (kb : Types_kstate) : Prop := {
  Rks_mon : ka.(kmon_tbl) = mon_table_abs kb.(types_kstate_mon_table);
  Rks_rest : Rrest ka kb;
}.

Definition Rks_err (r : kernel_t * int64) (kb : Types_kstate) : Prop :=
  Rks r.1 kb /\ r.2 = kb.(types_kstate_errcode).

(** For partial abstract operations: if the abstract operation succeeds, the
concrete result corresponds to it. *)
Definition Rks_err_opt (o : option (kernel_t * int64)) (kb : Types_kstate) : Prop :=
  forall r, o = Some r -> Rks_err r kb.

(** Final states: only the error code changed... *)
Lemma Rks_err_errcode ka kb e e' :
  Rks ka kb -> e = e' ->
  Rks_err (ka, e) (kb <| types_kstate_errcode := e' |>).
Proof. intros [Hmon Hrest] ->. split; [split|]; [done | by apply Rrest_err | done]. Qed.

(** ...or the monitor table was updated as well. *)
Lemma Rks_err_mon_update ka kb t kt e e' :
  Rks ka kb -> kt = mon_table_abs t -> e = e' ->
  Rks_err (ka <| kmon_tbl := kt |>, e)
          (kb <| types_kstate_mon_table := t |> <| types_kstate_errcode := e' |>).
Proof.
  intros [Hmon Hrest] -> ->.
  split; [split|]; [done | by apply Rrest_err, Rrest_mon | done].
Qed.

(** ** Proofs *)

(** Simplify the abstract side of a postcondition with the facts collected by
[wp_run]: index conversions and the authorization result. *)
Ltac mon_simpl Hmon :=
  rewrite ?usize_to_nat_of_u64 in *;
  change (Z.to_nat (Int64.unsigned ?x)) with (int64_to_nat x) in *;
  rewrite Hmon;
  repeat match goal with
  | H : cap_owner_get _ _ _ = _ |- context[cap_owner_get _ _ _] => rewrite H
  end;
  cbn [fst snd].

Theorem mon_delete_refine ka kb oa ob ia ib :
  Rks ka kb ->
  mon_wf kb.(types_kstate_mon_table) ->
  pid_abs ob = Some oa ->
  int64_to_nat ib = ia ->
  wp (Mon_delete kb ob ib) (Rks_err (exec_mon_delete ka oa ia)).
Proof.
  intros Hks Hwf Hob <-.
  pose proof (Rks_mon _ _ Hks) as Hmon.
  unfold Mon_delete.
  wp_apply (Mon_valid_access_spec _ _ _ ib Hwf Hob).
  all: wp_run.
  all: unfold exec_mon_delete; mon_simpl Hmon.
  - (* authorized: the capability loses its owner *)
    apply Rks_err_mon_update; [done | | done].
    unfold cap_set. rewrite mon_table_abs_insert.
    by erewrite mon_abs_set_owner by eassumption.
  - (* not authorized *) by apply Rks_err_errcode.
Qed.

Theorem mon_transfer_refine ka kb oa ob ia ib ta tb :
  Rks ka kb ->
  mon_wf kb.(types_kstate_mon_table) ->
  pid_abs ob = Some oa ->
  int64_to_nat ib = ia ->
  pid_abs tb = Some ta ->
  wp (Mon_transfer kb ob ib tb) (Rks_err (exec_mon_transfer ka oa ia ta)).
Proof.
  intros Hks Hwf Hob <- Htb.
  pose proof (Rks_mon _ _ Hks) as Hmon.
  unfold Mon_transfer.
  wp_apply (Mon_valid_access_spec _ _ _ ib Hwf Hob).
  all: wp_run.
  all: unfold exec_mon_transfer; mon_simpl Hmon.
  - (* authorized: the capability gets the new owner *)
    apply Rks_err_mon_update; [done | | done].
    unfold cap_set. rewrite mon_table_abs_insert.
    by erewrite mon_abs_set_owner, Htb by eassumption.
  - (* not authorized *) by apply Rks_err_errcode.
Qed.

(** *** Revoke *)

(** The part of [exec_mon_revoke] after authorization, matching the concrete
split into [Mon_valid_access] and [Mon_revoke_once]. *)
Definition exec_mon_revoke_found (ks : kernel_t) (i : nat) (ci : cap_t mon_t)
  : option (kernel_t * int64) :=
  if decide (ci.(cfree) < ci.(csize)) then
    let j := i + ci.(cfree) in
    match cap_get ks.(kmon_tbl) j with
    | None => None
    | Some None => None
    | Some (Some cj) =>
        let ci' := ci <| (@cfree mon_t) := ci.(cfree) + cj.(cfree) |> in
        let tbl' := cap_set (cap_set ks.(kmon_tbl) (i, Some ci')) (j, None) in
        let rem := ci.(csize) - ci.(cfree) - cj.(cfree) in
        Some (ks <| kmon_tbl := tbl' |>, err_success rem)
    end
  else
    Some (ks, err_success 0).

Lemma exec_mon_revoke_split ks o i :
  exec_mon_revoke ks o i =
  match cap_owner_get ks.(kmon_tbl) o i with
  | None => Some (ks, err_invalid_access)
  | Some ci => exec_mon_revoke_found ks i ci
  end.
Proof. reflexivity. Qed.

Lemma Mon_revoke_once_spec ka kb ib v c :
  Rks ka kb ->
  mon_wf kb.(types_kstate_mon_table) ->
  kb.(types_kstate_mon_table) !! int64_to_nat ib = Some v ->
  mon_abs v = Some c ->
  wp (Mon_revoke_once kb ib)
     (Rks_err_opt (exec_mon_revoke_found ka (int64_to_nat ib) c)).
Proof.
  intros Hks Hwf Hv Hc.
  pose proof (Rks_mon _ _ Hks) as Hmon.
  pose proof (mon_wf_len _ Hwf).
  destruct (mon_abs_Some _ _ Hc) as [Hne Hceq].
  pose proof (mon_wf_range _ Hwf _ _ Hv Hne).
  unfold Mon_revoke_once.
  wp_run.
  all: unfold exec_mon_revoke_found; subst c; cbn [cfree csize].
  2: { (* nothing to revoke *)
       rewrite decide_False by wp_side. intros r [= <-]. by apply Rks_err_errcode. }
  (* revoke the next child [j = i + cfree] *)
  assert (Hi : usize_to_nat (USIZE.of_u64 ib) = int64_to_nat ib)
    by apply usize_to_nat_of_u64.
  assert (Hj : usize_to_nat (USIZE.of_u64 (Int64.add ib (types_mon_t_cfree v)))
               = int64_to_nat ib + int64_to_nat (types_mon_t_cfree v)) by wp_side.
  rewrite Hi, Hj in *.
  assert (Hlt : int64_to_nat (types_mon_t_cfree v) < int64_to_nat (types_mon_t_csize v))
    by wp_side.
  rewrite decide_True by done.
  (* the abstract child is the abstraction of the concrete one *)
  rewrite Hmon. unfold cap_get, mon_table_abs. setoid_rewrite list_lookup_fmap.
  rewrite Hv0. change (mon_abs <$> Some v0) with (Some (mon_abs v0)).
  destruct (mon_abs v0) as [cj|] eqn:Hc0; [|by intros r ?].
  intros r [= <-].
  destruct (mon_abs_Some _ _ Hc0) as [Hne0 ->]. cbn [cfree].
  pose proof (mon_wf_child _ Hwf _ _ _ Hv Hne Hlt Hv0 Hne0) as Hchild.
  (* the merged free extent: exact, and non-zero *)
  assert (Hadd : int64_to_nat (Int64.add (types_mon_t_cfree v) (types_mon_t_cfree v0))
                 = int64_to_nat (types_mon_t_cfree v) + int64_to_nat (types_mon_t_cfree v0))
    by wp_side.
  assert (Hadd_ne : Int64.add (types_mon_t_cfree v) (types_mon_t_cfree v0) <> Int64.zero).
  { intros E. apply (f_equal int64_to_nat) in E. rewrite Hadd in E.
    pose proof (unsigned_nonzero _ Hne). unfold int64_to_nat in E.
    change (Int64.unsigned Int64.zero) with 0%Z in E. rep_lia. }
  apply Rks_err_mon_update; [done | |].
  - (* table: parent updated, child cleared *)
    unfold mon_table_abs. rewrite !list_fmap_insert.
    by rewrite mon_abs_cleared, (mon_abs_set_cfree _ _ _ Hc Hadd_ne), Hadd.
  - (* error code: the remaining size, computed without wrap-around *)
    rewrite I64_of_u64_id. simpl.
    unfold err_success, nat_to_int64, Int64.sub. f_equal.
    wp_side.
Qed.

Theorem mon_revoke_refine ka kb oa ob ia ib :
  Rks ka kb ->
  mon_wf kb.(types_kstate_mon_table) ->
  pid_abs ob = Some oa ->
  int64_to_nat ib = ia ->
  wp (Mon_revoke kb ob ib) (Rks_err_opt (exec_mon_revoke ka oa ia)).
Proof.
  intros Hks Hwf Hob <-.
  pose proof (Rks_mon _ _ Hks) as Hmon.
  unfold Mon_revoke.
  rewrite exec_mon_revoke_split, Hmon.
  wp_apply (Mon_valid_access_spec _ _ _ ib Hwf Hob).
  - (* authorized: continue with the callee's specification *)
    match goal with H : cap_owner_get _ _ _ = Some _ |- _ => rewrite H end.
    eapply Mon_revoke_once_spec; eassumption.
  - (* not authorized *)
    match goal with H : cap_owner_get _ _ _ = None |- _ => rewrite H end.
    wp_run. intros r [= <-]. by apply Rks_err_errcode.
Qed.

End MonRefine.
