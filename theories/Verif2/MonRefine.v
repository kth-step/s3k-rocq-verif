From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util config cap kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif2 Require Import Wp Arith WpTactics Abs CapAbs MonAbs.

(** * Refinement of monitor operations

Each concrete operation refines its abstract counterpart under the state
correspondence and invariant of [MonAbs]. Concrete helpers called by several
operations get their own specification, which callers use instead of
unfolding them. *)

(** ** Specifications of concrete helpers *)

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
  pose proof (cap_wf_len _ _ Hwf).
  unfold Mon_valid_access.
  wp_run.
  all: rewrite ?usize_to_nat_of_u64 in *;
       change (Z.to_nat (Int64.unsigned ?x)) with (int64_to_nat x) in *;
       rewrite (cap_owner_get_abs _ _ _ _ Hob); mon_repr_simpl.
  - (* in range *)
    rewrite Hv.
    destruct (Int64.eq (types_mon_t_owner v) ob) eqn:Howner; [|done].
    rewrite eq_dec_bool in Howner; apply bool_decide_eq_true_1 in Howner; subst ob.
    destruct (cap_abs_owned _ _ _ _ _ Hwf Hv Hob) as (c & Hc & _).
    by exists v, c.
  - (* out of range *)
    by rewrite lookup_ge_None_2 by wp_side.
Qed.

Section MonRefine.

Context (Rrest : kernel_t -> Types_kstate -> Prop) `{!MonFrame Rrest}.

Notation Rks := (Rks Rrest).
Notation Rks_err := (Rks_err Rrest).
Notation Rks_err_opt := (Rks_err_opt Rrest).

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

(** Rewrite the abstraction of a concrete slot whose owner changed. *)
Ltac mon_set_owner :=
  match goal with
  | Hc : mon_abs ?v = Some _ |- context[mon_abs (?v <| types_mon_t_owner := _ |>)] =>
    rewrite (cap_abs_set_owner _ (v <| types_mon_t_owner := _ |>) _ Hc) by (mon_fields; done)
  end.

(** ** Delete and transfer *)

Theorem mon_delete_refine ka kb oa ob ia ib :
  Rks ka kb ->
  mon_wf kb.(types_kstate_mon_table) ->
  pid_abs ob = Some oa ->
  int64_to_nat ib = ia ->
  wp (Mon_delete kb ob ib) (Rks_err (exec_mon_delete ka oa ia)).
Proof.
  intros Hks Hwf Hob <-.
  pose proof (Rks_mon Hks) as Hmon.
  unfold Mon_delete.
  wp_apply (Mon_valid_access_spec _ _ _ ib Hwf Hob).
  all: wp_run.
  all: unfold exec_mon_delete; mon_simpl Hmon.
  - (* authorized: the capability loses its owner *)
    apply (Rks_err_mon_update _); [done | | done].
    unfold cap_set. rewrite cap_table_abs_insert. by mon_set_owner.
  - (* not authorized *) by apply (Rks_err_errcode _).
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
  pose proof (Rks_mon Hks) as Hmon.
  unfold Mon_transfer.
  wp_apply (Mon_valid_access_spec _ _ _ ib Hwf Hob).
  all: wp_run.
  all: unfold exec_mon_transfer; mon_simpl Hmon.
  - (* authorized: the capability gets the new owner *)
    apply (Rks_err_mon_update _); [done | | done].
    unfold cap_set. rewrite cap_table_abs_insert. mon_set_owner.
    mon_fields. by rewrite Htb.
  - (* not authorized *) by apply (Rks_err_errcode _).
Qed.

(** ** Revoke *)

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
  pose proof (Rks_mon Hks) as Hmon.
  pose proof (cap_wf_len _ _ Hwf).
  destruct (cap_abs_Some _ _ Hc) as [Hne Hceq].
  pose proof (cap_wf_range _ _ Hwf _ _ Hv Hne).
  mon_repr_simpl.
  unfold Mon_revoke_once.
  wp_run.
  all: unfold exec_mon_revoke_found; subst c; cbn [cfree csize].
  2: { (* nothing to revoke *)
       rewrite decide_False by wp_side. intros r [= <-]. by apply (Rks_err_errcode _). }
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
  rewrite Hmon, cap_get_abs, Hv0.
  change (mon_abs <$> Some v0) with (Some (mon_abs v0)).
  destruct (mon_abs v0) as [cj|] eqn:Hc0; [|by intros r ?].
  intros r [= <-].
  destruct (cap_abs_Some _ _ Hc0) as [Hne0 ->]. cbn [cfree].
  pose proof (cap_wf_child _ _ Hwf _ _ _ Hv Hne Hlt Hv0 Hne0) as Hchild.
  mon_repr_simpl.
  (* the merged free extent: exact, and non-zero *)
  assert (Hadd : int64_to_nat (Int64.add (types_mon_t_cfree v) (types_mon_t_cfree v0))
                 = int64_to_nat (types_mon_t_cfree v) + int64_to_nat (types_mon_t_cfree v0))
    by wp_side.
  assert (Hadd_ne : Int64.add (types_mon_t_cfree v) (types_mon_t_cfree v0) <> Int64.zero).
  { intros E. apply (f_equal int64_to_nat) in E. rewrite Hadd in E.
    pose proof (unsigned_nonzero _ Hne). unfold int64_to_nat in E.
    change (Int64.unsigned Int64.zero) with 0%Z in E. rep_lia. }
  apply (Rks_err_mon_update _); [done | |].
  - (* table: parent updated, child cleared *)
    unfold cap_set. rewrite !cap_table_abs_insert, mon_abs_cleared.
    rewrite (cap_abs_set_free _ (v <| types_mon_t_cfree := _ |>) _ Hc) by (mon_fields; done).
    mon_fields. by rewrite Hadd.
  - (* error code: the remaining size, computed without wrap-around *)
    rewrite I64_of_u64_id. mon_fields.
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
  pose proof (Rks_mon Hks) as Hmon.
  unfold Mon_revoke.
  rewrite exec_mon_revoke_split, Hmon.
  wp_apply (Mon_valid_access_spec _ _ _ ib Hwf Hob).
  - (* authorized: continue with the callee's specification *)
    match goal with H : cap_owner_get _ _ _ = Some _ |- _ => rewrite H end.
    eapply Mon_revoke_once_spec; eassumption.
  - (* not authorized *)
    match goal with H : cap_owner_get _ _ _ = None |- _ => rewrite H end.
    wp_run. intros r [= <-]. by apply (Rks_err_errcode _).
Qed.

End MonRefine.
