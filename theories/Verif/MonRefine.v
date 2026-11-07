From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util config cap kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Import Wp Arith WpTactics Abs CapAbs CapTactics MonAbs.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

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
      exists v c, t !! w2n i = Some v /\ mon_abs v = Some c /\
                  cap_owner_get (mon_table_abs t) o (w2n i) = Some c
    else cap_owner_get (mon_table_abs t) o (w2n i) = None).
Proof.
  intros Hwf Hob.
  pose proof (cap_wf_len _ _ Hwf).
  unfold Mon_valid_access.
  wp_run.
  all: idx_norm; rewrite (cap_owner_get_abs _ _ _ _ Hob); cap_repr_simpl.
  - (* in range *)
    rewrite Hv.
    destruct (Int64.eq (types_mon_t_owner v) ob) eqn:Howner; [|done].
    rewrite eq_dec_bool in Howner; apply bool_decide_eq_true_1 in Howner; subst ob.
    destruct (cap_abs_owned _ _ _ _ _ Hwf Hv Hob) as (c & Hc & _).
    by exists v, c.
  - (* out of range *)
    by rewrite lookup_ge_None_2 by wp_side.
Qed.

(** [Mon_get_pid] returns the process controlled by an authorized monitor
capability, and zero otherwise. *)
Lemma Mon_get_pid_spec ks ob o i :
  mon_wf ks.(types_kstate_mon_table) ->
  pid_abs ob = Some o ->
  wp (Mon_get_pid ks ob i) (fun p =>
    let t := ks.(types_kstate_mon_table) in
    match cap_owner_get (mon_table_abs t) o (w2n i) with
    | Some c => exists v, t !! w2n i = Some v /\ mon_abs v = Some c /\
                          p = v.(types_mon_t_pid)
    | None => p = Int64.zero
    end).
Proof.
  intros Hwf Hob.
  unfold Mon_get_pid.
  wp_apply (Mon_valid_access_spec _ _ _ i Hwf Hob).
  all: wp_run; abs_sync; eauto.
Qed.

Section MonRefine.

Context (Rrest : kernel_t -> Types_kstate -> Prop) `{!MonFrame Rrest}.

Notation Rks := (Rks Rrest).
Notation Rks_err := (Rks_err Rrest).
Notation Rks_err_opt := (Rks_err_opt Rrest).

(** ** Delete and transfer *)

Theorem mon_delete_refine ka kb oa ob ia ib :
  Rks ka kb ->
  mon_wf kb.(types_kstate_mon_table) ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  wp (Mon_delete kb ob ib) (Rks_err (exec_mon_delete ka oa ia)).
Proof.
  intros Hks Hwf Hob <-.
  pose proof (Rks_mon Hks) as Hmon.
  unfold Mon_delete, exec_mon_delete.
  wp_apply (Mon_valid_access_spec _ _ _ ib Hwf Hob).
  all: wp_run; abs_sync; rks_finish.
Qed.

Theorem mon_transfer_refine ka kb oa ob ia ib ta tb :
  Rks ka kb ->
  mon_wf kb.(types_kstate_mon_table) ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  pid_abs tb = Some ta ->
  wp (Mon_transfer kb ob ib tb) (Rks_err (exec_mon_transfer ka oa ia ta)).
Proof.
  intros Hks Hwf Hob <- Htb.
  pose proof (Rks_mon Hks) as Hmon.
  unfold Mon_transfer, exec_mon_transfer.
  wp_apply (Mon_valid_access_spec _ _ _ ib Hwf Hob).
  all: wp_run; abs_sync; rks_finish.
Qed.

(** ** Derive *)

(** The child is owned by the owner of its parent, that is, the caller. *)
Theorem mon_derive_refine ka kb oa ob ia ib csa csb :
  Rks ka kb ->
  mon_wf kb.(types_kstate_mon_table) ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  w2n csb = csa ->
  wp (Mon_derive kb ob ib csb) (Rks_err_opt (exec_mon_derive ka oa ia csa)).
Proof.
  intros Hks Hwf Hob <- <-.
  pose proof (Rks_mon Hks) as Hmon.
  pose proof (cap_wf_len _ _ Hwf).
  unfold Mon_derive, exec_mon_derive.
  wp_apply (Mon_valid_access_spec _ _ _ ib Hwf Hob).
  all: cap_slot_facts Hwf; cap_repr_simpl; wp_run; cap_fields; abs_sync.
  - (* invalid size *) rewrite decide_True by wp_side. rks_finish.
  - (* the child is carved from the end of the parent's free extent *)
    rewrite decide_False by wp_side. rewrite decide_True by wp_side.
    rewrite <- Nat.add_sub_assoc by wp_side.
    match goal with
    | _ : types_kstate_mon_table kb !! w2n ib = Some ?v |- _ =>
      assert (Int64.sub (types_mon_t_cfree v) csb <> Int64.zero)
        by (apply sub_nonzero; wp_side)
    end.
    assert (csb <> Int64.zero) by (apply w2n_nonzero; wp_side).
    (* the child takes the owner word of its parent, the caller *)
    match goal with
    | H : cap_owner_get _ _ _ = Some _ |- _ =>
      pose proof (cap_owner_get_owner _ _ _ _ H) as Hown; cbn [cowner] in Hown
    end.
    rks_finish.
  - (* not authorized *) rks_finish.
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
  kb.(types_kstate_mon_table) !! w2n ib = Some v ->
  mon_abs v = Some c ->
  wp (Mon_revoke_once kb ib)
     (Rks_err_opt (exec_mon_revoke_found ka (w2n ib) c)).
Proof.
  intros Hks Hwf Hv Hc.
  pose proof (Rks_mon Hks) as Hmon.
  pose proof (cap_wf_len _ _ Hwf).
  destruct (cap_abs_Some _ _ Hc) as [Hne Hceq].
  pose proof (cap_wf_range _ _ Hwf _ _ Hv Hne).
  cap_repr_simpl.
  unfold Mon_revoke_once, exec_mon_revoke_found. subst c. cbn [cfree csize].
  wp_run.
  all: abs_sync.
  2: { (* nothing to revoke *) rewrite decide_False by wp_side. rks_finish. }
  (* revoke the next child [j = i + cfree] *)
  rewrite decide_True by wp_side.
  destruct (mon_abs v0) as [cj|] eqn:Hc0; [|rks_finish].
  destruct (cap_abs_Some _ _ Hc0) as [Hne0 ->]. cbn [cfree].
  pose proof (cap_wf_child _ _ Hwf _ _ _ Hv Hne ltac:(wp_side) Hv0 Hne0).
  (* the merged free extent stays non-zero *)
  assert (Int64.add (types_mon_t_cfree v) (types_mon_t_cfree v0) <> Int64.zero)
    by (apply add_nonzero_l; [wp_side | done]).
  rks_finish.
Qed.

Theorem mon_revoke_refine ka kb oa ob ia ib :
  Rks ka kb ->
  mon_wf kb.(types_kstate_mon_table) ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  wp (Mon_revoke kb ob ib) (Rks_err_opt (exec_mon_revoke ka oa ia)).
Proof.
  intros Hks Hwf Hob <-.
  pose proof (Rks_mon Hks) as Hmon.
  unfold Mon_revoke. rewrite exec_mon_revoke_split.
  wp_apply (Mon_valid_access_spec _ _ _ ib Hwf Hob); abs_sync.
  - (* authorized: continue with the callee's specification *)
    eapply Mon_revoke_once_spec; eassumption.
  - (* not authorized *)
    wp_run. rks_finish.
Qed.

End MonRefine.
