From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util config cap sched kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Import Wp Arith WpTactics Abs CapAbs CapTactics KernelAbs KernelInv
  Refine SchedAbs SchedSpec TslSpec.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Refinement of time slice operations

Each concrete operation refines its abstract counterpart, applied to the
abstraction [kabs] of the concrete state, under the invariant [kinv]. The
schedule is updated by [Sched_set], specified on the abstraction of the
schedule ([Sched_set_spec]); the facts it needs about the slots of the
capabilities come from the invariant ([tsl_slot_facts]). *)

Ltac tsl_facts Hinv :=
  kinv_facts Hinv; pose proof (kinv_sched_shape _ Hinv) as ?Hshape.

(** Run the concrete code; when a call to [Sched_set] stops it, record the
facts about the slots looked up so far, and continue. *)
Ltac tsl_run Hinv :=
  wp_run; repeat (cap_slot_facts Hinv; tsl_slot_facts Hinv; progress wp_run).

(** ** Delete and transfer *)

Theorem tsl_delete_refine kb oa ob ia ib :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  refines kb (Tsl_delete kb ob ib) (Some (exec_tsl_delete (kabs kb) oa ia)).
Proof.
  intros Hinv Hob <-. tsl_facts Hinv.
  unfold refines, Tsl_delete, exec_tsl_delete.
  wp_run. all: cap_slot_facts Htsl_wf; tsl_slot_facts Hinv. all: wp_run.
  all: cap_fields; abs_step; ks_finish.
Qed.

Theorem tsl_transfer_refine kb oa ob ia ib ta tb :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  pid_abs tb = Some ta ->
  refines kb (Tsl_transfer kb ob ib tb) (Some (exec_tsl_transfer (kabs kb) oa ia ta)).
Proof.
  intros Hinv Hob <- Htb. tsl_facts Hinv.
  unfold refines, Tsl_transfer, exec_tsl_transfer.
  wp_run. all: cap_slot_facts Htsl_wf; tsl_slot_facts Hinv. all: wp_run.
  all: cap_fields; abs_step; ks_finish.
Qed.

(** ** Derive

The child takes the last [size] free slots of its parent, and is owned by the
owner of its parent, that is, the caller. *)
Theorem tsl_derive_refine kb oa ob ia ib csa csb tsa tsb :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  w2n csb = csa ->
  w2n tsb = tsa ->
  refines kb (Tsl_derive kb ob ib csb tsb) (exec_tsl_derive (kabs kb) oa ia csa tsa).
Proof.
  intros Hinv Hob <- <- <-. tsl_facts Hinv.
  unfold refines, Tsl_derive, exec_tsl_derive.
  wp_run. all: cap_slot_facts Htsl_wf; tsl_slot_facts Hinv. all: wp_run.
  all: cap_fields; abs_step.
  all: rewrite <- ?Nat.add_sub_assoc by wp_side; ks_finish.
Qed.

(** ** Revoke *)

(** The part of [exec_tsl_revoke] after authorization, matching the concrete
split into [Tsl_valid_access] and [Tsl_revoke_once]. *)
Definition exec_tsl_revoke_found (ks : kernel_t) (i : nat) (ci : cap_t tsl_t)
  : option (kernel_t * int64) :=
  if decide (ci.(cfree) < ci.(csize)) then
    let j := i + ci.(cfree) in
    match cap_get ks.(ktsl_tbl) j with
    | None => None
    | Some None => None
    | Some (Some cj) =>
        let di' := ci.(cdata) <| tfree := ci.(cdata).(tfree) + cj.(cdata).(tfree) |> in
        let ci' := ci <| (@cfree tsl_t) := ci.(cfree) + cj.(cfree) |>
                      <| (@cdata tsl_t) := di' |> in
        let tbl' := cap_set (cap_set ks.(ktsl_tbl) (i, Some ci')) (j, None) in
        let sched' :=
          if decide (cj.(cdata).(tfree) <> 0) then
            sched_set
              (sched_set ks.(ksched) (cj.(cdata).(thart), cj.(cdata).(tbase), None, 0))
              (ci'.(cdata).(thart), ci'.(cdata).(tbase), ci'.(cowner), ci'.(cdata).(tfree))
          else
            ks.(ksched) in
        let rem := ci.(csize) - ci.(cfree) - cj.(cfree) in
        Some (ks <| ktsl_tbl := tbl' |> <| ksched := sched' |>, err_success rem)
    end
  else
    Some (ks, err_success 0).

Lemma exec_tsl_revoke_split ks o i :
  exec_tsl_revoke ks o i =
  match cap_owner_get ks.(ktsl_tbl) o i with
  | None => Some (ks, err_invalid_access)
  | Some ci => exec_tsl_revoke_found ks i ci
  end.
Proof. reflexivity. Qed.

Lemma Tsl_revoke_once_spec kb ib v c :
  kinv kb ->
  kb.(types_kstate_tsl_table) !! w2n ib = Some v ->
  tsl_abs v = Some c ->
  refines kb (Tsl_revoke_once kb ib) (exec_tsl_revoke_found (kabs kb) (w2n ib) c).
Proof.
  intros Hinv Hv Hc. tsl_facts Hinv.
  destruct (cap_abs_Some _ _ Hc) as [Hne Hceq].
  cap_repr_simpl. tsl_slot_facts Hinv.
  unfold refines, Tsl_revoke_once, exec_tsl_revoke_found. subst c. cbn [cfree csize].
  wp_run. all: idx_norm.
  (* if there is a child to revoke, the most recent one [j = i + cfree] is not
     empty, and the children of [v] fit in its extent *)
  all: try (pose proof (cap_wf_child_nonempty _ _ Htsl_wf _ _ _ Hv Hne ltac:(wp_side) Hv0) as Hne0;
            pose proof (cap_wf_child _ _ Htsl_wf _ _ _ Hv Hne ltac:(wp_side) Hv0 Hne0)).
  all: tsl_slot_facts Hinv. all: wp_run.
  all: abs_step.
  all: try (rewrite (cap_abs_nonempty v0 Hne0); abs_step).
  all: ks_finish.
Qed.

Theorem tsl_revoke_refine kb oa ob ia ib :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  refines kb (Tsl_revoke kb ob ib) (exec_tsl_revoke (kabs kb) oa ia).
Proof.
  intros Hinv Hob <-. tsl_facts Hinv.
  unfold refines, Tsl_revoke. rewrite exec_tsl_revoke_split.
  wp_apply (Tsl_valid_access_spec _ _ _ ib Htsl_wf Hob); abs_sync.
  - (* authorized: continue with the callee's specification *)
    eapply Tsl_revoke_once_spec; eassumption.
  - (* not authorized *)
    wp_run. ks_finish.
Qed.
