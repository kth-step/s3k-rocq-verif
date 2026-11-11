From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util config cap proc kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Import Wp Arith WpTactics Abs CapAbs CapTactics KernelAbs KernelInv Refine ProcSpec MonSpec.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Refinement of monitor operations

Each concrete operation refines its abstract counterpart, applied to the
abstraction [kabs] of the concrete state, under the invariant [kinv]. The helpers they call are specified in [MonSpec]. *)

(** The invariant of the monitor table, which its reads take. *)
Ltac mon_facts Hinv :=
  kinv_facts Hinv; pose proof (kinv_mon_inv _ Hinv) as ?Hmon_inv.

(** ** Delete and transfer *)

Theorem mon_delete_refine kb oa ob ia ib :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  refines kb (Mon_delete kb ob ib) (Some (exec_mon_delete (kabs kb) oa ia)).
Proof.
  intros Hinv Hob <-. mon_facts Hinv.
  unfold refines, Mon_delete, exec_mon_delete.
  wp_run; abs_step; ks_finish.
Qed.

Theorem mon_transfer_refine kb oa ob ia ib ta tb :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  pid_abs tb = Some ta ->
  refines kb (Mon_transfer kb ob ib tb) (Some (exec_mon_transfer (kabs kb) oa ia ta)).
Proof.
  intros Hinv Hob <- Htb. mon_facts Hinv.
  unfold refines, Mon_transfer, exec_mon_transfer.
  wp_run; abs_step; ks_finish.
Qed.

(** ** Derive *)

(** The child is owned by the owner of its parent, that is, the caller. *)
Theorem mon_derive_refine kb oa ob ia ib csa csb :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  w2n csb = csa ->
  refines kb (Mon_derive kb ob ib csb) (exec_mon_derive (kabs kb) oa ia csa).
Proof.
  intros Hinv Hob <- <-. mon_facts Hinv.
  unfold refines, Mon_derive, exec_mon_derive.
  wp_run; cap_fields; abs_step.
  (* the child is carved from the end of the parent's free extent *)
  all: rewrite <- ?Nat.add_sub_assoc by wp_side; ks_finish.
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

Lemma Mon_revoke_once_spec kb ib v c :
  mon_wf kb.(types_kstate_mon_table) ->
  repr_wf kb ->
  kb.(types_kstate_mon_table) !! w2n ib = Some v ->
  mon_abs v = Some c ->
  refines kb (Mon_revoke_once kb ib) (exec_mon_revoke_found (kabs kb) (w2n ib) c).
Proof.
  intros Hwf Hrepr Hv Hc.
  destruct (cap_abs_Some _ _ Hc) as [Hne Hceq].
  cap_repr_simpl.
  unfold refines, Mon_revoke_once, exec_mon_revoke_found. subst c. cbn [cfree csize].
  wp_run; abs_step.
  (* if there is a child to revoke, the most recent one [j = i + cfree] is not
     empty, and the children of [v] fit in its extent *)
  all: try (pose proof (cap_wf_child_nonempty _ _ Hwf _ _ _ Hv Hne ltac:(wp_side) Hv0) as Hne0;
            rewrite (cap_abs_nonempty v0 Hne0); cbn [cfree];
            pose proof (cap_wf_child _ _ Hwf _ _ _ Hv Hne ltac:(wp_side) Hv0 Hne0)).
  all: ks_finish.
Qed.

Theorem mon_revoke_refine kb oa ob ia ib :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  refines kb (Mon_revoke kb ob ib) (exec_mon_revoke (kabs kb) oa ia).
Proof.
  intros Hinv Hob <-. mon_facts Hinv.
  unfold refines, Mon_revoke. rewrite exec_mon_revoke_split.
  wp_apply (Mon_valid_access_spec _ _ _ ib Hmon_inv Hob); abs_sync.
  - (* authorized: continue with the callee's specification *)
    eapply (Mon_revoke_once_spec _ _ _ _ (ctable_inv_wf _ _ _ Hmon_inv)); eassumption.
  - (* not authorized *)
    wp_run. ks_finish.
Qed.

(** ** Suspend *)

Theorem mon_suspend_refine kb oa ob ia ib b :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  refines kb (Mon_suspend kb ob ib b) (exec_mon_suspend (kabs kb) oa ia b).
Proof.
  intros Hinv Hob <-. mon_facts Hinv.
  unfold refines, Mon_suspend, exec_mon_suspend.
  wp_run. all: abs_step; ks_finish.
Qed.

(** ** Registers

The register [reg] is below the number of registers (checked by the callers,
as the specification's syscall does). *)

Theorem mon_reg_set_refine kb oa ob ia ib reg v :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  w2n reg < REG_CNT ->
  refines kb (Mon_reg_set kb ob ib reg v) (exec_mon_reg_set (kabs kb) oa ia (w2n reg) v).
Proof.
  intros Hinv Hob <- Hreg. mon_facts Hinv.
  unfold refines, Mon_reg_set, exec_mon_reg_set.
  wp_run. all: abs_step; ks_finish.
Qed.

(** The check of the register read: its error code is the one of
[exec_mon_reg_get]. *)
Lemma Mon_reg_get_check_spec kb oa ob ib reg :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n reg < REG_CNT ->
  wp (Mon_reg_get_check kb ob ib) (fun e =>
    match exec_mon_reg_get (kabs kb) oa (w2n ib) (w2n reg) with
    | Some (e', _) => e = e'
    | None => False
    end).
Proof.
  intros Hinv Hob Hreg. mon_facts Hinv.
  unfold Mon_reg_get_check, exec_mon_reg_get.
  wp_run. all: abs_step; done.
Qed.

(** ** Virtual registers (extension)

Setting a virtual register of a controlled process leaves the abstraction of
the state unchanged. *)
Lemma Mon_vreg_set_spec kb oa ob ib vreg v :
  kinv kb ->
  pid_abs ob = Some oa ->
  wp (Mon_vreg_set kb ob ib vreg v) (fun kb' => kabs kb' = kabs kb /\ repr_wf kb').
Proof.
  intros Hinv Hob. mon_facts Hinv.
  unfold Mon_vreg_set.
  wp_run.
  all: split; [barocq_simpl "abs" goal; first [reflexivity | assumption]
              | apply repr_wf_set_errcode; auto].
Qed.

Lemma Mon_vreg_get_check_spec kb oa ob ib vreg :
  kinv kb ->
  pid_abs ob = Some oa ->
  wp (Mon_vreg_get_check kb ob ib vreg) (fun _ => True).
Proof. intros Hinv Hob. mon_facts Hinv. unfold Mon_vreg_get_check. wp_run; done. Qed.
