From stdpp Require Import prelude propset.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util config cap proc kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Wp WpTactics Abs AbsTactics.
From S3K.Verif Require Import CapAbs CapTactics CapSpec KernelAbs KernelInv KernelTactics ProcSpec.

Import IntopNotations.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Specifications of the monitor helpers *)

(** [Mon_valid_access] decides abstract authorization. When it succeeds, it
returns the slot, and what the check establishes: its owner, and that it is not
empty ([cap_read_post]). Its bounds, its abstraction and the process it controls come with its
lookup. *)
Lemma Mon_valid_access_spec ks ob o i :
  mon_inv ks.(types_kstate_mon_table) ->
  pid_abs ob = Some o ->
  wp (Mon_valid_access ks ob i) (cap_read_post ks.(types_kstate_mon_table) o i).
Proof. intros Hi. unfold Mon_valid_access. apply (@cap_read_spec _ _ mon_repr), (ctable_inv_wf _ _ _ Hi). Qed.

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
  unfold Mon_get_pid, Mon_valid_access.
  wp_apply (@cap_read_spec _ _ mon_repr _ _ _ _ i Hwf Hob).
  all: wp_run; abs_sync; eauto using cap_abs_nonempty.
Qed.

(** ** Introspection *)

Lemma Mon_introspect_check_spec ks ob o i j :
  mon_wf ks.(types_kstate_mon_table) ->
  pid_abs ob = Some o ->
  wp (Mon_introspect_check ks ob i j) (fun e =>
    let t := ks.(types_kstate_mon_table) in
    match cap_owner_get (mon_table_abs t) o (w2n i) with
    | None => e = err_invalid_access
    | Some ci =>
        if decide (w2n i <= w2n j /\ w2n j < w2n i + ci.(csize))
        then e = err_success 0 /\ w2n j < length t
        else e = err_invalid_access
    end).
Proof.
  intros Hwf Hob. unfold Mon_introspect_check.
  apply (@cap_introspect_check_spec _ _ mon_repr Config_mon_table_size); [done|].
  unfold Mon_valid_access. by apply (@cap_read_spec _ _ mon_repr).
Qed.

(** The packed entry [j], as [exec_mon_introspect] packs its abstraction (zero
for an empty slot). *)
Lemma Mon_introspect_raw_spec ks j v :
  ks.(types_kstate_mon_table) !! w2n j = Some v ->
  cap_repr_wf ks.(types_kstate_mon_table) -> mon_cap_repr_wf v ->
  wp (Mon_introspect_raw ks j) (fun raw =>
    raw = match mon_abs v with
          | None => Int64.zero
          | Some cj =>
              cap_header_pack (match cj.(cowner) with None => Int64.zero | Some w => nat_to_int64 (S w) end)
                (nat_to_int64 cj.(cfree)) (nat_to_int64 cj.(csize)) |₆₄
              (nat_to_int64 (S cj.(cdata).(mpid)) <<₆₄ Int64.repr 48)
          end).
Proof.
  intros Hv Hrepr Hpid. unfold Mon_introspect_raw. wp_run. idx_norm. simplify_eq.
  destruct (decide (types_mon_t_cfree v = Int64.zero)) as [Hz|Hnz].
  - rewrite cap_abs_empty by done. rewrite (Forall_lookup_1 _ _ _ _ Hrepr Hv Hz). reflexivity.
  - pose proof (cap_abs_nonempty v Hnz) as Hc. rewrite Hc. cbn.
    barocq_simpl "pure" erewrite. f_equal. f_equal. symmetry. by apply nat_to_int64_S_pred, Hpid.
Qed.

(** The specifications above are used by [wp_run] on calls of the helpers. *)
Elpi Barocq.spec "Mon_valid_access_spec".
Elpi Barocq.spec "Mon_get_pid_spec".
Elpi Barocq.spec "Mon_introspect_check_spec".
Elpi Barocq.spec "Mon_introspect_raw_spec".

(** * Specifications of the monitor operations

Each concrete operation refines its abstract counterpart, applied to the
abstraction [kabs] of the concrete state, under the invariant [kinv]
([cap_op_spec]). The helpers they call are specified above. *)

(** The invariant of the monitor table, which its reads take. *)
Local Ltac mon_facts Hinv :=
  kinv_facts Hinv; pose proof (kinv_mon_inv _ Hinv) as ?Hmon_inv;
  pose proof (ctable_inv_wf _ _ _ (kinv_mon_inv _ Hinv)) as ?Hmon_wf.

(** ** Delete and transfer *)

Theorem mon_delete_spec kb oa ob ia ib :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  cap_op_spec kb (Mon_delete kb ob ib) (Some (exec_mon_delete (kabs kb) oa ia)).
Proof.
  intros Hinv Hob <-. mon_facts Hinv.
  unfold cap_op_spec, Mon_delete, exec_mon_delete.
  ks_run; abs_step; ks_finish.
Qed.

Theorem mon_transfer_spec kb oa ob ia ib ta tb :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  pid_abs tb = Some ta ->
  cap_op_spec kb (Mon_transfer kb ob ib tb) (Some (exec_mon_transfer (kabs kb) oa ia ta)).
Proof.
  intros Hinv Hob <- Htb. mon_facts Hinv.
  unfold cap_op_spec, Mon_transfer, exec_mon_transfer.
  ks_run; abs_step; ks_finish.
Qed.

(** ** Derive *)

(** The child is owned by the owner of its parent, that is, the caller. *)
Theorem mon_derive_spec kb oa ob ia ib csa csb :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  w2n csb = csa ->
  cap_op_spec kb (Mon_derive kb ob ib csb) (exec_mon_derive (kabs kb) oa ia csa).
Proof.
  intros Hinv Hob <- <-. mon_facts Hinv.
  unfold cap_op_spec, Mon_derive, exec_mon_derive.
  ks_run; abs_step.
  (* the child is carved from the end of the parent's free extent *)
  all: rewrite <- ?Nat.add_sub_assoc by wp_bound; ks_finish.
Qed.

(** ** Revoke

Proved whole: [ks_run] steps both sides together (see [KernelTactics]), and the child
read at the end of the free extent of the capability is not empty and fits in
it ([cap_child_facts]). *)
Theorem mon_revoke_spec kb oa ob ia ib :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  cap_op_spec kb (Mon_revoke kb ob ib) (exec_mon_revoke (kabs kb) oa ia).
Proof.
  intros Hinv Hob <-. mon_facts Hinv.
  unfold cap_op_spec, Mon_revoke, Mon_revoke_once, exec_mon_revoke.
  ks_run. all: idx_norm; lookup_sync; abs_merge; cap_child_facts.
  all: abs_step; ks_finish.
Qed.

(** ** Suspend *)

Theorem mon_suspend_spec kb oa ob ia ib b :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  cap_op_spec kb (Mon_suspend kb ob ib b) (exec_mon_suspend (kabs kb) oa ia b).
Proof.
  intros Hinv Hob <-. mon_facts Hinv.
  unfold cap_op_spec, Mon_suspend, exec_mon_suspend.
  ks_run. all: abs_step; ks_finish.
Qed.

(** ** Registers

The register [reg] is below the number of registers (checked by the callers,
as the specification's syscall does). *)

Theorem mon_reg_set_spec kb oa ob ia ib reg v :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  w2n reg < REG_CNT ->
  cap_op_spec kb (Mon_reg_set kb ob ib reg v) (exec_mon_reg_set (kabs kb) oa ia (w2n reg) v).
Proof.
  intros Hinv Hob <- Hreg. mon_facts Hinv.
  unfold cap_op_spec, Mon_reg_set, exec_mon_reg_set.
  ks_run. all: abs_step; ks_finish.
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
  ks_run.
  all: split; [barocq_simpl "abs" goal; first [reflexivity | assumption]
              | apply repr_wf_set_errcode; auto].
Qed.

Lemma Mon_vreg_get_check_spec kb oa ob ib vreg :
  kinv kb ->
  pid_abs ob = Some oa ->
  wp (Mon_vreg_get_check kb ob ib vreg) (fun _ => True).
Proof. intros Hinv Hob. mon_facts Hinv. unfold Mon_vreg_get_check. ks_run; done. Qed.
