From stdpp Require Import prelude propset.
From compcert Require Import Integers.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util config cap proc kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Import Wp Arith WpTactics Abs CapAbs CapTactics CapSpec KernelAbs KernelInv ProcSpec.

Import IntopNotations.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Specifications of the monitor helpers *)

(** ** The process controlled by a capability

Under the invariant, the process stored in a non-empty monitor capability
(one-based) is the abstract one ([mpid], zero-based), and it exists with all
its registers and PMP entries. *)
Lemma mon_target kb i v c :
  kinv kb -> kb.(types_kstate_mon_table) !! i = Some v -> mon_abs v = Some c ->
  pid_abs v.(types_mon_t_pid) = Some c.(cdata).(mpid) /\ c.(cdata).(mpid) < PROC_CNT /\
  exists pr, kb.(types_kstate_procs) !! c.(cdata).(mpid) = Some pr /\
             length pr.(types_proc_t_regs) = REG_CNT /\
             length pr.(types_proc_t_pmp).(types_pmp_t_addr) = PMP_CNT.
Proof.
  intros Hinv Hv Hc. destruct (cap_abs_Some _ _ Hc) as [Hne ->]. cbn [cdata mpid cr_data mon_repr].
  pose proof (repr_wf_mon_pid _ _ _ (proj1 Hinv) Hv Hne) as Hpid.
  assert (Hlt : w2n (types_mon_t_pid v) - 1 < PROC_CNT).
  { destruct Hinv as [_ (_ & _ & _ & _ & (_ & Hrange & _) & _)].
    apply (Hrange i).
    rewrite kabs_kmon_tbl. unfold mon_range. rewrite cap_get_abs, Hv. cbn.
    rewrite cap_abs_nonempty by done. by apply elem_of_singleton. }
  split_and!.
  - unfold id_abs. rewrite Int64.eq_false by done. done.
  - exact Hlt.
  - by apply kinv_proc.
Qed.

(** Record these facts for every authorized monitor capability looked up. *)
Ltac mon_target_facts Hinv :=
  repeat match goal with
  | Hv : types_kstate_mon_table _ !! _ = Some ?v, Hc : mon_abs ?v = Some _ |- _ =>
    lazymatch goal with
    | _ : pid_abs (types_mon_t_pid v) = _ |- _ => fail
    | _ => let Hp := fresh "Htarget" in let pr := fresh "pr" in
           destruct (mon_target _ _ _ _ Hinv Hv Hc) as (Hp & ?Hlt & pr & ?Hpr & ?Hregs & ?Hpmp)
    end
  end.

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
Proof. unfold Mon_valid_access. apply (@cap_valid_access_spec _ _ mon_repr). Qed.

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
  by apply Mon_valid_access_spec.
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
    f_equal; [exact (cap_header_abs v _ Hc)|]. f_equal. symmetry. by apply nat_to_int64_S_pred, Hpid.
Qed.

(** The specifications above are used by [wp_run] on calls of the helpers. *)
Elpi Barocq.spec "Mon_valid_access_spec".
Elpi Barocq.spec "Mon_get_pid_spec".
Elpi Barocq.spec "Mon_introspect_check_spec".
Elpi Barocq.spec "Mon_introspect_raw_spec".
