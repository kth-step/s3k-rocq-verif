From stdpp Require Import prelude.
From compcert Require Import Integers.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util cap exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Import Wp Arith WpTactics Abs CapAbs CapTactics CapSpec KernelAbs KernelInv.

Import IntopNotations.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Specifications of the monitor helpers *)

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
