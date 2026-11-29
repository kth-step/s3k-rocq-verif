From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util config cap sched kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Wp WpTactics Abs AbsTactics.
From S3K.Verif Require Import CapAbs CapTactics CapSpec KernelAbs KernelInv KernelTactics SchedAbs
  SchedSpec.

Import IntopNotations.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Specifications of the time slice helpers *)

(** [Tsl_valid_access] decides abstract authorization. When it succeeds, it
returns the slot, and what the check establishes: its owner, and that it is not
empty ([cap_read_post]). Its bounds, its abstraction and its hart and slots come with its
lookup. *)
Lemma Tsl_valid_access_spec ks ob o i :
  tsl_inv ks.(types_kstate_tsl_table) ->
  pid_abs ob = Some o ->
  wp (Tsl_valid_access ks ob i) (cap_read_post ks.(types_kstate_tsl_table) o i).
Proof. intros Hi. unfold Tsl_valid_access. apply (@cap_read_spec _ _ tsl_repr), (ctable_inv_wf _ _ _ Hi). Qed.

(** ** Introspection *)

Lemma Tsl_introspect_check_spec ks ob o i j :
  tsl_wf ks.(types_kstate_tsl_table) ->
  pid_abs ob = Some o ->
  wp (Tsl_introspect_check ks ob i j) (fun e =>
    let t := ks.(types_kstate_tsl_table) in
    match cap_owner_get (tsl_table_abs t) o (w2n i) with
    | None => e = err_invalid_access
    | Some ci =>
        if decide (w2n i <= w2n j /\ w2n j < w2n i + ci.(csize))
        then e = err_success 0 /\ w2n j < length t
        else e = err_invalid_access
    end).
Proof.
  intros Hwf Hob. unfold Tsl_introspect_check.
  apply (@cap_introspect_check_spec _ _ tsl_repr Config_tsl_table_size); [done|].
  unfold Tsl_valid_access. by apply (@cap_valid_access_spec _ _ tsl_repr).
Qed.

(** The packed entry [j], as [exec_tsl_introspect] packs its abstraction (zero
for an empty slot): the header and the hart, and the slots. *)
Lemma Tsl_introspect_raw0_spec ks j v :
  ks.(types_kstate_tsl_table) !! w2n j = Some v ->
  cap_repr_wf ks.(types_kstate_tsl_table) ->
  wp (Tsl_introspect_raw0 ks j) (fun raw =>
    raw = match tsl_abs v with
          | None => Int64.zero
          | Some cj =>
              cap_header_pack (match cj.(cowner) with None => Int64.zero | Some w => nat_to_int64 (S w) end)
                (nat_to_int64 cj.(cfree)) (nat_to_int64 cj.(csize)) |₆₄
              (nat_to_int64 cj.(cdata).(thart) <<₆₄ Int64.repr 48)
          end).
Proof.
  intros Hv Hrepr. unfold Tsl_introspect_raw0. wp_run. idx_norm. simplify_eq.
  destruct (decide (types_tsl_t_cfree v = Int64.zero)) as [Hz|Hnz].
  - rewrite cap_abs_empty by done. rewrite (Forall_lookup_1 _ _ _ _ Hrepr Hv Hz). reflexivity.
  - pose proof (cap_abs_nonempty v Hnz) as Hc. rewrite Hc. cbn.
    f_equal; [exact (cap_header_abs v _ Hc)|]. by rewrite nat_to_int64_w2n.
Qed.

Lemma Tsl_introspect_raw1_spec ks j v :
  ks.(types_kstate_tsl_table) !! w2n j = Some v ->
  cap_repr_wf ks.(types_kstate_tsl_table) ->
  wp (Tsl_introspect_raw1 ks j) (fun raw =>
    raw = match tsl_abs v with
          | None => Int64.zero
          | Some cj =>
              nat_to_int64 cj.(cdata).(tbase) |₆₄ (nat_to_int64 cj.(cdata).(tfree) <<₆₄ Int64.repr 16) |₆₄
              (nat_to_int64 cj.(cdata).(tsize) <<₆₄ Int64.repr 32)
          end).
Proof.
  intros Hv Hrepr. unfold Tsl_introspect_raw1. wp_run. idx_norm. simplify_eq.
  destruct (decide (types_tsl_t_cfree v = Int64.zero)) as [Hz|Hnz].
  - rewrite cap_abs_empty by done. rewrite (Forall_lookup_1 _ _ _ _ Hrepr Hv Hz). reflexivity.
  - rewrite cap_abs_nonempty by done. cbn. by rewrite !nat_to_int64_w2n.
Qed.

(** The specifications above are used by [wp_run] on calls of the helpers. *)
Elpi Barocq.spec "Tsl_valid_access_spec".
Elpi Barocq.spec "Tsl_introspect_check_spec".
Elpi Barocq.spec "Tsl_introspect_raw0_spec".
Elpi Barocq.spec "Tsl_introspect_raw1_spec".

(** * Specifications of the time slice operations

Each concrete operation refines its abstract counterpart, applied to the
abstraction [kabs] of the concrete state, under the invariant [kinv]
([cap_op_spec]). The
schedule is updated by [Sched_set], specified on the abstraction of the
schedule ([Sched_set_spec]); the facts it needs about the slots of the
capabilities are returned by their reads ([Tsl_valid_access_spec]), or, for the
child read by revoke, given by the invariant of the table ([cap_child_facts]). *)

Local Ltac tsl_facts Hinv :=
  kinv_facts Hinv; pose proof (kinv_sched_shape _ Hinv) as ?Hshape;
  pose proof (kinv_tsl_inv _ Hinv) as ?Htsl_inv;
  pose proof (ctable_inv_wf _ _ _ (kinv_tsl_inv _ Hinv)) as ?Htsl_wf.

(** ** Delete and transfer *)

Theorem tsl_delete_spec kb oa ob ia ib :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  cap_op_spec kb (Tsl_delete kb ob ib) (Some (exec_tsl_delete (kabs kb) oa ia)).
Proof.
  intros Hinv Hob <-. tsl_facts Hinv.
  unfold cap_op_spec, Tsl_delete, exec_tsl_delete.
  ks_run.
  all: cr_unfold; field_norm; abs_step; ks_finish.
Qed.

Theorem tsl_transfer_spec kb oa ob ia ib ta tb :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  pid_abs tb = Some ta ->
  cap_op_spec kb (Tsl_transfer kb ob ib tb) (Some (exec_tsl_transfer (kabs kb) oa ia ta)).
Proof.
  intros Hinv Hob <- Htb. tsl_facts Hinv.
  unfold cap_op_spec, Tsl_transfer, exec_tsl_transfer.
  ks_run.
  all: cr_unfold; field_norm; abs_step; ks_finish.
Qed.

(** ** Derive

The child takes the last [size] free slots of its parent, and is owned by the
owner of its parent, that is, the caller. *)
Theorem tsl_derive_spec kb oa ob ia ib csa csb tsa tsb :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  w2n csb = csa ->
  w2n tsb = tsa ->
  cap_op_spec kb (Tsl_derive kb ob ib csb tsb) (exec_tsl_derive (kabs kb) oa ia csa tsa).
Proof.
  intros Hinv Hob <- <- <-. tsl_facts Hinv.
  unfold cap_op_spec, Tsl_derive, exec_tsl_derive.
  ks_run.
  all: abs_step.
  all: rewrite <- ?Nat.add_sub_assoc by wp_bound; ks_finish.
Qed.

(** ** Revoke

Proved whole, as for monitors ([mon_revoke_spec]). The run stops at the
updates of the schedule until the facts of the child are known. *)
Theorem tsl_revoke_spec kb oa ob ia ib :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  cap_op_spec kb (Tsl_revoke kb ob ib) (exec_tsl_revoke (kabs kb) oa ia).
Proof.
  intros Hinv Hob <-. tsl_facts Hinv.
  unfold cap_op_spec, Tsl_revoke, Tsl_revoke_once, exec_tsl_revoke.
  ks_run. all: idx_norm; lookup_sync; abs_merge; cap_child_facts.
  all: ks_run. all: abs_step; abs_decide; ks_finish.
Qed.
