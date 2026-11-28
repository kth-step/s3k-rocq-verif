From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util config cap sched kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Import Wp Arith WpTactics Abs AbsTactics CapAbs CapTactics KernelAbs KernelInv
  Refine SchedAbs SchedSpec TslSpec.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Refinement of time slice operations

Each concrete operation refines its abstract counterpart, applied to the
abstraction [kabs] of the concrete state, under the invariant [kinv]. The
schedule is updated by [Sched_set], specified on the abstraction of the
schedule ([Sched_set_spec]); the facts it needs about the slots of the
capabilities are returned by their reads ([Tsl_valid_access_spec]), or, for the
child read by revoke, given by the invariant of the table ([cap_child_facts]). *)

Ltac tsl_facts Hinv :=
  kinv_facts Hinv; pose proof (kinv_sched_shape _ Hinv) as ?Hshape;
  pose proof (kinv_tsl_inv _ Hinv) as ?Htsl_inv.

(** ** Delete and transfer *)

Theorem tsl_delete_refine kb oa ob ia ib :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  refines kb (Tsl_delete kb ob ib) (Some (exec_tsl_delete (kabs kb) oa ia)).
Proof.
  intros Hinv Hob <-. tsl_facts Hinv.
  unfold refines, Tsl_delete, exec_tsl_delete.
  wp_run.
  all: cr_unfold; field_norm; abs_step; ks_finish.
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
  wp_run.
  all: cr_unfold; field_norm; abs_step; ks_finish.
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
  wp_run.
  all: abs_step.
  all: rewrite <- ?Nat.add_sub_assoc by wp_side; ks_finish.
Qed.

(** ** Revoke

Proved whole, as for monitors ([mon_revoke_refine]). The run stops at the
updates of the schedule until the facts of the child are known. *)
Theorem tsl_revoke_refine kb oa ob ia ib :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  refines kb (Tsl_revoke kb ob ib) (exec_tsl_revoke (kabs kb) oa ia).
Proof.
  intros Hinv Hob <-. tsl_facts Hinv.
  unfold refines, Tsl_revoke, Tsl_revoke_once, exec_tsl_revoke.
  wp_run. all: idx_norm; lookup_sync; abs_merge; cap_child_facts.
  all: wp_run. all: abs_step; abs_decide; ks_finish.
Qed.
