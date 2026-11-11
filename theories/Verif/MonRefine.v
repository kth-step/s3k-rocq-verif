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

(** ** Revoke

Proved whole: the run steps both sides together ([refine_run]), and the child
read at the end of the free extent of the capability is not empty and fits in
it ([cap_child_facts]). *)
Theorem mon_revoke_refine kb oa ob ia ib :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  refines kb (Mon_revoke kb ob ib) (exec_mon_revoke (kabs kb) oa ia).
Proof.
  intros Hinv Hob <-. mon_facts Hinv.
  unfold refines, Mon_revoke, Mon_revoke_once, exec_mon_revoke.
  refine_run. all: idx_norm; lookup_sync; abs_merge; cap_child_facts.
  all: abs_step; ks_finish.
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
