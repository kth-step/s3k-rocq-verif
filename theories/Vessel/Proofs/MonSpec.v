From stdpp Require Import prelude propset.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Intop.
From S3K.ExecSem Require Import util config cap proc sched kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Abs.
From S3K.Vessel.Lib Require Import WordRel FsTactics.
From S3K.Verif Require Import ProcAbs KernelInv Config.
From S3K.Vessel.Proofs Require Import Ops Vessel Abs KernelAbs ProcSpec CapSpec FsS3K.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Functional step: monitor capabilities

The vessels of the [Mon] module at the decoded instance, against the
specification on [dabs], as in [MonSpec.v]. *)

Section Mon.

Context (k : kstate_A) (ob oa : nat).
Hypothesis Hinv : kinv_A k.
Hypothesis Hob : id_of ob = Some oa.

Local Lemma Hwf : dtable_wf 32 k.(ka_mon).
Proof. exact (kinv_mon_wf_A _ Hinv). Qed.

Local Lemma Hrepr : repr_A k.
Proof. apply Hinv. Qed.

Lemma Mon_valid_access_A i : Mon_valid_access_G ops_A k ob i = vaccess k.(ka_mon) ob i.
Proof. reflexivity. Qed.

(** The access check, with the slot it grants access to. *)
Lemma mon_access i :
  match cap_owner_get (dtable_abs k.(ka_mon)) oa i with
  | None => Mon_valid_access_G ops_A k ob i = Some false
  | Some ci => Mon_valid_access_G ops_A k ob i = Some true /\
      exists a, k.(ka_mon) !! i = Some a /\ ma_cfree a <> 0 /\ ma_owner a = ob /\
        ci = {| cowner := id_of (ma_owner a); cfree := ma_cfree a; csize := ma_csize a;
                cdata := {| mpid := ma_pid a - 1 |} |}
  end.
Proof.
  rewrite Mon_valid_access_A. pose proof (vaccess_spec _ ob oa i Hwf Hob) as H.
  destruct (cap_owner_get _ _ _); [|done]. destruct H as [Hv (a & Ha & Hnz & Ho & Hc)].
  split; [done|]. exists a. split_and!; try done. rewrite dcap_abs_nonempty in Hc by done.
  by injection Hc as <-.
Qed.

(** Small numbers: everything about a slot is bounded by the table. *)
Lemma mon_small i a : k.(ka_mon) !! i = Some a -> i + ma_csize a <= 32 /\ ma_cfree a <= ma_csize a.
Proof.
  intros Ha. pose proof (dwf_range _ _ Hwf _ _ Ha) as H1. pose proof (dwf_free_le _ _ Hwf _ _ Ha) as H2.
  rewrite (dwf_len _ _ Hwf) in H1. cbn in *. lia.
Qed.

Local Ltac small := rewrite ?modulus64 in *; lia.

(** ** Helpers *)

(** The process of a non-empty slot exists. *)
Lemma mon_proc i a :
  k.(ka_mon) !! i = Some a -> ma_cfree a <> 0 ->
  id_of (ma_pid a) = Some (ma_pid a - 1) /\ ma_pid a - 1 < PROC_CNT /\
  exists pr, k.(ka_procs) !! (ma_pid a - 1) = Some pr.
Proof.
  intros Ha Hnz. destruct (kinv_mon_pid _ _ _ Hinv Ha Hnz) as [Hid Hlt].
  split_and!; [done | done | apply proc_exists; [apply Hrepr | done]].
Qed.

(** As [MonSpec.Mon_get_pid_spec]: the identifier of the controlled process,
one-based, and zero without access. *)
Lemma Mon_get_pid_A i :
  Mon_get_pid_G ops_A k ob i =
    Some (match cap_owner_get (dtable_abs k.(ka_mon)) oa i with
          | Some ci => S ci.(cdata).(mpid)
          | None => 0
          end).
Proof.
  unfold Mon_get_pid_G. pose proof (mon_access i) as Hacc.
  destruct (cap_owner_get _ oa i) as [ci|]; [|by rewrite Hacc].
  destruct Hacc as [-> (a & Ha & Hnz & Ho & ->)].
  pose proof (Forall_lookup_1 _ _ _ _ (ra_mon_cap _ Hrepr) Ha Hnz) as Hp. unfold mon_repr_A in Hp.
  cbn [Option.bind Option.ret ops_A aget ks_mon mc_pid cdata mpid]. rewrite Ha.
  cbn [Option.bind Option.ret]. f_equal. lia.
Qed.

(** ** Introspection *)

Lemma Mon_introspect_check_A i j :
  match cap_owner_get (dtable_abs k.(ka_mon)) oa i with
  | None => Mon_introspect_check_G ops_A k ob i j = Some err_invalid_access
  | Some ci =>
      if decide (i <= j /\ j < i + ci.(csize))
      then Mon_introspect_check_G ops_A k ob i j = Some (err_success 0) /\ j < 32
      else Mon_introspect_check_G ops_A k ob i j = Some err_invalid_access
  end.
Proof.
  unfold Mon_introspect_check_G. pose proof (mon_access i) as Hacc.
  destruct (cap_owner_get _ oa i) as [ci|]; [|by rewrite Hacc].
  destruct Hacc as [-> (a & Ha & Hnz & Ho & ->)]. destruct (mon_small _ _ Ha) as [Hr Hle].
  cbn [Option.bind Option.ret ops_A aget ks_mon mc_csize negb n_ltu n_cmpu n_add e_lit csize].
  rewrite Ha. cbn [Option.bind Option.ret]. rewrite add_n_small by small. unfold cmp_n.
  case_decide; repeat case_bool_decide; cbn [orb]; first [split; [reflexivity | lia] | reflexivity | lia].
Qed.

(** The packed slot [j], as [exec_mon_introspect] packs its abstraction (zero
for an empty slot). *)
Lemma Mon_introspect_raw_A j a :
  k.(ka_mon) !! j = Some a ->
  Mon_introspect_raw_G ops_A k j =
    Some (match dcap_abs a with
          | None => Int64.zero
          | Some cj =>
              Int64.or (cap_header_pack
                          (match cj.(cowner) with None => Int64.zero | Some w => nat_to_int64 (S w) end)
                          (nat_to_int64 cj.(cfree)) (nat_to_int64 cj.(csize)))
                       (Int64.shl (nat_to_int64 (S cj.(cdata).(mpid))) (Int64.repr 48))
          end).
Proof.
  intros Ha. unfold Mon_introspect_raw_G, cap_header_pack_G.
  cbn [Option.bind Option.ret ops_A aget ks_mon mc_owner mc_cfree mc_csize mc_pid w_or w_shl w_lit n2w].
  rewrite Ha. cbn [Option.bind Option.ret]. f_equal.
  destruct (decide (ma_cfree a = 0)) as [Hz|Hnz].
  - rewrite dcap_abs_empty by done.
    rewrite (Forall_lookup_1 _ _ _ _ (ra_mon _ Hrepr) Ha Hz). reflexivity.
  - rewrite dcap_abs_nonempty by done.
    pose proof (Forall_lookup_1 _ _ _ _ (ra_mon_cap _ Hrepr) Ha Hnz) as Hp.
    destruct a as [ao af asz ap]. unfold mon_repr_A in Hp. cbn -[id_of] in Hp, Hnz |- *.
    replace (S (ap - 1)) with ap by lia.
    assert (Ho : n2w_n ao = match id_of ao with None => Int64.zero | Some w => nat_to_int64 (S w) end).
    { unfold id_of. case_decide; [by subst|]. unfold nat_to_int64, n2w_n. do 2 f_equal. lia. }
    rewrite <- Ho. reflexivity.
Qed.

(** ** Registers and suspension *)

(** The check of [Syscall_mon_reg_get], with the process it reads. *)
Lemma Mon_reg_get_check_A i :
  match cap_owner_get (dtable_abs k.(ka_mon)) oa i with
  | None => Mon_reg_get_check_G ops_A k ob i = Some err_invalid_access
  | Some ci => exists pr, k.(ka_procs) !! ci.(cdata).(mpid) = Some pr /\
      Mon_reg_get_check_G ops_A k ob i =
        Some (if proc_busy_get (proc_abs pr) then err_invalid_state else err_success 0)
  end.
Proof.
  unfold Mon_reg_get_check_G. pose proof (mon_access i) as Hacc.
  destruct (cap_owner_get _ oa i) as [ci|]; [|by rewrite Hacc].
  destruct Hacc as [-> (a & Ha & Hnz & Ho & ->)].
  destruct (mon_proc _ _ Ha Hnz) as (Hid & Hlt & pr & Hpr). exists pr. split; [done|].
  cbn [Option.bind Option.ret ops_A aget ks_mon mc_pid negb e_lit]. rewrite Ha.
  cbn [Option.bind Option.ret].
  rewrite (Proc_is_busy_A k _ _ pr Hid Hlt Hpr).
  cbn [Option.bind Option.ret]. by destruct (proc_busy_get _).
Qed.

End Mon.

(** ** The operations, by [fs_run]

The access case of the monitor table, for [fs_run]. *)
Ltac fs_mon_case ::=
  match goal with
  | Hk : kinv_A ?k, Hob : id_of ?ob = Some ?oa |- context [cap_owner_get (dtable_abs (ka_mon ?k)) ?oa ?i] =>
      let Hacc := fresh "Hacc" in
      pose proof (mon_access k ob oa Hk Hob i) as Hacc;
      destruct (cap_owner_get (dtable_abs (ka_mon k)) oa i);
      [ let a := fresh "a" in let Ha := fresh "Ha" in let Hnz := fresh "Hnz" in let Ho := fresh "Ho" in
        destruct Hacc as [? (a & Ha & Hnz & Ho & ->)]
      | ]
  end.

Section Ops.

Context (k : kstate_A) (ob oa : nat).
Hypothesis Hinv : kinv_A k.
Hypothesis Hob : id_of ob = Some oa.

Theorem mon_delete_A i :
  op_A k (Mon_delete_G ops_A k ob i) (Some (exec_mon_delete (dabs k) oa i)).
Proof. unfold Mon_delete_G, exec_mon_delete. fs_run. Qed.

Theorem mon_transfer_A i tb ta :
  id_of tb = Some ta ->
  op_A k (Mon_transfer_G ops_A k ob i tb) (Some (exec_mon_transfer (dabs k) oa i ta)).
Proof. intros Htb. unfold Mon_transfer_G, exec_mon_transfer. fs_run. Qed.

Theorem mon_derive_A i cs :
  (Z.of_nat cs < Int64.modulus)%Z ->
  op_A k (Mon_derive_G ops_A k ob i cs) (exec_mon_derive (dabs k) oa i cs).
Proof. intros Hcs. unfold Mon_derive_G, exec_mon_derive. fs_run. Qed.

Theorem mon_revoke_A i :
  op_A k (Mon_revoke_G ops_A k ob i) (exec_mon_revoke (dabs k) oa i).
Proof. unfold Mon_revoke_G, Mon_revoke_once_G, exec_mon_revoke. fs_run. Qed.

Theorem mon_suspend_A i b :
  op_A k (Mon_suspend_G ops_A k ob i b) (exec_mon_suspend (dabs k) oa i b).
Proof. unfold Mon_suspend_G, exec_mon_suspend. fs_run. Qed.

(** The register [reg] is below the number of registers (checked by the
callers, as in [Verif/MonSpec.mon_reg_set_spec]). *)
Theorem mon_reg_set_A i reg v :
  reg < REG_CNT ->
  op_A k (Mon_reg_set_G ops_A k ob i reg v) (exec_mon_reg_set (dabs k) oa i reg v).
Proof. intros Hreg. unfold Mon_reg_set_G, exec_mon_reg_set. fs_run. Qed.

End Ops.
