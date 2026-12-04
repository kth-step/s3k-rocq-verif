From stdpp Require Import prelude propset.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Intop.
From S3K.ExecSem Require Import util config cap proc sched kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Abs WordRel.
From S3K.Verif Require Import ProcAbs KernelInv Config.
From S3K.Verif.Vessel Require Import Ops Vessel Abs Dabs FProc FCap.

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

Local Ltac denied := cbn [Option.bind Option.ret]; apply op_A_err, Hrepr.

(** A slot keeps its process and extents; only its owner changes. *)
Lemma mon_set_owner i a o :
  k.(ka_mon) !! i = Some a -> ma_cfree a <> 0 ->
  repr_A (k <| ka_mon := <[ i := a <| ma_owner := o |> ]> k.(ka_mon) |>).
Proof.
  intros Ha Hnz. apply repr_A_set_mon; [| |apply Hrepr].
  - apply dtable_repr_insert; [apply Hrepr | done].
  - apply Forall_insert; [apply Hrepr|].
    exact (Forall_lookup_1 _ _ _ _ (ra_mon_cap _ Hrepr) Ha).
Qed.

Theorem mon_delete_A i :
  op_A k (Mon_delete_G ops_A k ob i) (Some (exec_mon_delete (dabs k) oa i)).
Proof.
  unfold Mon_delete_G, exec_mon_delete. change (kmon_tbl (dabs k)) with (dtable_abs k.(ka_mon)).
  pose proof (mon_access i) as Hacc.
  destruct (cap_owner_get (dtable_abs k.(ka_mon)) oa i) as [ci|]; [|rewrite Hacc; denied].
  destruct Hacc as [-> (a & Ha & Hnz & Ho & ->)]. cbn [Option.bind Option.ret ops_A aget aset ks_mon
    ks_set_mon ks_set_err mc_set_owner n_lit e_lit]. rewrite Ha. cbn [Option.bind Option.ret].
  rewrite (aset_A_lookup _ _ a) by done. cbn [Option.bind Option.ret].
  eexists. split_and!; [reflexivity | | | done | done].
  - rewrite dabs_set_err, dabs_set_mon, dtable_insert, lit_0. cbn.
    rewrite dcap_abs_nonempty by done. reflexivity.
  - apply repr_A_set_err. by apply mon_set_owner.
Qed.

Theorem mon_transfer_A i tb ta :
  id_of tb = Some ta ->
  op_A k (Mon_transfer_G ops_A k ob i tb) (Some (exec_mon_transfer (dabs k) oa i ta)).
Proof.
  intros Htb. unfold Mon_transfer_G, exec_mon_transfer.
  change (kmon_tbl (dabs k)) with (dtable_abs k.(ka_mon)).
  pose proof (mon_access i) as Hacc.
  destruct (cap_owner_get (dtable_abs k.(ka_mon)) oa i) as [ci|]; [|rewrite Hacc; denied].
  destruct Hacc as [-> (a & Ha & Hnz & Ho & ->)]. cbn [Option.bind Option.ret ops_A aget aset ks_mon
    ks_set_mon ks_set_err mc_set_owner n_lit e_lit]. rewrite Ha. cbn [Option.bind Option.ret].
  rewrite (aset_A_lookup _ _ a) by done. cbn [Option.bind Option.ret].
  eexists. split_and!; [reflexivity | | | done | done].
  - rewrite dabs_set_err, dabs_set_mon, dtable_insert. cbn.
    rewrite dcap_abs_nonempty by done. destruct a. cbn -[id_of] in *. by rewrite Htb.
  - apply repr_A_set_err. by apply mon_set_owner.
Qed.

(** Small numbers: everything about a slot is bounded by the table. *)
Lemma mon_small i a : k.(ka_mon) !! i = Some a -> i + ma_csize a <= 32 /\ ma_cfree a <= ma_csize a.
Proof.
  intros Ha. pose proof (dwf_range _ _ Hwf _ _ Ha) as H1. pose proof (dwf_free_le _ _ Hwf _ _ Ha) as H2.
  rewrite (dwf_len _ _ Hwf) in H1. cbn in *. lia.
Qed.

Local Ltac small := rewrite ?modulus64 in *; lia.

Theorem mon_derive_A i cs :
  (Z.of_nat cs < Int64.modulus)%Z ->
  op_A k (Mon_derive_G ops_A k ob i cs) (exec_mon_derive (dabs k) oa i cs).
Proof.
  intros Hcs. unfold Mon_derive_G, exec_mon_derive. change (kmon_tbl (dabs k)) with (dtable_abs k.(ka_mon)).
  pose proof (mon_access i) as Hacc.
  destruct (cap_owner_get (dtable_abs k.(ka_mon)) oa i) as [ci|]; [|rewrite Hacc; denied].
  destruct Hacc as [-> (a & Ha & Hnz & Ho & ->)]. destruct (mon_small _ _ Ha) as [Hr Hle].
  pose proof (Forall_lookup_1 _ _ _ _ (ra_mon_cap _ Hrepr) Ha Hnz) as Hp.
  rewrite dtable_size, (dwf_len _ _ Hwf). cbn [Option.bind Option.ret ops_A aget aset ks_mon
    ks_set_mon ks_set_err mc_set_owner mc_set_cfree mc_set_csize mc_set_pid mc_cfree mc_pid mc_owner
    n_lit e_lit n_eq n_cmpu n_add n_sub n2e cfree cmp_n].
  rewrite Ha. cbn [Option.bind Option.ret]. rewrite lit_0.
  destruct a as [ao af asz ap]. unfold mon_repr_A in Hp. cbn in Hnz, Ho, Hr, Hle, Hp |- *.
  destruct (decide (cs = 0 \/ af <= cs)) as [Hbad|Hok].
  { replace (bool_decide (cs = 0) || bool_decide (af <= cs))%bool with true
      by (symmetry; apply orb_true_iff; destruct Hbad; [left|right]; by apply bool_decide_eq_true_2).
    denied. }
  rewrite bool_decide_eq_false_2, bool_decide_eq_false_2 by tauto. cbn [orb].
  rewrite sub_n_small by small. rewrite (aset_A_lookup _ _ (mk_mon_A ao af asz ap)) by done.
  cbn [Option.bind Option.ret]. rewrite add_n_small by small.
  rewrite decide_True by lia.
  destruct (lookup_lt_is_Some_2 k.(ka_mon) (i + (af - cs)) ltac:(rewrite (dwf_len _ _ Hwf); lia)) as [b Hb].
  rewrite list_lookup_insert_ne by lia. rewrite Hb. cbn [Option.bind Option.ret].
  rewrite aset_A_lookup with (d := b) by (rewrite list_lookup_insert_ne by lia; done).
  cbn [Option.bind Option.ret].
  eexists. split_and!; [reflexivity | | | done | done].
  - rewrite dabs_set_err, dabs_set_mon, !dtable_insert. unfold cap_set.
    rewrite !dcap_abs_nonempty by (destruct b; cbn; lia). destruct b. cbn -[id_of].
    replace (i + af - cs) with (i + (af - cs)) by lia. rewrite Ho, Hob. reflexivity.
  - apply repr_A_set_err. apply repr_A_set_mon; [| |apply Hrepr].
    + apply dtable_repr_insert; [apply dtable_repr_insert; [apply Hrepr|]|];
        destruct b; cbn in *; intros; lia.
    + apply Forall_insert; [apply Forall_insert; [apply Hrepr|]|];
        destruct b; unfold mon_repr_A; cbn; lia.
Qed.

Theorem mon_revoke_A i :
  op_A k (Mon_revoke_G ops_A k ob i) (exec_mon_revoke (dabs k) oa i).
Proof.
  unfold Mon_revoke_G, Mon_revoke_once_G, exec_mon_revoke.
  change (kmon_tbl (dabs k)) with (dtable_abs k.(ka_mon)).
  pose proof (mon_access i) as Hacc.
  destruct (cap_owner_get (dtable_abs k.(ka_mon)) oa i) as [ci|]; [|rewrite Hacc; denied].
  destruct Hacc as [-> (a & Ha & Hnz & Ho & ->)]. destruct (mon_small _ _ Ha) as [Hr Hle].
  pose proof (Forall_lookup_1 _ _ _ _ (ra_mon_cap _ Hrepr) Ha Hnz) as Hp.
  cbn [Option.bind Option.ret ops_A aget aset ks_mon
    ks_set_mon ks_set_err mc_set_owner mc_set_cfree mc_set_csize mc_set_pid mc_cfree mc_csize
    n_lit e_lit n_ltu n_add n_sub n2e cfree csize].
  rewrite Ha. cbn [Option.bind Option.ret].
  destruct (decide (ma_cfree a < ma_csize a)) as [Hlt|Hge]; cycle 1.
  { rewrite bool_decide_eq_false_2 by done. denied. }
  destruct (lookup_lt_is_Some_2 k.(ka_mon) (i + ma_cfree a) ltac:(rewrite (dwf_len _ _ Hwf); lia)) as [b Hb].
  destruct (dwf_child _ _ Hwf _ _ _ Ha Hnz Hlt Hb) as [Hnzb Hsum]. cbn in Hnzb, Hsum.
  rewrite dtable_get, Hb. rewrite bool_decide_eq_true_2 by done.
  destruct a as [ao af asz ap]. unfold mon_repr_A in Hp. cbn in Hnz, Ho, Hr, Hle, Hp, Hlt, Hb, Hsum |- *.
  rewrite ?decide_True by done. rewrite add_n_small by small. rewrite Hb.
  cbn [fmap option_fmap option_map Option.bind Option.ret].
  rewrite (dcap_abs_nonempty b) by done.
  rewrite add_n_small by small. rewrite (aset_A_lookup _ _ (mk_mon_A ao af asz ap)) by done.
  cbn [Option.bind Option.ret].
  rewrite list_lookup_insert_ne by lia. rewrite Hb. cbn [Option.bind Option.ret].
  rewrite aset_A_lookup with (d := b) by (rewrite list_lookup_insert_ne by lia; done).
  cbn [Option.bind Option.ret]. rewrite lit_0.
  eexists. split_and!; [reflexivity | | | done | done].
  - rewrite dabs_set_err, dabs_set_mon, !dtable_insert. unfold cap_set.
    destruct b. cbn -[id_of] in *.
    rewrite (dcap_abs_empty (mk_mon_A 0 0 0 0)) by done. rewrite dcap_abs_nonempty by (cbn; lia).
    rewrite sub_n_small by small. rewrite ka_err_set_err. cbn -[id_of].
    unfold err_success, nat_to_int64, n2w_n. do 4 f_equal. lia.
  - apply repr_A_set_err. apply repr_A_set_mon; [| |apply Hrepr].
    + apply dtable_repr_insert; [apply dtable_repr_insert; [apply Hrepr|]|]; destruct b; cbn; [intros; lia | done].
    + apply Forall_insert; [apply Forall_insert; [apply Hrepr|]|]; unfold mon_repr_A; destruct b; cbn; lia.
Qed.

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

Theorem mon_suspend_A i b :
  op_A k (Mon_suspend_G ops_A k ob i b) (exec_mon_suspend (dabs k) oa i b).
Proof.
  unfold Mon_suspend_G, exec_mon_suspend. change (kmon_tbl (dabs k)) with (dtable_abs k.(ka_mon)).
  pose proof (mon_access i) as Hacc.
  destruct (cap_owner_get (dtable_abs k.(ka_mon)) oa i) as [ci|]; [|rewrite Hacc; denied].
  destruct Hacc as [-> (a & Ha & Hnz & Ho & ->)].
  destruct (mon_proc _ _ Ha Hnz) as (Hid & Hlt & pr & Hpr).
  destruct (Proc_suspend_set_A k _ _ pr (ra_procs _ Hrepr) Hid Hlt Hpr b) as (procs' & Hs & Hu & Hw').
  cbn [Option.bind Option.ret ops_A aget ks_mon mc_pid ks_set_err e_lit]. rewrite Ha.
  cbn [Option.bind Option.ret]. rewrite Hs. cbn [Option.bind Option.ret].
  change (kptable (dabs k)) with (array_abs proc_abs k.(ka_procs)). cbn [cdata mpid]. rewrite Hu.
  eexists. split_and!; [reflexivity | | | done | done].
  - rewrite dabs_set_err, dabs_set_procs. reflexivity.
  - apply repr_A_set_err, repr_A_set_procs; [done | apply Hrepr].
Qed.

(** The register [reg] is below the number of registers (checked by the
callers, as in [MonSpec.mon_reg_set_spec]). *)
Theorem mon_reg_set_A i reg v :
  reg < REG_CNT ->
  op_A k (Mon_reg_set_G ops_A k ob i reg v) (exec_mon_reg_set (dabs k) oa i reg v).
Proof.
  intros Hreg. unfold Mon_reg_set_G, exec_mon_reg_set.
  change (kmon_tbl (dabs k)) with (dtable_abs k.(ka_mon)).
  pose proof (mon_access i) as Hacc.
  destruct (cap_owner_get (dtable_abs k.(ka_mon)) oa i) as [ci|]; [|rewrite Hacc; denied].
  destruct Hacc as [-> (a & Ha & Hnz & Ho & ->)].
  destruct (mon_proc _ _ Ha Hnz) as (Hid & Hlt & pr & Hpr).
  pose proof (ra_procs _ Hrepr) as Hw.
  cbn [Option.bind Option.ret ops_A aget ks_mon mc_pid ks_set_err e_lit negb]. rewrite Ha.
  cbn [Option.bind Option.ret]. rewrite (Proc_is_busy_A k _ _ pr Hid Hlt Hpr).
  cbn [Option.bind Option.ret].
  change (kptable (dabs k)) with (array_abs proc_abs k.(ka_procs)). cbn [cdata mpid].
  rewrite (ptable_get_abs _ _ _ Hpr). cbn [proc_abs pregs].
  rewrite decide_False by (destruct Hw as [_ H]; destruct (H _ _ Hpr) as [-> _]; tauto).
  destruct (proc_busy_get (proc_abs pr)); [apply op_A_err, Hrepr|].
  destruct (Proc_set_reg_idx_A k _ _ pr Hw Hid Hlt Hpr reg v Hreg) as (procs' & Hs & Hu & Hw').
  rewrite Hs, Hu. cbn [Option.bind Option.ret].
  eexists. split_and!; [reflexivity | | | done | done].
  - rewrite dabs_set_err, dabs_set_procs. reflexivity.
  - apply repr_A_set_err, repr_A_set_procs; [done | apply Hrepr].
Qed.

End Mon.
