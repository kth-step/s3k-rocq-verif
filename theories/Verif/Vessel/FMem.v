From stdpp Require Import prelude propset.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Intop.
From S3K.ExecSem Require Import util config cap proc kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Abs WordRel.
From S3K.Verif Require Import ProcAbs MemAbs KernelInv Config.
From S3K.Verif.Vessel Require Import Ops Vessel Abs Dabs FProc FCap.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Functional step: memory capabilities, part 1

The vessels of the [Mem] module that do not touch PMP configurations or
permissions, at the decoded instance, against the specification on [dabs], as
in [MemSpec.v]. *)

(** ** Slots *)

Lemma lit_n32_0 : lit_n32 0 = 0. Proof. reflexivity. Qed.
Lemma lit_n32_1 : lit_n32 1 = 1. Proof. reflexivity. Qed.

Lemma sub_n32_small n m : m <= n -> n <= PMP_CNT -> sub_n32 n m = n - m.
Proof.
  intros ? ?. unfold sub_n32, mod32. change Int.modulus with 4294967296%Z.
  rewrite Z.mod_small by lia. lia.
Qed.

(** As [MemSpec.Mem_clear_slot_spec]: the PMP entry of the slot of a
capability is cleared if it has an owner and a slot. The owner is none or a
process, and the slot is a PMP entry or none. *)
Lemma Mem_clear_slot_A k o s :
  procs_wf k.(ka_procs) -> s <= PMP_CNT -> (forall p, id_of o = Some p -> p < PROC_CNT) ->
  exists procs', Mem_clear_slot_G ops_A k o s = Some (k <| ka_procs := procs' |>) /\
    ptable_pmp_try_clear (id_of o) (slot_of s) (array_abs proc_abs k.(ka_procs)) =
      Some (array_abs proc_abs procs') /\
    procs_wf procs'.
Proof.
  intros Hw Hs Ho. unfold Mem_clear_slot_G.
  cbn [ops_A n_cmpu s_ne n_lit s_lit s_sub s2n]. unfold cmp_n. rewrite lit_0, lit_n32_0, lit_n32_1.
  destruct (decide (o = 0 \/ s = 0)) as [Hz|Hnz].
  - exists k.(ka_procs). split_and!; [| | done].
    { repeat case_bool_decide; cbn [andb]; first [exfalso; lia | by destruct k]. }
    destruct Hz as [-> | ->]; [done|]. unfold slot_of. rewrite decide_True by lia.
    by destruct (id_of o).
  - rewrite !bool_decide_eq_true_2 by lia. cbn [andb]. rewrite sub_n32_small by lia.
    assert (Hid : id_of o = Some (o - 1)) by (apply id_of_Some; lia).
    pose proof (Ho _ Hid) as Hp. destruct (proc_exists _ _ Hw Hp) as [pr Hpr].
    destruct (Proc_pmp_clear_A k o (o - 1) pr Hw Hid Hp Hpr (s - 1) ltac:(lia))
      as (procs' & H1 & H2 & H3).
    exists procs'. split_and!; [exact H1 | | exact H3].
    rewrite Hid. unfold slot_of. rewrite decide_False by lia. exact H2.
Qed.

Section Mem.

Context (k : kstate_A) (ob oa : nat).
Hypothesis Hinv : kinv_A k.
Hypothesis Hob : id_of ob = Some oa.

Local Lemma Hwf : dtable_wf 32 k.(ka_mem).
Proof. exact (kinv_mem_wf_A _ Hinv). Qed.

Local Lemma Hrepr : repr_A k.
Proof. apply Hinv. Qed.

Lemma Mem_valid_access_A i : Mem_valid_access_G ops_A k ob i = vaccess k.(ka_mem) ob i.
Proof. reflexivity. Qed.

(** The access check, with the slot it grants access to. *)
Lemma mem_access i :
  match cap_owner_get (dtable_abs k.(ka_mem)) oa i with
  | None => Mem_valid_access_G ops_A k ob i = Some false
  | Some ci => Mem_valid_access_G ops_A k ob i = Some true /\
      exists a, k.(ka_mem) !! i = Some a /\ ea_cfree a <> 0 /\ ea_owner a = ob /\
        ci = {| cowner := id_of (ea_owner a); cfree := ea_cfree a; csize := ea_csize a;
                cdata := {| mbase := ea_base a; msize := ea_size a; mslot := slot_of (ea_slot a);
                            mperm := perm_abs (ea_rwx a) |} |}
  end.
Proof.
  rewrite Mem_valid_access_A. pose proof (vaccess_spec _ ob oa i Hwf Hob) as H.
  destruct (cap_owner_get _ _ _); [|done]. destruct H as [Hv (a & Ha & Hnz & Ho & Hc)].
  split; [done|]. exists a. split_and!; try done. rewrite dcap_abs_nonempty in Hc by done.
  by injection Hc as <-.
Qed.

(** The facts of a slot that [Mem_clear_slot] needs: its slot is a PMP entry or
none, its owner is none or a process. *)
Lemma mem_slot i a :
  k.(ka_mem) !! i = Some a ->
  mem_repr_A a /\ forall p, id_of (ea_owner a) = Some p -> p < PROC_CNT.
Proof.
  intros Ha. split; [exact (Forall_lookup_1 _ _ _ _ (ra_mem_cap _ Hrepr) Ha)|].
  intros p Hp. exact (dwf_owner _ _ Hwf _ _ p Ha Hp).
Qed.

Local Ltac denied := cbn [Option.bind Option.ret]; apply op_A_err, Hrepr.

Local Ltac mem_cbn :=
  cbn -[Mem_clear_slot_G dabs id_of slot_of perm_abs cap_set dtable_abs aset_A
        ptable_pmp_try_clear array_abs MEM_ADDR_LIMIT] in *.

(** The same on the goal only: on the context it would also unfold the
invariant. [MEM_ADDR_LIMIT] is [2 ^ 56] in [nat]: never unfold it. *)
Local Ltac mem_red :=
  cbn -[Mem_clear_slot_G dabs id_of slot_of perm_abs cap_set dtable_abs aset_A
        ptable_pmp_try_clear array_abs add_n sub_n n2w_n Int.repr MEM_ADDR_LIMIT].

(** Small numbers: everything about a slot is bounded by the table. *)
Lemma mem_small i a : k.(ka_mem) !! i = Some a -> i + ea_csize a <= 32 /\ ea_cfree a <= ea_csize a.
Proof.
  intros Ha. pose proof (dwf_range _ _ Hwf _ _ Ha) as H1. pose proof (dwf_free_le _ _ Hwf _ _ Ha) as H2.
  rewrite (dwf_len _ _ Hwf) in H1. cbn in *. lia.
Qed.

Local Ltac small := rewrite ?modulus64 in *; lia.

Theorem mem_delete_A i :
  op_A k (Mem_delete_G ops_A k ob i) (exec_mem_delete (dabs k) oa i).
Proof.
  unfold Mem_delete_G, exec_mem_delete. change (kmem_tbl (dabs k)) with (dtable_abs k.(ka_mem)).
  pose proof (mem_access i) as Hacc.
  destruct (cap_owner_get (dtable_abs k.(ka_mem)) oa i) as [ci|]; [|rewrite Hacc; denied].
  destruct Hacc as [-> (a & Ha & Hnz & Ho & ->)]. destruct (mem_slot _ _ Ha) as [(_ & Hs & _) Hown].
  rewrite Ho in Hown.
  destruct (Mem_clear_slot_A k ob (ea_slot a) (ra_procs _ Hrepr) Hs Hown) as (procs' & Hc & Hu & Hw').
  cbn [Option.bind Option.ret ops_A aget aset ks_mem ks_set_mem ks_set_err ec_slot ec_set_owner
    n_lit e_lit]. rewrite Ha. cbn [Option.bind Option.ret]. rewrite Hc. cbn [Option.bind Option.ret].
  change (kptable (dabs k)) with (array_abs proc_abs k.(ka_procs)).
  cbn [cowner cdata mslot]. rewrite Ho, Hu.
  destruct a as [ao af acs asl arwx ab asz]. mem_cbn. rewrite ka_mem_set_procs, Ha. cbn [Option.bind Option.ret].
  rewrite (aset_A_lookup _ _ (mk_mem_A ao af acs asl arwx ab asz)) by done.
  cbn [Option.bind Option.ret]. rewrite lit_0.
  eexists. split_and!; [reflexivity | | | done | done].
  - rewrite dabs_set_err, dabs_set_mem, dabs_set_procs, dtable_insert. unfold cap_set.
    rewrite dcap_abs_nonempty by (cbn; lia). reflexivity.
  - apply repr_A_set_err, repr_A_set_mem; [| | apply repr_A_set_procs; [done | apply Hrepr]].
    + apply dtable_repr_insert; [apply Hrepr | intros H; exfalso; exact (Hnz H)].
    + apply Forall_insert; [apply Hrepr|]. exact (Forall_lookup_1 _ _ _ _ (ra_mem_cap _ Hrepr) Ha).
Qed.

Theorem mem_transfer_A i tb ta :
  id_of tb = Some ta ->
  op_A k (Mem_transfer_G ops_A k ob i tb) (exec_mem_transfer (dabs k) oa i ta).
Proof.
  intros Htb. unfold Mem_transfer_G, exec_mem_transfer.
  change (kmem_tbl (dabs k)) with (dtable_abs k.(ka_mem)).
  pose proof (mem_access i) as Hacc.
  destruct (cap_owner_get (dtable_abs k.(ka_mem)) oa i) as [ci|]; [|rewrite Hacc; denied].
  destruct Hacc as [-> (a & Ha & Hnz & Ho & ->)]. destruct (mem_slot _ _ Ha) as [(_ & Hs & _) Hown].
  rewrite Ho in Hown.
  destruct (Mem_clear_slot_A k ob (ea_slot a) (ra_procs _ Hrepr) Hs Hown) as (procs' & Hc & Hu & Hw').
  cbn [Option.bind Option.ret ops_A aget aset ks_mem ks_set_mem ks_set_err ec_slot ec_set_owner
    ec_set_slot n_lit s_lit e_lit]. rewrite Ha. cbn [Option.bind Option.ret]. rewrite Hc.
  cbn [Option.bind Option.ret].
  change (kptable (dabs k)) with (array_abs proc_abs k.(ka_procs)).
  cbn [cowner cdata mslot]. rewrite Ho, Hu.
  destruct a as [ao af acs asl arwx ab asz]. mem_cbn. rewrite ka_mem_set_procs, Ha.
  cbn [Option.bind Option.ret].
  rewrite (aset_A_lookup _ _ (mk_mem_A ao af acs asl arwx ab asz)) by done.
  cbn [Option.bind Option.ret]. rewrite lit_n32_0.
  eexists. split_and!; [reflexivity | | | done | done].
  - rewrite dabs_set_err, dabs_set_mem, dabs_set_procs, dtable_insert. unfold cap_set.
    rewrite dcap_abs_nonempty by (cbn; lia). rewrite <- Htb. reflexivity.
  - apply repr_A_set_err, repr_A_set_mem; [| | apply repr_A_set_procs; [done | apply Hrepr]].
    + apply dtable_repr_insert; [apply Hrepr | intros H; exfalso; exact (Hnz H)].
    + apply Forall_insert; [apply Hrepr|].
      pose proof (Forall_lookup_1 _ _ _ _ (ra_mem_cap _ Hrepr) Ha) as Hp.
      unfold mem_repr_A in Hp |- *. cbn [ea_base ea_size ea_slot ea_rwx] in Hp.
      change (ab + asz <= MEM_ADDR_LIMIT /\ 0 <= PMP_CNT /\ Int.and arwx (Int.repr 7) = arwx).
      split_and!; [lia | lia | apply Hp].
Qed.

(** As [MemSpec.mem_revoke_spec]: the child is merged into its parent, and the
PMP entry of the child's slot is cleared in its owner. *)
Theorem mem_revoke_A i :
  op_A k (Mem_revoke_G ops_A k ob i) (exec_mem_revoke (dabs k) oa i).
Proof.
  unfold Mem_revoke_G, Mem_revoke_once_G, exec_mem_revoke.
  change (kmem_tbl (dabs k)) with (dtable_abs k.(ka_mem)).
  pose proof (mem_access i) as Hacc.
  destruct (cap_owner_get (dtable_abs k.(ka_mem)) oa i) as [ci|]; [|rewrite Hacc; denied].
  destruct Hacc as [-> (a & Ha & Hnz & Ho & ->)]. destruct (mem_small _ _ Ha) as [Hr Hle].
  cbn [Option.bind Option.ret ops_A aget aset ks_mem ks_set_mem ks_set_err ec_owner ec_slot ec_cfree
    ec_csize ec_set_owner ec_set_cfree ec_set_csize ec_set_slot ec_set_rwx ec_set_base ec_set_size
    n_lit s_lit b_lit e_lit n_ltu n_add n_sub n2e cfree csize].
  rewrite Ha. cbn [Option.bind Option.ret].
  destruct (decide (ea_cfree a < ea_csize a)) as [Hlt|Hge]; cycle 1.
  { rewrite bool_decide_eq_false_2 by done. denied. }
  destruct (lookup_lt_is_Some_2 k.(ka_mem) (i + ea_cfree a) ltac:(rewrite (dwf_len _ _ Hwf); lia))
    as [b Hb].
  destruct (dwf_child _ _ Hwf _ _ _ Ha Hnz Hlt Hb) as [Hnzb Hsum]. cbn in Hnzb, Hsum.
  destruct (mem_slot _ _ Hb) as [(_ & Hsb & _) Hownb].
  rewrite bool_decide_eq_true_2 by done. rewrite add_n_small by small. rewrite Hb.
  cbn [Option.bind Option.ret]. rewrite dtable_get, Hb. cbn [fmap option_fmap option_map].
  rewrite (dcap_abs_nonempty b) by done. rewrite (aset_A_lookup _ _ a) by done.
  cbn [Option.bind Option.ret].
  rewrite list_lookup_insert_ne by lia. rewrite Hb. cbn [Option.bind Option.ret].
  rewrite aset_A_lookup with (d := b) by (rewrite list_lookup_insert_ne by lia; done).
  cbn [Option.bind Option.ret]. rewrite lit_0, lit_n32_0.
  destruct a as [ao af acs asl arwx ab asz], b as [bo bf bcs bsl brwx bb bsz].
  cbn [ea_owner ea_cfree ea_csize ea_slot ea_rwx ea_base ea_size] in *. mem_red.
  rewrite !add_n_small by small. rewrite sub_n_small by small.
  match goal with |- context [Mem_clear_slot_G ops_A ?k1 bo bsl] =>
    destruct (Mem_clear_slot_A k1 bo bsl ltac:(exact (ra_procs _ Hrepr)) Hsb Hownb)
      as (procs' & Hc & Hu & Hw') end.
  rewrite Hc. change (kptable (dabs k)) with (array_abs proc_abs k.(ka_procs)).
  rewrite (Hu : ptable_pmp_try_clear (id_of bo) (slot_of bsl) (array_abs proc_abs k.(ka_procs)) = _).
  replace (acs - (af + bf)) with (acs - af - bf) by lia.
  eexists. split_and!; [reflexivity | | | done | done].
  - rewrite dabs_set_procs, dabs_set_err, dabs_set_mem, !dtable_insert. unfold cap_set.
    rewrite (dcap_abs_empty (mk_mem_A 0 0 0 0 (Int.repr 0) 0 0)) by done.
    rewrite dcap_abs_nonempty by (cbn; lia). reflexivity.
  - apply repr_A_set_procs; [done|]. apply repr_A_set_err, repr_A_set_mem; [| | apply Hrepr].
    + apply dtable_repr_insert; [apply dtable_repr_insert; [apply Hrepr|]|];
        cbn; intros; first [lia | done].
    + apply Forall_insert; [apply Forall_insert; [apply Hrepr|]|].
      * exact (Forall_lookup_1 _ _ _ _ (ra_mem_cap _ Hrepr) Ha).
      * unfold mem_repr_A. cbn [ea_base ea_size ea_slot ea_rwx]. split_and!; [lia | lia | reflexivity].
Qed.

End Mem.
