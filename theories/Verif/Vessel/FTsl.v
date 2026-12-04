From stdpp Require Import prelude propset.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Intop.
From S3K.ExecSem Require Import util config cap sched kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Abs WordRel.
From S3K.Verif Require Import KernelInv Config.
From S3K.Verif.Vessel Require Import Ops Vessel Abs Dabs FCap.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Functional step: time slice capabilities

The vessels of the [Sched_set] helper and of the [Tsl] module at the decoded
instance, against the specification on [dabs], as in [SchedSpec.v] and
[TslSpec.v]. *)

(** ** The schedule *)

(** The shape of the decoded schedule (as [KernelInv.sched_shape]). *)
Definition dsched_shape (s : list (list frame_A)) : Prop :=
  length s = HART_CNT /\ Forall (fun hs => length hs = TSLOT_CNT) s.

Lemma kinv_dsched_shape k : kinv_A k -> dsched_shape k.(ka_sched).
Proof.
  intros [_ (_ & _ & _ & _ & _ & Hlen & Hwf)].
  change (ksched (dabs k)) with (sched_abs_A k.(ka_sched)) in Hlen, Hwf.
  unfold sched_abs_A in Hlen, Hwf. rewrite length_fmap in Hlen. split; [done|].
  apply Forall_lookup_2. intros h hs Hhs.
  assert (Hq : (hsched_abs_A <$> k.(ka_sched)) !! h = Some (hsched_abs_A hs))
    by (rewrite list_lookup_fmap, Hhs; done).
  destruct (Hwf _ _ Hq) as [Hsz _]. unfold hsched_abs_A, hsched_size in Hsz.
  by rewrite length_fmap in Hsz.
Qed.

(** As [SchedSpec.Sched_set_spec]: at a hart and slot in range, [Sched_set]
is [sched_set] on the abstraction, and keeps the shape. *)
Lemma Sched_set_A s h b pid len :
  dsched_shape s -> h < HART_CNT -> b < TSLOT_CNT ->
  exists s', Sched_set_G ops_A s h b pid len = Some s' /\
    sched_abs_A s' = sched_set (sched_abs_A s) (h, b, id_of pid, len) /\ dsched_shape s'.
Proof.
  intros [Hlen Hrows] Hh Hb.
  destruct (lookup_lt_is_Some_2 s h ltac:(lia)) as [hs Hhs].
  pose proof (Forall_lookup_1 _ _ _ _ Hrows Hhs) as Hhl. cbn beta in Hhl.
  destruct (lookup_lt_is_Some_2 hs b ltac:(lia)) as [f Hf].
  unfold Sched_set_G. cbn [ops_A aget aset fr_set_pid fr_set_length Option.bind Option.ret].
  rewrite Hhs. cbn [Option.bind Option.ret]. rewrite Hf. cbn [Option.bind Option.ret].
  unfold aset_A. rewrite decide_True by lia. cbn [Option.bind Option.ret].
  rewrite decide_True by lia.
  eexists. split; [reflexivity|]. split.
  - unfold sched_abs_A, sched_set. rewrite list_lookup_fmap, Hhs. cbn [fmap option_fmap option_map].
    rewrite list_fmap_insert. f_equal. unfold hsched_abs_A, hsched_set.
    rewrite list_fmap_insert. reflexivity.
  - split; [by rewrite length_insert|]. apply Forall_insert; [done|]. cbn beta.
    by rewrite length_insert.
Qed.

(** ** Facts of the invariant *)

(** The extents of a non-empty slot (as [KernelInv.tsl_slot]). *)
Lemma tsl_slot_A k i a :
  kinv_A k -> k.(ka_tsl) !! i = Some a -> ta_cfree a <> 0 ->
  0 < ta_size a /\ ta_free a <= ta_size a /\ ta_base a + ta_size a <= TSLOT_CNT /\
  ta_hart a < HART_CNT.
Proof.
  intros [_ (_ & _ & _ & (_ & Hc & _) & _ & _)] Ha Hnz.
  change (ktsl_tbl (dabs k)) with (dtable_abs k.(ka_tsl)) in Hc.
  specialize (Hc i). rewrite dtable_get, Ha in Hc. cbn [fmap option_fmap option_map] in Hc.
  rewrite dcap_abs_nonempty in Hc by done. exact (Hc _ eq_refl).
Qed.

Section Tsl.

Context (k : kstate_A) (ob oa : nat).
Hypothesis Hinv : kinv_A k.
Hypothesis Hob : id_of ob = Some oa.

Local Lemma Hwf : dtable_wf 32 k.(ka_tsl).
Proof. exact (kinv_tsl_wf_A _ Hinv). Qed.

Local Lemma Hrepr : repr_A k.
Proof. apply Hinv. Qed.

Local Lemma Hsh : dsched_shape k.(ka_sched).
Proof. exact (kinv_dsched_shape _ Hinv). Qed.

Lemma Tsl_valid_access_A i : Tsl_valid_access_G ops_A k ob i = vaccess k.(ka_tsl) ob i.
Proof. reflexivity. Qed.

(** The access check, with the slot it grants access to. *)
Lemma tsl_access i :
  match cap_owner_get (dtable_abs k.(ka_tsl)) oa i with
  | None => Tsl_valid_access_G ops_A k ob i = Some false
  | Some ci => Tsl_valid_access_G ops_A k ob i = Some true /\
      exists a, k.(ka_tsl) !! i = Some a /\ ta_cfree a <> 0 /\ ta_owner a = ob /\
        ci = {| cowner := id_of (ta_owner a); cfree := ta_cfree a; csize := ta_csize a;
                cdata := {| thart := ta_hart a; tbase := ta_base a; tsize := ta_size a;
                            tfree := ta_free a |} |}
  end.
Proof.
  rewrite Tsl_valid_access_A. pose proof (vaccess_spec _ ob oa i Hwf Hob) as H.
  destruct (cap_owner_get _ _ _); [|done]. destruct H as [Hv (a & Ha & Hnz & Ho & Hc)].
  split; [done|]. exists a. split_and!; try done. rewrite dcap_abs_nonempty in Hc by done.
  by injection Hc as <-.
Qed.

Local Ltac denied := cbn [Option.bind Option.ret]; apply op_A_err, Hrepr.

(** Small numbers: everything about a slot is bounded by the table. *)
Lemma tsl_small i a : k.(ka_tsl) !! i = Some a -> i + ta_csize a <= 32 /\ ta_cfree a <= ta_csize a.
Proof.
  intros Ha. pose proof (dwf_range _ _ Hwf _ _ Ha) as H1. pose proof (dwf_free_le _ _ Hwf _ _ Ha) as H2.
  rewrite (dwf_len _ _ Hwf) in H1. cbn in *. lia.
Qed.

Local Ltac small := rewrite ?modulus64 in *; lia.

(** The steps shared by the operations: the slot, its extents, the reduced
record updates. *)
Local Ltac tsl_open Hacc a Ha Hnz Ho :=
  destruct Hacc as [-> (a & Ha & Hnz & Ho & ->)];
  let Hsz := fresh "Hsz" in let Hfs := fresh "Hfs" in let Hbs := fresh "Hbs" in
  let Hh := fresh "Hh" in let Hr := fresh "Hr" in let Hle := fresh "Hle" in
  destruct (tsl_slot_A _ _ _ Hinv Ha Hnz) as (Hsz & Hfs & Hbs & Hh);
  destruct (tsl_small _ _ Ha) as [Hr Hle].

Local Ltac tsl_cbn :=
  cbn -[Sched_set_G dabs id_of sched_set cap_set dtable_abs aset_A] in *.

Theorem tsl_delete_A i :
  op_A k (Tsl_delete_G ops_A k ob i) (Some (exec_tsl_delete (dabs k) oa i)).
Proof.
  unfold Tsl_delete_G, exec_tsl_delete. change (ktsl_tbl (dabs k)) with (dtable_abs k.(ka_tsl)).
  pose proof (tsl_access i) as Hacc.
  destruct (cap_owner_get (dtable_abs k.(ka_tsl)) oa i) as [ci|]; [|rewrite Hacc; denied].
  tsl_open Hacc a Ha Hnz Ho.
  cbn [Option.bind Option.ret ops_A aget aset ks_tsl ks_set_tsl ks_sched ks_set_sched ks_set_err
    tc_set_owner tc_free tc_hart tc_base n_lit e_lit n_cmpu]. rewrite Ha. cbn [Option.bind Option.ret].
  rewrite (aset_A_lookup _ _ a) by done. cbn [Option.bind Option.ret]. rewrite lit_0.
  destruct a as [ao af acs ah ab asz afr]. tsl_cbn.
  destruct (decide (afr = 0)) as [Hf0|Hf0].
  - rewrite bool_decide_eq_false_2 by lia. rewrite decide_False by lia.
    eexists. split_and!; [reflexivity | | | done | done].
    + rewrite dabs_set_err, dabs_set_sched, dabs_set_tsl, dtable_insert. unfold cap_set.
      rewrite dcap_abs_nonempty by (cbn; lia). reflexivity.
    + apply repr_A_set_err, repr_A_set_sched, repr_A_set_tsl; [|apply Hrepr].
      apply dtable_repr_insert; [apply Hrepr | cbn; lia].
  - rewrite bool_decide_eq_true_2 by lia. rewrite decide_True by lia.
    destruct (Sched_set_A (ka_sched k) ah ab 0 afr Hsh Hh ltac:(lia)) as (s' & Hs & Habs & Hsh').
    rewrite Hs. cbn [Option.bind Option.ret].
    eexists. split_and!; [reflexivity | | | done | done].
    + rewrite dabs_set_err, dabs_set_sched, dabs_set_tsl, dtable_insert, Habs. unfold cap_set.
      rewrite dcap_abs_nonempty by (cbn; lia). reflexivity.
    + apply repr_A_set_err, repr_A_set_sched, repr_A_set_tsl; [|apply Hrepr].
      apply dtable_repr_insert; [apply Hrepr | cbn; lia].
Qed.

Theorem tsl_transfer_A i tb ta :
  id_of tb = Some ta ->
  op_A k (Tsl_transfer_G ops_A k ob i tb) (Some (exec_tsl_transfer (dabs k) oa i ta)).
Proof.
  intros Htb. unfold Tsl_transfer_G, exec_tsl_transfer.
  change (ktsl_tbl (dabs k)) with (dtable_abs k.(ka_tsl)).
  pose proof (tsl_access i) as Hacc.
  destruct (cap_owner_get (dtable_abs k.(ka_tsl)) oa i) as [ci|]; [|rewrite Hacc; denied].
  tsl_open Hacc a Ha Hnz Ho.
  cbn [Option.bind Option.ret ops_A aget aset ks_tsl ks_set_tsl ks_sched ks_set_sched ks_set_err
    tc_set_owner tc_free tc_hart tc_base n_lit e_lit n_cmpu]. rewrite Ha. cbn [Option.bind Option.ret].
  rewrite (aset_A_lookup _ _ a) by done. rewrite lit_0.
  destruct a as [ao af acs ah ab asz afr]. tsl_cbn.
  destruct (decide (afr = 0)) as [Hf0|Hf0].
  - rewrite bool_decide_eq_false_2 by lia. rewrite decide_False by lia. cbn [Option.bind Option.ret].
    eexists. split_and!; [reflexivity | | | done | done].
    + rewrite dabs_set_err, dabs_set_sched, dabs_set_tsl, dtable_insert. unfold cap_set.
      rewrite dcap_abs_nonempty by (cbn; lia). cbn -[id_of dtable_abs]. by rewrite Htb.
    + apply repr_A_set_err, repr_A_set_sched, repr_A_set_tsl; [|apply Hrepr].
      apply dtable_repr_insert; [apply Hrepr | cbn; lia].
  - rewrite bool_decide_eq_true_2 by lia. rewrite decide_True by lia.
    destruct (Sched_set_A (ka_sched k) ah ab tb afr Hsh Hh ltac:(lia)) as (s' & Hs & Habs & Hsh').
    rewrite Hs. cbn [Option.bind Option.ret].
    eexists. split_and!; [reflexivity | | | done | done].
    + rewrite dabs_set_err, dabs_set_sched, dabs_set_tsl, dtable_insert, Habs. unfold cap_set.
      rewrite dcap_abs_nonempty by (cbn; lia). cbn -[id_of dtable_abs sched_set]. by rewrite Htb.
    + apply repr_A_set_err, repr_A_set_sched, repr_A_set_tsl; [|apply Hrepr].
      apply dtable_repr_insert; [apply Hrepr | cbn; lia].
Qed.

Theorem tsl_derive_A i cs ts :
  op_A k (Tsl_derive_G ops_A k ob i cs ts) (exec_tsl_derive (dabs k) oa i cs ts).
Proof.
  unfold Tsl_derive_G, Tsl_not_derivable_G, exec_tsl_derive.
  change (ktsl_tbl (dabs k)) with (dtable_abs k.(ka_tsl)).
  pose proof (tsl_access i) as Hacc.
  destruct (cap_owner_get (dtable_abs k.(ka_tsl)) oa i) as [ci|]; [|rewrite Hacc; denied].
  tsl_open Hacc a Ha Hnz Ho. rewrite dtable_size, (dwf_len _ _ Hwf).
  cbn [Option.bind Option.ret ops_A aget aset ks_tsl ks_set_tsl ks_sched ks_set_sched ks_set_err
    tc_set_owner tc_set_cfree tc_set_csize tc_set_hart tc_set_base tc_set_size tc_set_free
    tc_owner tc_cfree tc_csize tc_free tc_hart tc_base n_lit e_lit n_cmpu n_eq n_add n_sub n2e].
  rewrite Ha. cbn [Option.bind Option.ret]. rewrite lit_0.
  destruct a as [ao af acs ah ab asz afr]. tsl_cbn. subst ao.
  destruct (decide (cs = 0 \/ af <= cs \/ ts = 0 \/ afr < ts)) as [Hbad|Hok].
  { repeat case_bool_decide; cbn [orb]; first [denied | exfalso; lia]. }
  rewrite !bool_decide_eq_false_2 by lia. cbn [orb].
  rewrite decide_True by lia.
  rewrite (sub_n_small af cs), (sub_n_small afr ts) by small. rewrite !add_n_small by small.
  rewrite (aset_A_lookup _ _ (mk_tsl_A ob af acs ah ab asz afr)) by done. cbn [Option.bind Option.ret].
  destruct (lookup_lt_is_Some_2 k.(ka_tsl) (i + (af - cs)) ltac:(rewrite (dwf_len _ _ Hwf); lia))
    as [b Hb].
  rewrite list_lookup_insert_ne by lia. rewrite Hb. cbn [Option.bind Option.ret].
  rewrite aset_A_lookup with (d := b) by (rewrite list_lookup_insert_ne by lia; done).
  cbn [Option.bind Option.ret].
  destruct (Sched_set_A (ka_sched k) ah ab ob (afr - ts) Hsh Hh ltac:(lia)) as (s1 & Hs1 & Habs1 & Hsh1).
  rewrite Hs1. cbn [Option.bind Option.ret].
  destruct (Sched_set_A s1 ah (ab + (afr - ts)) ob ts Hsh1 Hh ltac:(lia)) as (s2 & Hs2 & Habs2 & Hsh2).
  rewrite Hs2. cbn [Option.bind Option.ret].
  destruct b. tsl_cbn.
  eexists. split_and!; [reflexivity | | | done | done].
  - rewrite dabs_set_err, dabs_set_sched, dabs_set_tsl, !dtable_insert, Habs2, Habs1. unfold cap_set.
    rewrite !dcap_abs_nonempty by (cbn; lia). cbn -[id_of dtable_abs sched_set].
    replace (i + af - cs) with (i + (af - cs)) by lia.
    replace (ab + afr - ts) with (ab + (afr - ts)) by lia. rewrite Hob. reflexivity.
  - apply repr_A_set_err, repr_A_set_sched, repr_A_set_tsl; [|apply Hrepr].
    apply dtable_repr_insert; [apply dtable_repr_insert; [apply Hrepr|]|]; cbn; lia.
Qed.

Theorem tsl_revoke_A i :
  op_A k (Tsl_revoke_G ops_A k ob i) (exec_tsl_revoke (dabs k) oa i).
Proof.
  unfold Tsl_revoke_G, Tsl_revoke_once_G, exec_tsl_revoke.
  change (ktsl_tbl (dabs k)) with (dtable_abs k.(ka_tsl)).
  pose proof (tsl_access i) as Hacc.
  destruct (cap_owner_get (dtable_abs k.(ka_tsl)) oa i) as [ci|]; [|rewrite Hacc; denied].
  tsl_open Hacc a Ha Hnz Ho.
  cbn [Option.bind Option.ret ops_A aget aset ks_tsl ks_set_tsl ks_sched ks_set_sched ks_set_err
    tc_set_owner tc_set_cfree tc_set_csize tc_set_hart tc_set_base tc_set_size tc_set_free
    tc_owner tc_cfree tc_csize tc_free tc_hart tc_base n_lit e_lit n_cmpu n_ltu n_add n_sub n2e].
  rewrite Ha. cbn [Option.bind Option.ret].
  destruct (decide (ta_cfree a < ta_csize a)) as [Hlt|Hge]; cycle 1.
  { rewrite bool_decide_eq_false_2 by done. cbn -[id_of]. rewrite decide_False by done. denied. }
  destruct (lookup_lt_is_Some_2 k.(ka_tsl) (i + ta_cfree a) ltac:(rewrite (dwf_len _ _ Hwf); lia))
    as [b Hb].
  destruct (dwf_child _ _ Hwf _ _ _ Ha Hnz Hlt Hb) as [Hnzb Hsum]. cbn in Hnzb, Hsum.
  destruct (tsl_slot_A _ _ _ Hinv Hb Hnzb) as (Hszb & Hfsb & Hbsb & Hhb).
  destruct a as [ao af acs ah ab asz afr], b as [bo bf bcs bh bb bsz bfr]. tsl_cbn.
  rewrite bool_decide_eq_true_2 by done. rewrite add_n_small by small. rewrite Hb.
  cbn [Option.bind Option.ret]. tsl_cbn. rewrite (add_n_small af bf), (add_n_small afr bfr) by small.
  rewrite dtable_get, Hb. cbn [fmap option_fmap option_map].
  rewrite (dcap_abs_nonempty (mk_tsl_A bo bf bcs bh bb bsz bfr)) by (cbn; lia).
  rewrite (aset_A_lookup _ _ (mk_tsl_A ao af acs ah ab asz afr)) by done. cbn [Option.bind Option.ret].
  rewrite list_lookup_insert_ne by lia. rewrite Hb. cbn [Option.bind Option.ret].
  rewrite aset_A_lookup with (d := mk_tsl_A bo bf bcs bh bb bsz bfr)
    by (rewrite list_lookup_insert_ne by lia; done).
  cbn [Option.bind Option.ret]. rewrite lit_0. tsl_cbn.
  destruct (decide (af < acs)); [|lia].
  rewrite sub_n_small by small. replace (acs - (af + bf)) with (acs - af - bf) by lia.
  destruct (decide (bfr = 0)) as [Hf0|Hf0].
  - rewrite bool_decide_eq_false_2 by lia. rewrite decide_False by lia. cbn [Option.bind Option.ret].
    eexists. split_and!; [reflexivity | | | done | done].
    + rewrite dabs_set_sched, dabs_set_err, dabs_set_tsl, !dtable_insert. unfold cap_set.
      rewrite (dcap_abs_empty (mk_tsl_A 0 0 0 0 0 0 0)) by done. rewrite dcap_abs_nonempty by (cbn; lia).
      reflexivity.
    + apply repr_A_set_sched, repr_A_set_err, repr_A_set_tsl; [|apply Hrepr].
      apply dtable_repr_insert; [apply dtable_repr_insert; [apply Hrepr|]|]; cbn; intros; first [lia | done].
  - rewrite bool_decide_eq_true_2 by lia. rewrite decide_True by lia.
    destruct (Sched_set_A (ka_sched k) bh bb 0 0 Hsh Hhb ltac:(lia)) as (s1 & Hs1 & Habs1 & Hsh1).
    rewrite Hs1. cbn [Option.bind Option.ret].
    destruct (Sched_set_A s1 ah ab ao (afr + bfr) Hsh1 Hh ltac:(lia)) as (s2 & Hs2 & Habs2 & Hsh2).
    rewrite Hs2. cbn [Option.bind Option.ret].
    eexists. split_and!; [reflexivity | | | done | done].
    + rewrite dabs_set_sched, dabs_set_err, dabs_set_tsl, !dtable_insert, Habs2, Habs1. unfold cap_set.
      rewrite (dcap_abs_empty (mk_tsl_A 0 0 0 0 0 0 0)) by done. rewrite dcap_abs_nonempty by (cbn; lia).
      reflexivity.
    + apply repr_A_set_sched, repr_A_set_err, repr_A_set_tsl; [|apply Hrepr].
      apply dtable_repr_insert; [apply dtable_repr_insert; [apply Hrepr|]|]; cbn; intros; first [lia | done].
Qed.

(** ** Introspection *)

Lemma Tsl_introspect_check_A i j :
  match cap_owner_get (dtable_abs k.(ka_tsl)) oa i with
  | None => Tsl_introspect_check_G ops_A k ob i j = Some err_invalid_access
  | Some ci =>
      if decide (i <= j /\ j < i + ci.(csize))
      then Tsl_introspect_check_G ops_A k ob i j = Some (err_success 0) /\ j < 32
      else Tsl_introspect_check_G ops_A k ob i j = Some err_invalid_access
  end.
Proof.
  unfold Tsl_introspect_check_G. pose proof (tsl_access i) as Hacc.
  destruct (cap_owner_get _ oa i) as [ci|]; [|by rewrite Hacc].
  destruct Hacc as [-> (a & Ha & Hnz & Ho & ->)]. destruct (tsl_small _ _ Ha) as [Hr Hle].
  cbn [Option.bind Option.ret ops_A aget ks_tsl tc_csize negb n_ltu n_cmpu n_add e_lit csize].
  rewrite Ha. cbn [Option.bind Option.ret]. rewrite add_n_small by small. unfold cmp_n.
  case_decide; repeat case_bool_decide; cbn [orb]; first [split; [reflexivity | lia] | reflexivity | lia].
Qed.

(** The packed slot [j], in two words, as [exec_tsl_introspect] packs its
abstraction (zero for an empty slot). *)
Lemma Tsl_introspect_raw0_A j a :
  k.(ka_tsl) !! j = Some a ->
  Tsl_introspect_raw0_G ops_A k j =
    Some (match dcap_abs a with
          | None => Int64.zero
          | Some cj =>
              Int64.or (cap_header_pack
                          (match cj.(cowner) with None => Int64.zero | Some w => nat_to_int64 (S w) end)
                          (nat_to_int64 cj.(cfree)) (nat_to_int64 cj.(csize)))
                       (Int64.shl (nat_to_int64 cj.(cdata).(thart)) (Int64.repr 48))
          end).
Proof.
  intros Ha. unfold Tsl_introspect_raw0_G, cap_header_pack_G.
  cbn [Option.bind Option.ret ops_A aget ks_tsl tc_owner tc_cfree tc_csize tc_hart w_or w_shl w_lit n2w].
  rewrite Ha. cbn [Option.bind Option.ret]. f_equal.
  destruct (decide (ta_cfree a = 0)) as [Hz|Hnz].
  - rewrite dcap_abs_empty by done.
    rewrite (Forall_lookup_1 _ _ _ _ (ra_tsl _ Hrepr) Ha Hz). reflexivity.
  - rewrite dcap_abs_nonempty by done. destruct a as [ao af acs ah ab asz afr].
    cbn -[id_of] in Hnz |- *.
    assert (Ho : n2w_n ao = match id_of ao with None => Int64.zero | Some w => nat_to_int64 (S w) end).
    { unfold id_of. case_decide; [by subst|]. unfold nat_to_int64, n2w_n. do 2 f_equal. lia. }
    rewrite <- Ho. reflexivity.
Qed.

Lemma Tsl_introspect_raw1_A j a :
  k.(ka_tsl) !! j = Some a ->
  Tsl_introspect_raw1_G ops_A k j =
    Some (match dcap_abs a with
          | None => Int64.zero
          | Some cj =>
              Int64.or (Int64.or (nat_to_int64 cj.(cdata).(tbase))
                                 (Int64.shl (nat_to_int64 cj.(cdata).(tfree)) (Int64.repr 16)))
                       (Int64.shl (nat_to_int64 cj.(cdata).(tsize)) (Int64.repr 32))
          end).
Proof.
  intros Ha. unfold Tsl_introspect_raw1_G.
  cbn [Option.bind Option.ret ops_A aget ks_tsl tc_base tc_free tc_size w_or w_shl w_lit n2w].
  rewrite Ha. cbn [Option.bind Option.ret]. f_equal.
  destruct (decide (ta_cfree a = 0)) as [Hz|Hnz].
  - rewrite dcap_abs_empty by done.
    rewrite (Forall_lookup_1 _ _ _ _ (ra_tsl _ Hrepr) Ha Hz). reflexivity.
  - rewrite dcap_abs_nonempty by done. reflexivity.
Qed.

End Tsl.
