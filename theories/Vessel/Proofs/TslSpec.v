From stdpp Require Import prelude propset.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Intop.
From S3K.ExecSem Require Import util config cap sched kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Abs.
From S3K.Vessel.Lib Require Import WordRel FsTactics.
From S3K.Verif Require Import KernelInv Config.
From S3K.Vessel.Proofs Require Import Ops Vessel Abs KernelAbs CapSpec SchedSpec FsS3K.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Functional step: time slice capabilities

The vessels of the [Sched_set] helper and of the [Tsl] module at the decoded
instance, against the specification on [dabs], as in [SchedSpec.v] and
[TslSpec.v]. *)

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

(** Small numbers: everything about a slot is bounded by the table. *)
Lemma tsl_small i a : k.(ka_tsl) !! i = Some a -> i + ta_csize a <= 32 /\ ta_cfree a <= ta_csize a.
Proof.
  intros Ha. pose proof (dwf_range _ _ Hwf _ _ Ha) as H1. pose proof (dwf_free_le _ _ Hwf _ _ Ha) as H2.
  rewrite (dwf_len _ _ Hwf) in H1. cbn in *. lia.
Qed.

Local Ltac small := rewrite ?modulus64 in *; lia.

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

(** ** The operations, by [fs_run]

The access case, the facts of time slice slots and of the schedule, and the
calls of [Sched_set], for [fs_run]. *)
Ltac fs_tsl_case ::=
  match goal with
  | Hk : kinv_A ?k, Hob : id_of ?ob = Some ?oa |- context [cap_owner_get (dtable_abs (ka_tsl ?k)) ?oa ?i] =>
      let Hacc := fresh "Hacc" in
      pose proof (tsl_access k ob oa Hk Hob i) as Hacc;
      destruct (cap_owner_get (dtable_abs (ka_tsl k)) oa i);
      [ let a := fresh "a" in let Ha := fresh "Ha" in let Hnz := fresh "Hnz" in let Ho := fresh "Ho" in
        destruct Hacc as [? (a & Ha & Hnz & Ho & ->)]
      | ]
  end.

Ltac fs_tsl_facts ::=
  match goal with
  | Hk : kinv_A ?k |- _ =>
      lazymatch goal with _ : dsched_shape k.(ka_sched) |- _ => fail | _ => idtac end;
      pose proof (kinv_dsched_shape _ Hk)
  | Hk : kinv_A ?k, H : ?k.(ka_tsl) !! ?i = Some ?a |- _ =>
      lazymatch goal with _ : i + ta_csize a <= 32 |- _ => fail | _ => idtac end;
      destruct (tsl_small _ Hk _ _ H) as [? ?]
  | Hk : kinv_A ?k, H : ?k.(ka_tsl) !! ?i = Some ?a, Hnz : ta_cfree ?a <> 0 |- _ =>
      lazymatch goal with _ : ta_base a + ta_size a <= _ |- _ => fail | _ => idtac end;
      destruct (tsl_slot_A _ _ _ Hk H Hnz) as (? & ? & ? & ?)
  end.

Ltac fs_tsl_calls ::=
  match goal with
  | |- context [Sched_set_G ops_A ?s ?h ?b ?pid ?len] =>
      let s' := fresh "s" in let E := fresh "E" in let A := fresh "A" in let Sh := fresh "Sh" in
      destruct (Sched_set_A s h b pid len ltac:(eassumption) ltac:(fs_solve) ltac:(fs_solve))
        as (s' & E & A & Sh); rewrite E
  end.

Section Ops.

Context (k : kstate_A) (ob oa : nat).
Hypothesis Hinv : kinv_A k.
Hypothesis Hob : id_of ob = Some oa.

Theorem tsl_delete_A i :
  op_A k (Tsl_delete_G ops_A k ob i) (Some (exec_tsl_delete (dabs k) oa i)).
Proof. unfold Tsl_delete_G, exec_tsl_delete. fs_run. Qed.

Theorem tsl_transfer_A i tb ta :
  id_of tb = Some ta ->
  op_A k (Tsl_transfer_G ops_A k ob i tb) (Some (exec_tsl_transfer (dabs k) oa i ta)).
Proof. intros Htb. unfold Tsl_transfer_G, exec_tsl_transfer. fs_run. Qed.

(** The child takes the last [size] free slots of its parent. *)
Theorem tsl_derive_A i cs ts :
  op_A k (Tsl_derive_G ops_A k ob i cs ts) (exec_tsl_derive (dabs k) oa i cs ts).
Proof. unfold Tsl_derive_G, Tsl_not_derivable_G, exec_tsl_derive. fs_run. Qed.

Theorem tsl_revoke_A i :
  op_A k (Tsl_revoke_G ops_A k ob i) (exec_tsl_revoke (dabs k) oa i).
Proof. unfold Tsl_revoke_G, Tsl_revoke_once_G, exec_tsl_revoke. fs_run. Qed.

End Ops.
