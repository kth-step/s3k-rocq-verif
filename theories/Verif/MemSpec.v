From stdpp Require Import prelude gmap.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util config cap proc kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Wp Arith WpTactics Abs AbsTactics.
From S3K.Verif Require Import Bits CapAbs CapTactics CapSpec ProcAbs MemAbs KernelAbs KernelInv
  KernelTactics ProcSpec.

Import IntopNotations.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Specifications of the memory helpers *)

(** [Mem_clear_slot] clears the PMP entry of a memory capability with owner
[owner] and slot [slot], if both are present ([ptable_pmp_try_clear]). The
owner, if any, is a process, and the slot is a PMP entry or none. *)
Lemma Mem_clear_slot_spec kb owner slot :
  procs_wf kb.(types_kstate_procs) ->
  Z.to_nat (Int.unsigned slot) <= PMP_CNT ->
  (forall p r, pid_abs owner = Some p -> pmp_slot_abs slot = Some r -> p < PROC_CNT) ->
  wp (Mem_clear_slot kb owner slot) (fun kb' => exists procs',
    kb' = kb <| types_kstate_procs := procs' |> /\
    ptable_pmp_try_clear (pid_abs owner) (pmp_slot_abs slot) (array_abs proc_abs kb.(types_kstate_procs)) =
      Some (array_abs proc_abs procs') /\
    procs_wf procs').
Proof.
  intros Hw Hslot Hown. unfold Mem_clear_slot, Types_invalid_pid.
  unfold Int64.cmpu, Int.cmpu. rewrite eq_dec_bool.
  destruct (decide (owner = Int64.repr 0)) as [->|Hno].
  - (* no owner *)
    rewrite bool_decide_eq_true_2 by done. cbn. apply wp_ret.
    exists kb.(types_kstate_procs). by rewrite kstate_set_procs_eta.
  - rewrite bool_decide_eq_false_2 by done. cbn.
    destruct (Int.eq slot (Int.repr 0)) eqn:Hs.
    + (* no slot *)
      apply Int.same_if_eq in Hs. subst slot. cbn. apply wp_ret.
      exists kb.(types_kstate_procs). rewrite kstate_set_procs_eta.
      destruct (pid_abs owner); done.
    + (* the PMP entry of the slot *)
      cbn. assert (Hs' : slot <> Int.zero) by (intros ->; done).
      destruct (pid_abs owner) as [p|] eqn:Hp; [|by apply id_abs_None in Hp].
      destruct (pmp_slot_abs slot) as [r|] eqn:Hr.
      2: { exfalso. unfold pmp_slot_abs in Hr. case_decide as Hn; [|done].
           destruct Hn as [Hn|Hn]; [|lia]. apply Hs'.
           pose proof (Int.unsigned_range slot).
           rewrite <- (Int.repr_unsigned slot). change Int.zero with (Int.repr 0). f_equal. lia. }
      destruct (pmp_slot_abs_index _ _ Hr) as [_ Hidx].
      pose proof (pmpreg_t2num_bound r).
      eapply wp_mono.
      { apply (Proc_pmp_clear_spec kb owner p Hw Hp (Hown p r eq_refl eq_refl)).
        rewrite Hidx. unfold PMP_CNT. lia. }
      intros kb' (procs' & -> & Hclear & Hw'). rewrite Hidx, num2pmpreg_t_pmpreg_t2num in Hclear.
      exists procs'. done.
Qed.

(** [Mem_valid_access] decides abstract authorization. When it succeeds, it
returns what is known of the slot: its abstraction, its owner, its bounds, and
the facts of [mem_slot_wf]. *)
Lemma Mem_valid_access_spec ks ob o i :
  mem_inv ks.(types_kstate_mem_table) ->
  pid_abs ob = Some o ->
  wp (Mem_valid_access ks ob i) (cap_read_post Config_mem_table_size ks.(types_kstate_mem_table) o i mem_slot_wf).
Proof. unfold Mem_valid_access. apply (@cap_read_spec _ _ mem_repr). Qed.

(** [Mem_clear_slot] on the owner and slot of a capability [v] of a table with
[mem_slots_wf], e.g. the memory table of a state with [kinv]. The owner word
passed may be another word for the same process (the caller). *)
Lemma Mem_clear_slot_cap_spec kb t i v owner :
  procs_wf kb.(types_kstate_procs) ->
  mem_slots_wf t ->
  t !! i = Some v ->
  pid_abs owner = pid_abs v.(types_mem_t_owner) ->
  wp (Mem_clear_slot kb owner v.(types_mem_t_slot)) (fun kb' => exists procs',
    kb' = kb <| types_kstate_procs := procs' |> /\
    ptable_pmp_try_clear (pid_abs v.(types_mem_t_owner)) (pmp_slot_abs v.(types_mem_t_slot))
      (array_abs proc_abs kb.(types_kstate_procs)) = Some (array_abs proc_abs procs') /\
    procs_wf procs').
Proof.
  intros Hw Ht Hv Ho. destruct (Ht i v Hv) as [Hs Hp]. rewrite <- Ho.
  apply Mem_clear_slot_spec; [done | done |]. intros p r Hp' Hr. apply (Hp p r); [congruence | done].
Qed.

(** ** Introspection *)

Lemma Mem_introspect_check_spec ks ob o i j :
  mem_wf ks.(types_kstate_mem_table) ->
  pid_abs ob = Some o ->
  wp (Mem_introspect_check ks ob i j) (fun e =>
    let t := ks.(types_kstate_mem_table) in
    match cap_owner_get (mem_table_abs t) o (w2n i) with
    | None => e = err_invalid_access
    | Some ci =>
        if decide (w2n i <= w2n j /\ w2n j < w2n i + ci.(csize))
        then e = err_success 0 /\ w2n j < length t
        else e = err_invalid_access
    end).
Proof.
  intros Hwf Hob. unfold Mem_introspect_check.
  apply (@cap_introspect_check_spec _ _ mem_repr Config_mem_table_size); [done|].
  unfold Mem_valid_access. by apply (@cap_valid_access_spec _ _ mem_repr).
Qed.

(** The packed entry [j], as [exec_mem_introspect] packs its abstraction (zero
for an empty slot): the header and the permissions, the base and the size. *)
Lemma Mem_introspect_raw_spec ks j v :
  ks.(types_kstate_mem_table) !! w2n j = Some v ->
  cap_repr_wf ks.(types_kstate_mem_table) -> mem_cap_repr_wf v ->
  wp (Mem_introspect_raw ks j) (fun raw =>
    raw = match mem_abs v with
          | None => Int64.zero
          | Some cj =>
              cap_header_pack (match cj.(cowner) with None => Int64.zero | Some w => nat_to_int64 (S w) end)
                (nat_to_int64 cj.(cfree)) (nat_to_int64 cj.(csize)) |₆₄
              (byte_to_int64 (rwx_encode cj.(cdata).(mperm)) <<₆₄ Int64.repr 48)
          end).
Proof.
  intros Hv Hrepr (_ & _ & Hrwx). unfold Mem_introspect_raw. wp_run. idx_norm. simplify_eq.
  destruct (decide (types_mem_t_cfree v = Int64.zero)) as [Hz|Hnz].
  - rewrite cap_abs_empty by done. rewrite (Forall_lookup_1 _ _ _ _ Hrepr Hv Hz). reflexivity.
  - pose proof (cap_abs_nonempty v Hnz) as Hc. rewrite Hc. cbn.
    f_equal; [exact (cap_header_abs v _ Hc)|]. by rewrite perm_encode_abs.
Qed.

Lemma Mem_introspect_base_spec ks j v :
  ks.(types_kstate_mem_table) !! w2n j = Some v ->
  cap_repr_wf ks.(types_kstate_mem_table) ->
  wp (Mem_introspect_base ks j) (fun w =>
    w = match mem_abs v with None => Int64.zero | Some cj => nat_to_int64 cj.(cdata).(mbase) end).
Proof.
  intros Hv Hrepr. unfold Mem_introspect_base. wp_run. idx_norm. simplify_eq.
  destruct (decide (types_mem_t_cfree v = Int64.zero)) as [Hz|Hnz].
  - rewrite cap_abs_empty by done. rewrite (Forall_lookup_1 _ _ _ _ Hrepr Hv Hz). reflexivity.
  - rewrite cap_abs_nonempty by done. cbn. by rewrite nat_to_int64_w2n.
Qed.

Lemma Mem_introspect_size_spec ks j v :
  ks.(types_kstate_mem_table) !! w2n j = Some v ->
  cap_repr_wf ks.(types_kstate_mem_table) ->
  wp (Mem_introspect_size ks j) (fun w =>
    w = match mem_abs v with None => Int64.zero | Some cj => nat_to_int64 cj.(cdata).(msize) end).
Proof.
  intros Hv Hrepr. unfold Mem_introspect_size. wp_run. idx_norm. simplify_eq.
  destruct (decide (types_mem_t_cfree v = Int64.zero)) as [Hz|Hnz].
  - rewrite cap_abs_empty by done. rewrite (Forall_lookup_1 _ _ _ _ Hrepr Hv Hz). reflexivity.
  - rewrite cap_abs_nonempty by done. cbn. by rewrite nat_to_int64_w2n.
Qed.

(** The specifications above are used by [wp_run] on calls of the helpers. *)
Elpi Barocq.spec "Mem_valid_access_spec".
Elpi Barocq.spec "Mem_clear_slot_cap_spec".
Elpi Barocq.spec "Mem_introspect_check_spec".
Elpi Barocq.spec "Mem_introspect_raw_spec".
Elpi Barocq.spec "Mem_introspect_base_spec".
Elpi Barocq.spec "Mem_introspect_size_spec".

(** * Specifications of the memory operations

Each concrete operation refines its abstract counterpart, applied to the
abstraction [kabs] of the concrete state, under the invariant [kinv]
([cap_op_spec]). Clearing
the PMP entry of a capability ([Mem_clear_slot]) needs its owner to be a
process with all its PMP entries ([mem_slots_wf], from the invariant). *)

Local Ltac mem_facts Hinv :=
  kinv_facts Hinv; pose proof (kinv_mem_slots_wf _ Hinv) as ?Hslots;
  pose proof (kinv_mem_inv _ Hinv) as ?Hmem_inv.

(** The check of derive, as the condition of the specification
([Mem_derivable_abs]), from the invariant of the parent. *)
Local Ltac mem_derivable :=
  repeat match goal with
  | H : negb (Mem_derivable _ _ _ _ _) = true |- _ =>
    rewrite Mem_derivable_abs in H by assumption;
    apply negb_true_iff, bool_decide_eq_false_1 in H
  | H : negb (Mem_derivable _ _ _ _ _) = false |- _ =>
    rewrite Mem_derivable_abs in H by assumption;
    apply negb_false_iff, bool_decide_eq_true_1 in H; destruct H as (? & ? & ? & ? & ? & ?)
  end.

(** The abstract side, with the PMP entries cleared as [Mem_clear_slot] did. *)
Local Ltac mem_step :=
  cr_unfold; field_norm; abs_step;
  repeat match goal with
  | H : ptable_pmp_try_clear _ _ _ = Some _ |- context[ptable_pmp_try_clear] => rewrite H
  end.

(** ** Delete and transfer *)

Theorem mem_delete_spec kb oa ob ia ib :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  cap_op_spec kb (Mem_delete kb ob ib) (exec_mem_delete (kabs kb) oa ia).
Proof.
  intros Hinv Hob <-. mem_facts Hinv.
  unfold cap_op_spec, Mem_delete, exec_mem_delete.
  ks_run. all: mem_step; ks_finish.
Qed.

Theorem mem_transfer_spec kb oa ob ia ib ta tb :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  pid_abs tb = Some ta ->
  cap_op_spec kb (Mem_transfer kb ob ib tb) (exec_mem_transfer (kabs kb) oa ia ta).
Proof.
  intros Hinv Hob <- Htb. mem_facts Hinv.
  unfold cap_op_spec, Mem_transfer, exec_mem_transfer.
  ks_run. all: mem_step; ks_finish.
Qed.

(** ** Derive

The child takes the last [csize] free slots of its parent, and is owned by the
owner of its parent, that is, the caller. The permissions are three bits, as
the syscall checks ([Syscall_mem_derive]). *)
Theorem mem_derive_spec kb oa ob ia ib csa csb ba bb sa sb pa pb :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  w2n csb = csa ->
  w2n bb = ba ->
  w2n sb = sa ->
  Int64.and pb (Int64.repr 7) = pb ->
  rwx_decode (int64_to_byte pb) = pa ->
  cap_op_spec kb (Mem_derive kb ob ib csb bb sb pb) (exec_mem_derive (kabs kb) oa ia csa ba sa pa).
Proof.
  intros Hinv Hob <- <- <- <- Hp <-. mem_facts Hinv.
  unfold cap_op_spec, Mem_derive, exec_mem_derive.
  ks_run. all: mem_derivable. all: ks_run.
  all: mem_step.
  (* the child is carved from the end of the parent's free extent *)
  all: rewrite <- ?Nat.add_sub_assoc by wp_side; ks_finish.
Qed.

(** ** Revoke

Proved whole, as for monitors ([mon_revoke_spec]): one run, which also clears
the PMP entry of the child ([Mem_clear_slot_spec]), then the facts of the child
([cap_child_facts]). *)
Theorem mem_revoke_spec kb oa ob ia ib :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  cap_op_spec kb (Mem_revoke kb ob ib) (exec_mem_revoke (kabs kb) oa ia).
Proof.
  intros Hinv Hob <-. mem_facts Hinv.
  unfold cap_op_spec, Mem_revoke, Mem_revoke_once, exec_mem_revoke.
  ks_run. all: idx_norm; lookup_sync; abs_merge; cap_child_facts.
  all: mem_step; abs_decide; ks_finish.
Qed.

(** ** PMP set

The slot argument [reg] is at most the number of PMP entries, as the syscall
checks ([Syscall_mem_set]), and decoded as the specification does
([word2pmpreg_opt_slot]). *)
Theorem mem_pmp_set_spec kb oa ob ia ib reg raw :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  w2n reg <= PMP_CNT ->
  cap_op_spec kb (Mem_pmp_set kb ob ib reg raw)
    (exec_mem_pmp_set (kabs kb) oa ia (pmp_slot_abs (U32.of_u64 reg)) (pmpconf_unpack raw)).
Proof.
  intros Hinv Hob <- Hreg. mem_facts Hinv.
  unfold cap_op_spec, Mem_pmp_set, exec_mem_pmp_set.
  wp_apply (Mem_valid_access_spec _ _ _ ib Hmem_inv Hob); abs_sync.
  2: { ks_run. ks_finish. }
  cbn [negb]. destruct (Int64.eq reg (Int64.repr 0)) eqn:Hr0.
  - (* [reg = 0]: clear the slot, as delete does *)
    apply Int64.same_if_eq in Hr0. subst reg.
    change (pmp_slot_abs (U32.of_u64 (Int64.repr 0))) with (@None pmpreg_t). cbv iota.
    ks_run. mem_step; ks_finish.
  - (* [reg > 0]: set the PMP entry [reg - 1] of the caller *)
    assert (Hr : 0 < w2n reg).
    { destruct (decide (w2n reg = 0)) as [E|]; [|lia]. exfalso.
      assert (reg = Int64.repr 0) as ->; [|done].
      unfold w2n in E. rewrite <- (Int64.repr_unsigned reg). f_equal.
      pose proof (Int64.unsigned_range reg). lia. }
    assert (Hsub : w2n (Int64.sub reg (Int64.repr 1)) = w2n reg - 1).
    { rewrite w2n_sub, w2n_repr_1; [done|]. unfold w2n in Hr.
      rewrite Int64.unsigned_repr by rep_lia. lia. }
    rewrite pmp_slot_abs_of_u64 by lia. cbv iota.
    match goal with H : cap_owner_get _ _ _ = Some _ |- _ =>
      destruct (kinv_mem_owner_proc _ _ _ _ Hinv H) as (pr & Hpr & Hlen) end.
    cbn [cdata mslot mbase msize mperm cowner].
    wp_step. wp_step.
    (* the capability has no PMP entry yet *)
    rewrite (pmp_slot_abs_cmpu _ ltac:(eassumption)).
    destruct (pmp_slot_abs (types_mem_t_slot x)) as [s|] eqn:Hs; cbn [is_Some bool_decide].
    { rewrite bool_decide_eq_true_2 by (eexists; done). ks_run. ks_finish. }
    rewrite bool_decide_eq_false_2 by (intros [? ?]; done).
    (* the entry of the caller is free *)
    wp_step.
    assert (Hoa : oa < PROC_CNT).
    { apply lookup_lt_Some in Hpr. by rewrite (repr_wf_nprocs _ Hrepr) in Hpr. }
    assert (Hs1 : w2n (Int64.sub reg (Int64.repr 1)) < PMP_CNT) by (rewrite Hsub; unfold PMP_CNT in *; lia).
    wp_apply (Proc_pmp_is_set_spec kb ob oa Hprocs Hob Hoa _ Hs1).
    all: rewrite Hsub in *; proc_known Hpr; abs_rw.
    all: rewrite pmpreg_t2num_num2pmpreg_t, proc_abs_ppmp, pmp_abs_length, Hlen, decide_False by lia.
    { match goal with H : is_Some _ |- _ => destruct H as [e ->] end. ks_run. ks_finish. }
    cbv iota.
    (* the configuration fits in the capability *)
    wp_step. wp_step. wp_step.
    all: rewrite pmp_decode_unpack; cbv iota beta;
      rewrite (Mem_valid_pmpconf_abs _ _ ltac:(eassumption) ltac:(eassumption)) in Hcond;
      cbv zeta in Hcond.
    { apply negb_true_iff, bool_decide_eq_false_1 in Hcond. rewrite decide_False by done.
      ks_run. ks_finish. }
    apply negb_false_iff, bool_decide_eq_true_1 in Hcond. rewrite decide_True by done.
    (* the update *)
    eapply wp_bind, wp_mono.
    { apply (Proc_pmp_set_spec kb ob oa Hprocs Hob Hoa _ _ _ (pmpconf_unpack raw) ltac:(by rewrite Hsub)
               (pmpconf_byte_abs raw) (pmpconf_addr_abs raw) (pmpconf_unpack_repr_wf raw)). }
    intros kb' (procs' & -> & Hupd & Hw'). rewrite Hsub in Hupd. abs_rw.
    ks_run. mem_step.
    split; [apply some_pair_eq; [kabs_eq | err_eq] |].
    split; [|ctl_finish].
    apply repr_wf_set_errcode.
    apply repr_wf_set_mem_table; [repr_table repr_slot_zero | repr_table repr_mem_slot |].
    apply repr_wf_set_procs; [exact Hw' | exact Hrepr].
Qed.
