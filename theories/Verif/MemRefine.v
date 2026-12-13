From stdpp Require Import prelude gmap.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util config cap proc kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Import Wp Arith WpTactics Abs CapAbs CapTactics ProcAbs MemAbs
  KernelAbs KernelInv Refine ProcSpec MemSpec.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Refinement of memory operations

Each concrete operation refines its abstract counterpart, applied to the
abstraction [kabs] of the concrete state, under the invariant [kinv]. Clearing
the PMP entry of a capability ([Mem_clear_slot]) needs its owner to be a
process with all its PMP entries ([mem_slots_wf], from the invariant). *)

Ltac mem_facts Hinv :=
  kinv_facts Hinv; pose proof (kinv_mem_slots_wf _ Hinv) as ?Hslots.

(** Run the concrete code; when a call to [Mem_clear_slot] stops it, record
the facts about the capabilities looked up so far (in particular, that an
authorized one is owned by the caller), and continue. *)
Ltac mem_run Hwf :=
  wp_run; repeat (cap_slot_facts Hwf; abs_owner; cap_repr_simpl; progress wp_run);
  cap_slot_facts Hwf; abs_owner; cap_repr_simpl.

(** The check of derive, as the condition of the specification
([Mem_derivable_abs]), from the invariant of the parent. *)
Ltac mem_derivable :=
  mem_cap_facts;
  repeat match goal with
  | H : negb (Mem_derivable _ _ _ _ _) = true |- _ =>
    rewrite Mem_derivable_abs in H by assumption;
    apply negb_true_iff, bool_decide_eq_false_1 in H
  | H : negb (Mem_derivable _ _ _ _ _) = false |- _ =>
    rewrite Mem_derivable_abs in H by assumption;
    apply negb_false_iff, bool_decide_eq_true_1 in H; destruct H as (? & ? & ? & ? & ? & ?)
  end.

(** The abstract side, with the PMP entries cleared as [Mem_clear_slot] did. *)
Ltac mem_step :=
  cap_fields; abs_step;
  repeat match goal with
  | H : ptable_pmp_try_clear _ _ _ = Some _ |- context[ptable_pmp_try_clear] => rewrite H
  end.

(** ** Delete and transfer *)

Theorem mem_delete_refine kb oa ob ia ib :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  refines kb (Mem_delete kb ob ib) (exec_mem_delete (kabs kb) oa ia).
Proof.
  intros Hinv Hob <-. mem_facts Hinv.
  unfold refines, Mem_delete, exec_mem_delete.
  mem_run Hmem_wf. all: mem_step; ks_finish.
Qed.

Theorem mem_transfer_refine kb oa ob ia ib ta tb :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  pid_abs tb = Some ta ->
  refines kb (Mem_transfer kb ob ib tb) (exec_mem_transfer (kabs kb) oa ia ta).
Proof.
  intros Hinv Hob <- Htb. mem_facts Hinv.
  unfold refines, Mem_transfer, exec_mem_transfer.
  mem_run Hmem_wf. all: mem_step; ks_finish.
Qed.

(** ** Derive

The child takes the last [csize] free slots of its parent, and is owned by the
owner of its parent, that is, the caller. The permissions are three bits, as
the syscall checks ([Syscall_mem_derive]). *)
Theorem mem_derive_refine kb oa ob ia ib csa csb ba bb sa sb pa pb :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  w2n csb = csa ->
  w2n bb = ba ->
  w2n sb = sa ->
  Int64.and pb (Int64.repr 7) = pb ->
  rwx_decode (int64_to_byte pb) = pa ->
  refines kb (Mem_derive kb ob ib csb bb sb pb) (exec_mem_derive (kabs kb) oa ia csa ba sa pa).
Proof.
  intros Hinv Hob <- <- <- <- Hp <-. mem_facts Hinv.
  unfold refines, Mem_derive, exec_mem_derive.
  mem_run Hmem_wf. all: mem_derivable. all: mem_run Hmem_wf.
  all: mem_step.
  (* the child is carved from the end of the parent's free extent *)
  all: rewrite <- ?Nat.add_sub_assoc by wp_side; ks_finish.
Qed.

(** ** Revoke *)

(** The part of [exec_mem_revoke] after authorization, matching the concrete
split into [Mem_valid_access] and [Mem_revoke_once]. *)
Definition exec_mem_revoke_found (ks : kernel_t) (i : nat) (ci : cap_t mem_t)
  : option (kernel_t * int64) :=
  if decide (ci.(cfree) < ci.(csize)) then
    match cap_get ks.(kmem_tbl) (i + ci.(cfree)) with
    | None => None
    | Some None => None
    | Some (Some cj) =>
        let ci' := ci <| (@cfree mem_t) := ci.(cfree) + cj.(cfree) |> in
        let memtbl' := cap_set (cap_set ks.(kmem_tbl) (i, Some ci'))
                         (i + ci.(cfree), None) in
        let rem := ci.(csize) - ci.(cfree) - cj.(cfree) in
        match ptable_pmp_try_clear cj.(cowner) cj.(cdata).(mslot) ks.(kptable) with
        | None => None
        | Some ptbl =>
            Some (ks <| kmem_tbl := memtbl' |> <| kptable := ptbl |>, err_success rem)
        end
    end
  else
    Some (ks, err_success 0).

Lemma exec_mem_revoke_split ks o i :
  exec_mem_revoke ks o i =
  match cap_owner_get ks.(kmem_tbl) o i with
  | None => Some (ks, err_invalid_access)
  | Some ci => exec_mem_revoke_found ks i ci
  end.
Proof. reflexivity. Qed.

Lemma Mem_revoke_once_spec kb ib v c :
  kinv kb ->
  kb.(types_kstate_mem_table) !! w2n ib = Some v ->
  mem_abs v = Some c ->
  refines kb (Mem_revoke_once kb ib) (exec_mem_revoke_found (kabs kb) (w2n ib) c).
Proof.
  intros Hinv Hv Hc. mem_facts Hinv.
  destruct (cap_abs_Some _ _ Hc) as [Hne Hceq].
  cap_repr_simpl.
  unfold refines, Mem_revoke_once, exec_mem_revoke_found. subst c. cbn [cfree csize].
  wp_run. all: idx_norm.
  (* if there is a child to revoke, the most recent one [j = i + cfree] is not
     empty, and the children of [v] fit in its extent *)
  all: try (pose proof (cap_wf_child_nonempty _ _ Hmem_wf _ _ _ Hv Hne ltac:(wp_side) Hv0) as Hne0;
            pose proof (cap_wf_child _ _ Hmem_wf _ _ _ Hv Hne ltac:(wp_side) Hv0 Hne0)).
  all: wp_run.
  all: mem_step.
  all: try (rewrite (@cap_abs_nonempty _ _ mem_repr v0 Hne0); mem_step).
  all: ks_finish.
Qed.

Theorem mem_revoke_refine kb oa ob ia ib :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  refines kb (Mem_revoke kb ob ib) (exec_mem_revoke (kabs kb) oa ia).
Proof.
  intros Hinv Hob <-. mem_facts Hinv.
  unfold refines, Mem_revoke. rewrite exec_mem_revoke_split.
  wp_apply (Mem_valid_access_spec _ _ _ ib Hmem_wf Hob); abs_sync.
  - (* authorized: continue with the callee's specification *)
    eapply Mem_revoke_once_spec; eassumption.
  - (* not authorized *)
    wp_run. ks_finish.
Qed.

(** ** PMP set

The slot argument [reg] is at most the number of PMP entries, as the syscall
checks ([Syscall_mem_set]), and decoded as the specification does
([word2pmpreg_opt_slot]). *)
Theorem mem_pmp_set_refine kb oa ob ia ib reg raw :
  kinv kb ->
  pid_abs ob = Some oa ->
  w2n ib = ia ->
  w2n reg <= PMP_CNT ->
  refines kb (Mem_pmp_set kb ob ib reg raw)
    (exec_mem_pmp_set (kabs kb) oa ia (pmp_slot_abs (U32.of_u64 reg)) (pmpconf_unpack raw)).
Proof.
  intros Hinv Hob <- Hreg. mem_facts Hinv.
  unfold refines, Mem_pmp_set, exec_mem_pmp_set.
  wp_apply (Mem_valid_access_spec _ _ _ ib Hmem_wf Hob); abs_sync.
  2: { wp_run. ks_finish. }
  cbn [negb]. destruct (Int64.eq reg (Int64.repr 0)) eqn:Hr0.
  - (* [reg = 0]: clear the slot, as delete does *)
    apply Int64.same_if_eq in Hr0. subst reg.
    change (pmp_slot_abs (U32.of_u64 (Int64.repr 0))) with (@None pmpreg_t). cbv iota.
    mem_run Hmem_wf. mem_step; ks_finish.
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
    destruct (kinv_mem_owner_proc _ _ _ _ Hinv Hpost) as (pr & Hpr & Hlen).
    destruct (cap_abs_Some _ _ Hpost1) as [Hne Hceq]. subst x0. cap_repr_simpl.
    cbn [cdata mslot mbase msize mperm cowner].
    destruct (Forall_lookup_1 _ _ _ _ (repr_wf_mem_cap _ Hrepr) Hpost0) as (Hlim & Hslot & Hrwx).
    wp_step. wp_step.
    (* the capability has no PMP entry yet *)
    rewrite (pmp_slot_abs_cmpu _ Hslot).
    destruct (pmp_slot_abs (types_mem_t_slot x)) as [s|] eqn:Hs; cbn [is_Some bool_decide].
    { rewrite bool_decide_eq_true_2 by (eexists; done). wp_run. ks_finish. }
    rewrite bool_decide_eq_false_2 by (intros [? ?]; done).
    (* the entry of the caller is free *)
    wp_step.
    rewrite (ptable_get_abs _ _ _ Hpr). cbv iota.
    rewrite pmpreg_t2num_num2pmpreg_t by lia.
    rewrite proc_abs_ppmp, pmp_abs_length, Hlen, decide_False by lia.
    eapply wp_mono;
      [apply (Proc_pmp_is_set_spec kb ob oa pr Hob Hpr); rewrite ?Hsub; unfold PMP_CNT in *; lia |].
    intros b ->.
    unfold proc_pmp_get. rewrite proc_abs_ppmp, pmpreg_t2num_num2pmpreg_t, Hsub by lia.
    destruct (pmp_abs (types_proc_t_pmp pr) !! (w2n reg - 1) ≫= pmpconf_view) as [e|] eqn:He.
    { rewrite bool_decide_eq_true_2 by (eexists; done). wp_run. ks_finish. }
    rewrite bool_decide_eq_false_2 by (intros [? ?]; done).
    (* the configuration fits in the capability *)
    wp_step. wp_step. wp_step.
    all: rewrite pmp_decode_unpack; cbv iota beta;
      rewrite (Mem_valid_pmpconf_abs _ _ Hlim Hrwx) in Hcond; cbv zeta in Hcond.
    { apply negb_true_iff, bool_decide_eq_false_1 in Hcond. rewrite decide_False by done.
      wp_run. ks_finish. }
    apply negb_false_iff, bool_decide_eq_true_1 in Hcond. rewrite decide_True by done.
    (* the update *)
    rewrite (ptable_pmp_upd_some_abs _ _ _ Hpr _ _ (Mem_pmpconf_byte raw) (Mem_pmpconf_addr raw)
               (pmpconf_byte_abs raw) (pmpconf_addr_abs raw))
      by (rewrite ?pmpreg_t2num_num2pmpreg_t; unfold PMP_CNT in *; lia).
    rewrite pmpreg_t2num_num2pmpreg_t by lia. cbv iota.
    eapply wp_bind, wp_mono;
      [apply (Proc_pmp_set_spec kb ob oa pr Hob Hpr); rewrite ?Hsub; unfold PMP_CNT in *; lia |].
    intros kb' ->. rewrite Hsub.
    wp_run. mem_step.
    (* the slot of the capability, on the abstraction *)
    rewrite cap_table_abs_insert,
      (@cap_abs_nonempty _ _ mem_repr (x <| types_mem_t_slot := U32.of_u64 reg |>)) by exact Hne.
    cap_fields_goal. rewrite pmp_slot_abs_of_u64 by lia.
    split; [apply some_pair_eq; [kabs_eq | err_eq] |].
    split; [|ctl_finish].
    (* the representation invariant, with the new PMP entry *)
    apply repr_wf_set_errcode.
    apply repr_wf_set_mem_table; [repr_table repr_slot_zero | repr_table repr_mem_slot |].
    eapply repr_wf_set_pmp; [exact Hpr | | apply pmpconf_unpack_repr_wf | exact Hrepr].
    rewrite pmp_abs_set by (unfold PMP_CNT in *; lia).
    rewrite pmpconf_byte_abs, pmpconf_addr_abs. reflexivity.
Qed.
