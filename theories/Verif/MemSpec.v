From stdpp Require Import prelude gmap.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util config cap proc kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Wp WordZify WpTactics Abs AbsTactics.
From S3K.Verif Require Import Bits CapAbs CapTactics CapSpec ProcAbs MemAbs KernelAbs KernelInv
  KernelTactics ProcSpec.

Import IntopNotations.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Specifications of the memory helpers *)

(** [Mem_clear_slot] clears the PMP entry of a memory capability with owner
[owner] and slot [slot], if both are present ([ptable_pmp_try_clear]). The
owner is none or a process (the word is at most [PROC_CNT]), and the slot is a
PMP entry or none. *)
Lemma Mem_clear_slot_spec kb owner slot :
  procs_wf kb.(types_kstate_procs) ->
  Z.to_nat (Int.unsigned slot) <= PMP_CNT ->
  w2n owner <= PROC_CNT ->
  wp (Mem_clear_slot kb owner slot) (fun kb' => exists procs',
    kb' = kb <| types_kstate_procs := procs' |> /\
    ptable_pmp_try_clear (pid_abs owner) (pmp_slot_abs slot) (array_abs proc_abs kb.(types_kstate_procs)) =
      Some (array_abs proc_abs procs') /\
    procs_wf procs').
Proof.
  intros Hw Hslot Hown. unfold Mem_clear_slot, Types_invalid_pid.
  wp_run.
  all: eexists; split_and!; [first [reflexivity | symmetry; apply kstate_set_procs_eta] | | eassumption].
  - (* the entry of the slot of the owner *)
    rewrite id_abs_nonzero by word_lia. barocq_simpl "cond" erewrite. cbn [ptable_pmp_try_clear].
    eassumption.
  - (* no owner, or no slot *)
    destruct (decide (owner = Int64.zero)) as [->|Ho]; [done|].
    rewrite id_abs_nonzero by done. barocq_simpl "cond" erewrite. done.
Qed.

(** [Mem_valid_access] decides abstract authorization. When it succeeds, it
returns the slot, and what the check establishes: its owner, and that it is not
empty ([cap_read_post]). Its bounds, its abstraction and the facts of [mem_slot_wf] come with its
lookup. *)
Lemma Mem_valid_access_spec ks ob o i :
  mem_inv ks.(types_kstate_mem_table) ->
  pid_abs ob = Some o ->
  wp (Mem_valid_access ks ob i) (cap_read_post ks.(types_kstate_mem_table) o i).
Proof. intros Hi. unfold Mem_valid_access. apply (@cap_read_spec _ _ mem_repr), (ctable_inv_wf _ _ _ Hi). Qed.

(** [Mem_clear_slot] on the owner and slot of a capability [v] of a table with
[mem_wf] and [mem_slots_wf], e.g. the memory table of a state with [kinv]. The
owner word passed may be another word for the same process (the caller). *)
Lemma Mem_clear_slot_cap_spec kb t i v owner :
  procs_wf kb.(types_kstate_procs) ->
  mem_wf t ->
  mem_slots_wf t ->
  t !! i = Some v ->
  pid_abs owner = pid_abs v.(types_mem_t_owner) ->
  wp (Mem_clear_slot kb owner v.(types_mem_t_slot)) (fun kb' => exists procs',
    kb' = kb <| types_kstate_procs := procs' |> /\
    ptable_pmp_try_clear (pid_abs v.(types_mem_t_owner)) (pmp_slot_abs v.(types_mem_t_slot))
      (array_abs proc_abs kb.(types_kstate_procs)) = Some (array_abs proc_abs procs') /\
    procs_wf procs').
Proof.
  intros Hw Hwf Ht Hv Ho. rewrite <- Ho.
  apply Mem_clear_slot_spec; [done | exact (Ht i v Hv) |].
  (* the owner is none, or a process ([cap_wf_owner]) *)
  destruct (decide (owner = Int64.zero)) as [->|Hnz]; [word_lia|].
  pose proof (id_abs_nonzero _ Hnz) as E. rewrite Ho in E.
  pose proof (cap_wf_owner _ _ Hwf _ _ _ Hv E). word_lia.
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
    barocq_simpl "pure" erewrite. f_equal. by rewrite perm_encode_abs.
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
  pose proof (kinv_mem_inv _ Hinv) as ?Hmem_inv;
  pose proof (ctable_inv_wf _ _ _ (kinv_mem_inv _ Hinv)) as ?Hmem_wf.

(** The abstract side, with the PMP entries cleared as [Mem_clear_slot] did.
The slots of the specification are decoded first ("cond", e.g.
[pmp_slot_abs_of_u64]), so that the results of the run rewrite them. *)
Local Ltac mem_step :=
  cr_unfold; field_norm; barocq_simpl "cond" erewrite; abs_step;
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
  ks_run.
  all: mem_step.
  (* the child is carved from the end of the parent's free extent *)
  all: rewrite <- ?Nat.add_sub_assoc by wp_bound; ks_finish.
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
  ks_run. all: mem_step; ks_finish.
Qed.
