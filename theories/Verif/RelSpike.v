From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util config cap proc kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Import Wp Arith WpTactics Abs CapAbs CapTactics ProcAbs MemAbs
  KernelAbs KernelInv Refine ProcSpec MonSpec MemSpec SyscallRefine.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Spike: stepping both sides together (REFACTOR.md, step 0)

One specification per helper, on [kabs], with no process record among its
arguments; the abstract side is rewritten after every step. *)

(** ** The processes of a state with the representation invariant *)

Lemma repr_proc kb p :
  repr_wf kb -> p < PROC_CNT ->
  exists pr, kb.(types_kstate_procs) !! p = Some pr /\ length pr.(types_proc_t_regs) = REG_CNT.
Proof.
  intros Hr Hp.
  destruct (lookup_lt_is_Some_2 kb.(types_kstate_procs) p) as [pr Hpr].
  { by rewrite (repr_wf_nprocs _ Hr). }
  exists pr. split; [done | exact (repr_wf_regs _ Hr _ _ Hpr)].
Qed.

Lemma repr_kptable_length kb : repr_wf kb -> length (kptable (kabs kb)) = PROC_CNT.
Proof. intros Hr. rewrite kabs_kptable, array_abs_length. apply (repr_wf_nprocs _ Hr). Qed.

(** ** Helpers: one specification each *)

(** Authorization returns everything known about the capability (D3). *)
Lemma Mon_valid_access_rel kb ob o i :
  kinv kb -> pid_abs ob = Some o ->
  wp (Mon_valid_access kb ob i) (fun b =>
    if b then
      exists v c, kb.(types_kstate_mon_table) !! w2n i = Some v /\ mon_abs v = Some c /\
                  cap_owner_get (kmon_tbl (kabs kb)) o (w2n i) = Some c /\
                  pid_abs v.(types_mon_t_pid) = Some c.(cdata).(mpid) /\
                  c.(cdata).(mpid) < PROC_CNT
    else cap_owner_get (kmon_tbl (kabs kb)) o (w2n i) = None).
Proof.
  intros Hinv Hob. rewrite kabs_kmon_tbl.
  eapply wp_mono; [apply (Mon_valid_access_spec _ _ _ i (kinv_mon_wf _ Hinv) Hob)|].
  intros [|] H; [|exact H]. destruct H as (v & c & Hv & Hc & Ho).
  destruct (mon_target _ _ _ _ Hinv Hv Hc) as (Ht & pr & Hpr & _).
  exists v, c. split_and!; try done.
  apply lookup_lt_Some in Hpr. rewrite (repr_wf_nprocs _ (proj1 Hinv)) in Hpr. exact Hpr.
Qed.

Lemma Mem_valid_access_rel kb ob o i :
  kinv kb -> pid_abs ob = Some o ->
  wp (Mem_valid_access kb ob i) (fun b =>
    if b then
      exists v c, kb.(types_kstate_mem_table) !! w2n i = Some v /\ mem_abs v = Some c /\
                  cap_owner_get (kmem_tbl (kabs kb)) o (w2n i) = Some c /\
                  pid_abs ob = c.(cowner)
    else cap_owner_get (kmem_tbl (kabs kb)) o (w2n i) = None).
Proof.
  intros Hinv Hob. rewrite kabs_kmem_tbl.
  eapply wp_mono; [apply (Mem_valid_access_spec _ _ _ i (kinv_mem_wf _ Hinv) Hob)|].
  intros [|] H; [|exact H]. destruct H as (v & c & Hv & Hc & Ho).
  exists v, c. split_and!; try done. rewrite Hob. symmetry. exact (cap_owner_get_owner _ _ _ _ Ho).
Qed.

Lemma Proc_suspend_set_rel kb pid p b :
  repr_wf kb -> pid_abs pid = Some p -> p < PROC_CNT ->
  wp (Proc_suspend_set kb pid b) (fun kb' => exists procs',
    kb' = kb <| types_kstate_procs := procs' |> /\
    ptable_suspend_upd p b (kptable (kabs kb)) = Some (array_abs proc_abs procs') /\
    repr_wf kb').
Proof.
  intros Hr Hp Hlt. destruct (repr_proc _ _ Hr Hlt) as (pr & Hpr & _).
  eapply wp_mono; [apply (Proc_suspend_set_spec kb pid p pr Hp Hpr b)|]. intros kb' ->.
  eexists. split; [reflexivity|]. split.
  - rewrite kabs_kptable. exact (ptable_suspend_upd_abs _ _ _ Hpr b).
  - apply (repr_wf_set_proc_same_pmp _ _ pr); done.
Qed.

Lemma Proc_acquire_rel kb pid p :
  repr_wf kb -> pid_abs pid = Some p -> p < PROC_CNT ->
  wp (Proc_acquire kb pid) (fun kb' => exists procs',
    kb' = kb <| types_kstate_procs := procs' |> /\
    ptable_busy_upd p true (kptable (kabs kb)) = Some (array_abs proc_abs procs') /\
    repr_wf kb').
Proof.
  intros Hr Hp Hlt. destruct (repr_proc _ _ Hr Hlt) as (pr & Hpr & _).
  eapply wp_mono; [apply (Proc_acquire_spec kb pid p pr Hp Hpr)|]. intros kb' ->.
  eexists. split; [reflexivity|]. split.
  - rewrite kabs_kptable. exact (ptable_busy_upd_true_abs _ _ _ Hpr).
  - apply (repr_wf_set_proc_same_pmp _ _ pr); done.
Qed.

Lemma Proc_can_acquire_rel kb pid p :
  repr_wf kb -> pid_abs pid = Some p -> p < PROC_CNT ->
  wp (Proc_can_acquire kb pid) (fun b => exists proc,
    ptable_get p (kptable (kabs kb)) = Some proc /\
    if b then (proc_busy_get proc || proc_suspend_get proc)%bool = false
    else (proc_busy_get proc || proc_suspend_get proc)%bool = true).
Proof.
  intros Hr Hp Hlt. destruct (repr_proc _ _ Hr Hlt) as (pr & Hpr & _).
  eapply wp_mono; [apply (Proc_can_acquire_spec kb pid p pr Hp Hpr)|]. intros b Hb.
  exists (proc_abs pr). split.
  - rewrite kabs_kptable. exact (ptable_get_abs _ _ _ Hpr).
  - destruct (_ || _)%bool, b; done.
Qed.

Lemma Mem_clear_slot_rel kb i v c owner :
  kinv kb ->
  kb.(types_kstate_mem_table) !! i = Some v -> mem_abs v = Some c ->
  pid_abs owner = c.(cowner) ->
  wp (Mem_clear_slot kb owner v.(types_mem_t_slot)) (fun kb' => exists procs',
    kb' = kb <| types_kstate_procs := procs' |> /\
    ptable_pmp_try_clear c.(cowner) c.(cdata).(mslot) (kptable (kabs kb)) =
      Some (array_abs proc_abs procs') /\
    repr_wf kb').
Proof.
  intros Hinv Hv Hc Ho.
  destruct (cap_abs_Some _ _ Hc) as [_ ->]. cbn [cowner cdata mslot] in *.
  eapply wp_mono; [apply (Mem_clear_slot_cap_spec kb _ i v owner (kinv_mem_slots_wf _ Hinv) Hv Ho)|].
  intros kb' (procs' & -> & Hclear & Hrepr).
  exists procs'. split; [reflexivity|]. split; [exact Hclear | exact (Hrepr (proj1 Hinv))].
Qed.

(** ** The tactic *)

(** The specifications of the spike take precedence over the database. As the
database does, the specification is chosen by the head constant of the
computation: trying each with [eapply] unfolds definitions before failing. *)
Ltac rel_spec :=
  lazymatch goal with
  | |- wp (Mon_valid_access _ _ _) _ => wp_use_spec Mon_valid_access_rel
  | |- wp (Mem_valid_access _ _ _) _ => wp_use_spec Mem_valid_access_rel
  | |- wp (Proc_suspend_set _ _ _) _ => wp_use_spec Proc_suspend_set_rel
  | |- wp (Proc_acquire _ _) _ => wp_use_spec Proc_acquire_rel
  | |- wp (Proc_can_acquire _ _) _ => wp_use_spec Proc_can_acquire_rel
  | |- wp (Mem_clear_slot _ _ _) _ => wp_use_spec Mem_clear_slot_rel
  end.

(** Rewrite the abstract side with what the last step established. *)
Ltac rel_sync :=
  repeat match goal with
  | H : ?a = Some _ |- context[?a] => progress (rewrite H)
  | H : ?a = None |- context[?a] => progress (rewrite H)
  | H : ?a = true |- context[?a] => progress (rewrite H)
  | H : ?a = false |- context[?a] => progress (rewrite H)
  end;
  cbv iota;
  repeat match goal with
  | Hr : repr_wf ?k |- context[length (kptable (kabs ?k))] => rewrite (repr_kptable_length _ Hr)
  | H : ?P |- context[decide ?P] => rewrite (decide_True (P:=P)) by exact H
  end;
  cbn [negb]; cbv iota.

Ltac rel_run :=
  repeat (lazymatch goal with |- wp _ _ => first [rel_spec | wp_step]; rel_sync end).

Ltac rel_intro Hinv :=
  pose proof (proj1 Hinv) as ?Hrepr.

(** ** Proofs *)

Ltac rel_finish := ks_finish.

Theorem mon_delete_rel kb oa ob ib :
  kinv kb -> pid_abs ob = Some oa ->
  refines kb (Mon_delete kb ob ib) (Some (exec_mon_delete (kabs kb) oa (w2n ib))).
Proof.
  intros Hinv Hob. rel_intro Hinv.
  unfold refines, Mon_delete, exec_mon_delete.
  rel_run. all: rel_finish.
Qed.

Theorem mon_suspend_rel kb oa ob ib b :
  kinv kb -> pid_abs ob = Some oa ->
  refines kb (Mon_suspend kb ob ib b) (exec_mon_suspend (kabs kb) oa (w2n ib) b).
Proof.
  intros Hinv Hob. rel_intro Hinv.
  unfold refines, Mon_suspend, exec_mon_suspend.
  rel_run. all: rel_finish.
Qed.

Theorem mem_delete_rel kb oa ob ib :
  kinv kb -> pid_abs ob = Some oa ->
  refines kb (Mem_delete kb ob ib) (exec_mem_delete (kabs kb) oa (w2n ib)).
Proof.
  intros Hinv Hob. rel_intro Hinv.
  unfold refines, Mem_delete, exec_mem_delete.
  rel_run. all: rel_finish.
Qed.

Theorem syscall_mon_yield_rel kb ob p pr i :
  kinv kb -> pid_abs ob = Some p ->
  kb.(types_kstate_active_pid) = ob -> kb.(types_kstate_reload) = false ->
  kb.(types_kstate_procs) !! p = Some pr ->
  proc_busy_get (proc_abs pr) = true ->
  sys_refines ob p (Mon_yield kb ob i) (exec_syscall_mon_yield (kabs kb) p i).
Proof.
  intros Hinv Hob Hact Hrel Hpr Hbusy. rel_intro Hinv.
  unfold sys_refines, Mon_yield, exec_syscall_mon_yield. change int64_to_nat with w2n. cbv zeta.
  rel_run.
  2,3: split; [rewrite (sys_finish_same _ _ Hob _ false) by done; reflexivity | repr_finish].
  (* the caller is busy, so it is not the process yielded to *)
  assert (Hne : types_mon_t_pid x <> ob).
  { intros E. rewrite E, Hob in Hpost3. injection Hpost3 as Hm. rewrite <- Hm in Hpost5.
    rewrite kabs_kptable, (ptable_get_abs _ _ _ Hpr) in Hpost5. injection Hpost5 as <-.
    rewrite Hbusy in Hpost4. done. }
  split; [|repr_finish].
  unfold sys_finish, exec_release. barocq_simpl "records" goal.
  rewrite Int64.eq_false by exact Hne. rewrite Hpost3.
  barocq_simpl "abs" goal. barocq_simpl "records" goal.
  destruct (ptable_busy_upd p false _); reflexivity.
Qed.
