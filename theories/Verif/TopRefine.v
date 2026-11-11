From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util config cap proc sched kernel exec preservation.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Import Wp Arith WpTactics Abs CapAbs CapTactics ProcAbs SchedAbs
  KernelAbs KernelInv Refine CapSpec ProcSpec SchedSpec SyscallRefine.

Import IntopNotations.
Local Open Scope option_monad_scope.
(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Top-level refinement theorems

The Barocq syscall handler implements [exec_syscall_handler], and the Barocq
scheduler implements [exec_sched]. See PLAN.md, § Top-level theorems. *)

(** ** Scheduler *)

Lemma w2n_modu a b : w2n b <> 0 -> w2n (Int64.modu a b) = w2n a `mod` w2n b.
Proof.
  intros Hb. unfold w2n in *. pose proof (Int64.unsigned_range a). pose proof (Int64.unsigned_range b).
  unfold Int64.modu. assert (Hb' : (0 < Int64.unsigned b)%Z) by lia.
  pose proof (Z.mod_pos_bound (Int64.unsigned a) (Int64.unsigned b) Hb').
  rewrite Int64.unsigned_repr by (unfold Int64.max_unsigned in *; lia).
  rewrite Z2Nat.inj_mod by lia. reflexivity.
Qed.

Lemma nat_to_int64_add a b : nat_to_int64 (w2n a + w2n b) = Int64.add a b.
Proof.
  unfold nat_to_int64, w2n, Int64.add. f_equal.
  pose proof (Int64.unsigned_range a). pose proof (Int64.unsigned_range b). lia.
Qed.

(** A process in the schedule exists: an entry of non-zero length is justified
by a time slice capability, whose owner is a process. *)
Lemma kinv_sched_proc kb h hs i f p :
  kinv kb -> kb.(types_kstate_sched) !! h = Some hs -> hs !! i = Some f ->
  pid_abs f.(types_frame_t_pid) = Some p -> p < PROC_CNT.
Proof.
  intros [_ (_ & _ & _ & [Hc _] & _ & _ & Hwf)] Hhs Hf Hp.
  rewrite kabs_ksched, kabs_ktsl_tbl in Hwf. rewrite kabs_ktsl_tbl in Hc.
  assert (Hq : sched_abs kb.(types_kstate_sched) !! h = Some (hsched_abs hs))
    by (unfold sched_abs; rewrite array_abs_lookup; by rewrite Hhs).
  destruct (Hwf _ _ Hq) as (_ & _ & Hzero & Hnz).
  assert (Hg : hsched_get (hsched_abs hs) i = Some (Some p, w2n f.(types_frame_t_length))).
  { unfold hsched_get, hsched_abs. rewrite array_abs_lookup. rewrite Hf. cbn.
    unfold frame_abs. by rewrite Hp. }
  destruct (decide (w2n f.(types_frame_t_length) = 0)) as [E|E].
  - specialize (Hzero _ _ _ (conj Hg E)). done.
  - destruct (Hnz _ _ _ (conj Hg E)) as (j & ci & Hci & Hown & _).
    destruct Hc as (_ & Hrange & _). exact (Hrange j p ci (conj Hci Hown)).
Qed.

Theorem sched_refine kb h t :
  kinv kb -> w2n h < HART_CNT ->
  wp (Sched_sched kb h t) (fun kb' => repr_wf kb' /\ exists fin,
    exec_sched (kabs kb) (w2n h) (w2n t) =
      Some (kabs kb', pid_abs kb'.(types_kstate_active_pid), fin) /\
    kb'.(types_kstate_sched_timeout) = nat_to_int64 fin).
Proof.
  intros Hinv Hh. pose proof (proj1 Hinv) as Hrepr. pose proof (repr_wf_procs_wf _ Hrepr) as Hprocs.
  destruct (kinv_hsched _ _ Hinv Hh) as (hs & Hhs & Hlen).
  assert (Hm : w2n Config_max_time_slot <> 0) by done.
  assert (Hidx : w2n (Int64.modu t Config_max_time_slot) = w2n t `mod` TSLOT_CNT).
  { rewrite TSLOT_CNT_def. by apply w2n_modu. }
  assert (Hbound : w2n (Int64.modu t Config_max_time_slot) < length hs).
  { rewrite Hidx, Hlen. apply Nat.mod_upper_bound. rewrite TSLOT_CNT_def. done. }
  destruct (lookup_lt_is_Some_2 _ _ Hbound) as [f Hf].
  assert (Hget : sched_get (ksched (kabs kb)) (w2n h) (w2n t `mod` TSLOT_CNT) =
                 Some (id_abs f.(types_frame_t_pid), w2n f.(types_frame_t_length))).
  { rewrite kabs_ksched, sched_get_abs, Hhs, <- Hidx. cbn. rewrite Hf. reflexivity. }
  unfold Sched_sched, U64.mod, exec_sched. rewrite Hget.
  wp_run.
  { apply w2n_eq_0 in Hcond. rewrite Hcond. split; [repr_finish|]. exists (w2n t + 1).
    split; [reflexivity | symmetry; exact (nat_to_int64_add t (Int64.repr 1))]. }
  destruct (id_abs (types_frame_t_pid f)) as [p|] eqn:Hp.
  2: { apply id_abs_None in Hp. rewrite Hp in Hcond. done. }
  pose proof (kinv_sched_proc _ _ _ _ _ _ Hinv Hhs Hf Hp) as Hlt.
  rewrite kabs_kptable.
  wp_apply (Proc_can_acquire_spec kb _ p Hprocs Hp Hlt).
  all: abs_rw; cbn [negb]; cbv iota.
  - wp_apply (Proc_acquire_spec kb _ p Hprocs Hp Hlt). subst r. abs_rw.
    apply wp_ret. split; [repr_finish|]. exists (w2n t + w2n (types_frame_t_length f)).
    split.
    + barocq_simpl "records" goal. rewrite Hp. f_equal.
    + symmetry. apply nat_to_int64_add.
  - apply wp_ret.
    split; [repr_finish|]. exists (w2n t + w2n (types_frame_t_length f)).
    split; [reflexivity | symmetry; apply nat_to_int64_add].
Qed.

(** ** Syscalls

The glue code [trap.S] releases the caller after the handler, when the next
process differs from the caller (PLAN.md, decision 2). *)

Definition proc_release (kb : Types_kstate) (pid : int64) : option Types_kstate :=
  let* st := Proc_get_state kb pid in
  Proc_set_state kb pid (Int64.and st (Int64.not Proc_proc_STATE_ACQUIRED)).

Definition syscall_step (kb : Types_kstate) : option Types_kstate :=
  let p := kb.(types_kstate_active_pid) in
  let* kb' := Syscall_handler kb in
  if Int64.eq kb'.(types_kstate_active_pid) p then ret kb' else proc_release kb' p.

(** *** The epilogue *)

Lemma U64_of_i64_id (x : int64) : U64.of_i64 x = x.
Proof. apply Int64.repr_signed. Qed.

(** The release by the glue code clears the busy flag of the process. *)
Lemma proc_release_spec kb pid p :
  procs_wf kb.(types_kstate_procs) -> pid_abs pid = Some p -> p < PROC_CNT ->
  wp (proc_release kb pid) (fun kb' => exists procs',
    kb' = kb <| types_kstate_procs := procs' |> /\
    ptable_busy_upd p false (array_abs proc_abs kb.(types_kstate_procs)) =
      Some (array_abs proc_abs procs') /\
    procs_wf procs').
Proof.
  intros Hw Hp Hlt. destruct (procs_wf_proc _ _ Hw Hlt) as (pr & Hpr & _).
  unfold proc_release. wp_apply (Proc_get_state_spec kb pid p pr Hp Hpr). subst.
  eapply wp_mono; [apply (Proc_set_state_spec kb pid p pr Hp Hpr)|]. intros kb' ->.
  eexists. split_and!; [reflexivity | | by apply procs_wf_set_state].
  apply (ptable_upd_abs _ _ pr); [done|].
  rewrite proc_busy_set_false_word, proc_abs_set_types_proc_t_state. done.
Qed.

Elpi Barocq.spec "proc_release_spec".

(** The results of the writes of the epilogue, and of the release, as
explicit updates of the process table. *)
Ltac ptable_explicit :=
  repeat match goal with
  | H : ptable_reg_upd _ _ _ _ = Some _ |- _ =>
    let proc := fresh "proc" in
    destruct (ptable_reg_upd_Some _ _ _ _ _ H) as (proc & ?Hg & ?Hn & ?HT); clear H
  | H : ptable_busy_upd _ _ _ = Some _ |- _ =>
    let proc := fresh "proc" in
    destruct (ptable_busy_upd_Some _ _ _ _ H) as (proc & ?Hg & ?HT); clear H
  end.

Lemma epilogue kb1 ob p a :
  pid_abs ob = Some p -> p < PROC_CNT ->
  a = sys_finish ob p kb1 -> repr_wf kb1 ->
  wp (let* pc := Proc_get_reg kb1 ob Types_Reg_pc in
      let* ks := Proc_set_reg kb1 ob Types_Reg_pc (pc +₆₄ Int64.repr 4) in
      Proc_set_reg ks ob Types_Reg_a0 (U64.of_i64 ks.(types_kstate_errcode)))
    (fun kb2 =>
       wp (if Int64.eq kb2.(types_kstate_active_pid) ob then ret kb2 else proc_release kb2 ob)
          (fun kb' => repr_wf kb' /\
             a = Some (kabs kb', pid_abs kb'.(types_kstate_active_pid), kb'.(types_kstate_reload)))).
Proof.
  intros Hob Hp -> Hr. pose proof (repr_wf_procs_wf _ Hr) as Hw.
  wp_run. all: split; [repr_finish|].
  (* the abstract side, and the writes and the release, as explicit updates of
     the process table *)
  all: unfold sys_finish, exec_release; barocq_simpl "records";
    first [rewrite Hcond, Int64.eq_true | rewrite Int64.eq_false by exact Hcond]; cbv iota.
  all: barocq_simpl "abs" goal; rewrite ?kabs_kptable.
  all: ptable_explicit.
  all: repeat match goal with H : array_abs proc_abs ?t = _ |- _ => rewrite H in *; clear H end.
  all: unfold exec_syscall_retl, ptable_busy_upd, ptable_upd, ptable_get, ptable_set in *.
  all: repeat match goal with
       | H : <[?p := ?a]> _ !! ?p = Some _ |- _ =>
         rewrite list_lookup_insert_eq in H by (rewrite ?length_insert, array_abs_length, (proj1 Hw); lia);
         injection H as <-
       end.
  all: abs_merge; barocq_simpl "records" goal; rewrite ?kabs_kptable; abs_rw.
  all: rewrite ?list_lookup_insert_eq by (rewrite ?length_insert, array_abs_length, (proj1 Hw); lia).
  all: abs_rw.
  (* the process: the same registers, written in another order *)
  all: match goal with H : array_abs proc_abs _ !! _ = Some ?x |- _ => destruct x as [regs pmp st] end.
  all: unfold proc_reg_set, proc_busy_set, proc_reg_get in *; cbn in *.
  all: rewrite ?list_lookup_insert_eq by (rewrite ?length_insert, array_abs_length, (proj1 Hw); lia); cbn.
  all: try rewrite decide_False by (rewrite ?length_insert; lia).
  all: rewrite ?list_insert_insert_eq, ?U64_of_i64_id, (list_insert_insert_ne _ 0 12) by lia; reflexivity.
Qed.

(** *** The dispatch *)

Lemma syscall_of_Z_total z :
  (0 <= z < 28)%Z -> exists c, Syscall_syscall_of_Z z = Some c /\ Syscall_syscall_to_Z c = z.
Proof.
  intros H. assert (Hz : exists n, z = Z.of_nat n /\ n < 28) by (exists (Z.to_nat z); lia).
  destruct Hz as (n & -> & Hn).
  do 28 (destruct n as [|n]; [eexists; split; reflexivity|]). lia.
Qed.

Definition decode_of (c : Syscall_syscall) : systemcall_enum :=
  match c with
  | Syscall_Syscall_pid_get => SYSCALL_PID_GET
  | Syscall_Syscall_yield => SYSCALL_YIELD
  | Syscall_Syscall_sync => SYSCALL_SYNC
  | Syscall_Syscall_mem_introspect => SYSCALL_MEM_INTROSPECT
  | Syscall_Syscall_mem_derive => SYSCALL_MEM_DERIVE
  | Syscall_Syscall_mem_revoke => SYSCALL_MEM_REVOKE
  | Syscall_Syscall_mem_delete => SYSCALL_MEM_DELETE
  | Syscall_Syscall_mem_grant => SYSCALL_MEM_GRANT
  | Syscall_Syscall_tsl_introspect => SYSCALL_TSL_INTROSPECT
  | Syscall_Syscall_tsl_derive => SYSCALL_TSL_DERIVE
  | Syscall_Syscall_tsl_revoke => SYSCALL_TSL_REVOKE
  | Syscall_Syscall_tsl_delete => SYSCALL_TSL_DELETE
  | Syscall_Syscall_tsl_grant => SYSCALL_TSL_GRANT
  | Syscall_Syscall_mon_introspect => SYSCALL_MON_INTROSPECT
  | Syscall_Syscall_mon_derive => SYSCALL_MON_DERIVE
  | Syscall_Syscall_mon_revoke => SYSCALL_MON_REVOKE
  | Syscall_Syscall_mon_delete => SYSCALL_MON_DELETE
  | Syscall_Syscall_mon_grant => SYSCALL_MON_GRANT
  | Syscall_Syscall_mem_set => SYSCALL_MEM_SET
  | Syscall_Syscall_mon_suspend => SYSCALL_MON_SUSPEND
  | Syscall_Syscall_mon_yield => SYSCALL_MON_YIELD
  | Syscall_Syscall_mon_reg_get => SYSCALL_MON_REG_GET
  | Syscall_Syscall_mon_reg_set => SYSCALL_MON_REG_SET
  | Syscall_Syscall_mon_mem_set => SYSCALL_MON_MEM_SET
  | _ => SYSCALL_INVALID
  end.

Lemma decode_spec r c :
  w2n r = Z.to_nat (Syscall_syscall_to_Z c) -> exec_syscall_decode r = decode_of c.
Proof.
  intros H. unfold exec_syscall_decode. change int64_to_nat with w2n. rewrite H. destruct c; reflexivity.
Qed.

Lemma decode_large r : 28 <= w2n r -> exec_syscall_decode r = SYSCALL_INVALID.
Proof.
  intros H. unfold exec_syscall_decode. change int64_to_nat with w2n.
  destruct (w2n r) as [|n]; [lia|].
  do 27 (destruct n as [|n]; [lia|]). reflexivity.
Qed.

Lemma dispatch_refine kb ob p pr r :
  kinv kb -> pid_abs ob = Some p ->
  kb.(types_kstate_active_pid) = ob -> kb.(types_kstate_reload) = false ->
  kb.(types_kstate_procs) !! p = Some pr ->
  length pr.(types_proc_t_regs) = REG_CNT ->
  proc_busy_get (proc_abs pr) = true ->
  pr.(types_proc_t_regs) !! reg_a7 = Some r ->
  ~ (24 <= w2n r < 28) ->
  sys_refines ob p
    (if Int64.cmpu Integers.Cge r (U64.of_Z (Syscall_syscall_to_Z Syscall_Syscall_max))
     then ret (kb <| types_kstate_errcode := Error_invalid_syscall |>)
     else let* b1 := Syscall_syscall_of_Z (U64.to_Z r) in Syscall_dispatch kb ob b1)
    (exec_syscall_handler (kabs kb) p).
Proof.
  intros Hinv Hob Hact Hrel Hpr Hregs Hbusy Ha7 Hext.
  assert (Harg : forall n w, pr.(types_proc_t_regs) !! n = Some w -> proc_reg_get (proc_abs pr) n = w).
  { intros n w H. unfold proc_reg_get. rewrite proc_abs_pregs. by apply list_lookup_total_correct. }
  assert (Hrng : forall x, reg_t2num (reg_abs x) < length pr.(types_proc_t_regs))
    by (intros x; rewrite Hregs; destruct x; compute; lia).
  unfold exec_syscall_handler. rewrite kabs_kptable, (ptable_get_abs _ _ _ Hpr). cbv iota.
  unfold proc_get_args. rewrite decide_False by (rewrite proc_abs_pregs, Hregs; unfold REG_CNT; lia).
  cbv iota. cbn [args_a0 args_a1 args_a2 args_a3 args_a4 args_a7]. rewrite (Harg _ _ Ha7).
  destruct (Int64.cmpu Integers.Cge r (U64.of_Z (Syscall_syscall_to_Z Syscall_Syscall_max))) eqn:Hc;
    rewrite cmpu_ge_nat in Hc; change (w2n (U64.of_Z (Syscall_syscall_to_Z Syscall_Syscall_max))) with 28 in Hc.
  { apply bool_decide_eq_true_1 in Hc. rewrite decode_large by lia.
    eapply syscall_invalid_refine; eassumption. }
  apply bool_decide_eq_false_1 in Hc.
  destruct (syscall_of_Z_total (U64.to_Z r)) as (c & Hof & Hz).
  { unfold U64.to_Z, w2n in *. pose proof (Int64.unsigned_range r). lia. }
  assert (Hw : w2n r = Z.to_nat (Syscall_syscall_to_Z c)) by (rewrite Hz; reflexivity).
  rewrite (decode_spec r c Hw), Hof.
  match goal with |- sys_refines ob p _ ?a => change (sys_refines ob p (Syscall_dispatch kb ob c) a) end.
  unfold sys_refines, Syscall_dispatch.
  pose proof (repr_wf_procs_wf _ (proj1 Hinv)) as Hprocs.
  assert (Hlt : p < PROC_CNT).
  { apply lookup_lt_Some in Hpr. by rewrite (repr_wf_nprocs _ (proj1 Hinv)) in Hpr. }
  do 5 (wp_apply (Proc_get_reg_spec kb ob p Hprocs Hob Hlt); proc_known Hpr;
        match goal with H : ?r = proc_reg_get _ _ |- _ => subst r end).
  destruct c; cbn [decode_of]; cbv iota;
    first [ exfalso; cbn in Hw; lia
          | eapply syscall_pid_get_refine; eassumption
          | eapply syscall_yield_refine; eassumption
          | eapply syscall_sync_refine; eassumption
          | eapply syscall_mem_introspect_refine; eassumption
          | eapply syscall_mem_derive_refine; eassumption
          | eapply syscall_mem_revoke_refine; eassumption
          | eapply syscall_mem_delete_refine; eassumption
          | eapply syscall_mem_grant_refine; eassumption
          | eapply syscall_tsl_introspect_refine; eassumption
          | eapply syscall_tsl_derive_refine; eassumption
          | eapply syscall_tsl_revoke_refine; eassumption
          | eapply syscall_tsl_delete_refine; eassumption
          | eapply syscall_tsl_grant_refine; eassumption
          | eapply syscall_mon_introspect_refine; eassumption
          | eapply syscall_mon_derive_refine; eassumption
          | eapply syscall_mon_revoke_refine; eassumption
          | eapply syscall_mon_delete_refine; eassumption
          | eapply syscall_mon_grant_refine; eassumption
          | eapply syscall_mem_set_refine; eassumption
          | eapply syscall_mon_suspend_refine; eassumption
          | eapply syscall_mon_yield_refine; eassumption
          | eapply syscall_mon_reg_get_refine; eassumption
          | eapply syscall_mon_reg_set_refine; eassumption
          | eapply syscall_mon_mem_set_refine; eassumption ].
Qed.

(** *** The syscall handler

Under the invariant, for a call by a running process [p] that is not one of
the virtual register extensions. *)

Theorem syscall_refine kb p :
  kinv kb ->
  pid_abs kb.(types_kstate_active_pid) = Some p ->
  ptable_busy_get p (kabs kb).(kptable) = Some true ->
  (forall proc, ptable_get p (kabs kb).(kptable) = Some proc ->
     ~ (24 <= w2n (proc_reg_get proc reg_a7) < 28)) ->
  wp (syscall_step kb) (fun kb' => repr_wf kb' /\
    exec_syscall_handler (kabs kb) p =
      Some (kabs kb', pid_abs kb'.(types_kstate_active_pid), kb'.(types_kstate_reload))).
Proof.
  intros Hinv Hob Hb Hext.
  pose proof (proj1 Hinv) as Hrepr.
  unfold ptable_busy_get in Hb.
  destruct (ptable_get p (kptable (kabs kb))) as [proc|] eqn:Hget; [|done].
  injection Hb as Hb.
  assert (Hlt : p < PROC_CNT).
  { rewrite kabs_kptable in Hget. unfold ptable_get in Hget. apply lookup_lt_Some in Hget.
    rewrite array_abs_length, (repr_wf_nprocs _ Hrepr) in Hget. exact Hget. }
  destruct (kinv_proc _ _ Hinv Hlt) as (pr & Hpr & Hregs & _).
  rewrite kabs_kptable, (ptable_get_abs _ _ _ Hpr) in Hget. injection Hget as <-.
  assert (Hext' := Hext (proc_abs pr) eq_refl).
  set (kb0 := kb <| types_kstate_reload := false |>).
  assert (Hinv0 : kinv kb0) by (split; [apply repr_wf_set_reload, Hrepr | exact (proj2 Hinv)]).
  assert (Hpr0 : types_kstate_procs kb0 !! p = Some pr) by exact Hpr.
  unfold syscall_step, Syscall_handler. cbv zeta. fold kb0.
  apply wp_bind.
  apply wp_bind. eapply wp_mono.
  { apply (Proc_get_reg_spec kb0 _ p (repr_wf_procs_wf _ (proj1 Hinv0)) Hob Hlt Types_Reg_a7). }
  intros r (proc & Hget & _ & Ea7). cbv beta.
  rewrite (ptable_get_abs _ _ _ Hpr0) in Hget. injection Hget as <-.
  change (reg_t2num (reg_abs Types_Reg_a7)) with reg_a7 in Ea7. rewrite <- Ea7 in Hext'.
  assert (Hr : pr.(types_proc_t_regs) !! reg_a7 = Some r).
  { rewrite Ea7. unfold proc_reg_get. rewrite proc_abs_pregs.
    apply list_lookup_lookup_total_lt. rewrite Hregs. compute. lia. }
  apply wp_bind. eapply wp_mono.
  { apply (dispatch_refine kb0 (types_kstate_active_pid kb) p pr r Hinv0 Hob eq_refl eq_refl Hpr0 Hregs Hb Hr Hext'). }
  intros kb1 [Ha Hr1]. cbv beta.
  exact (epilogue kb1 _ p _ Hob Hlt Ha Hr1).
Qed.

(** ** Preservation of the invariant

With the preservation of [kernel_wf] by the specification ([preservation.v]),
the invariant [kinv] holds after each step, so that the theorems compose. *)

Theorem syscall_step_kinv kb p :
  kinv kb ->
  pid_abs kb.(types_kstate_active_pid) = Some p ->
  ptable_busy_get p (kabs kb).(kptable) = Some true ->
  (forall proc, ptable_get p (kabs kb).(kptable) = Some proc ->
     ~ (24 <= w2n (proc_reg_get proc reg_a7) < 28)) ->
  wp (syscall_step kb) (fun kb' => kinv kb' /\
    exec_syscall_handler (kabs kb) p =
      Some (kabs kb', pid_abs kb'.(types_kstate_active_pid), kb'.(types_kstate_reload))).
Proof.
  intros Hinv Hob Hb Hext. eapply wp_mono; [by apply syscall_refine|].
  intros kb' [Hr He]. split; [|done]. split; [done|].
  exact (exec_syscall_handler_wf _ _ _ _ _ (proj2 Hinv) Hb He).
Qed.

Theorem sched_kinv kb h t :
  kinv kb -> w2n h < HART_CNT ->
  wp (Sched_sched kb h t) (fun kb' => kinv kb' /\ exists fin,
    exec_sched (kabs kb) (w2n h) (w2n t) =
      Some (kabs kb', pid_abs kb'.(types_kstate_active_pid), fin) /\
    kb'.(types_kstate_sched_timeout) = nat_to_int64 fin).
Proof.
  intros Hinv Hh. eapply wp_mono; [by apply sched_refine|].
  intros kb' (Hr & fin & He & Ht). split; [|by exists fin]. split; [done|].
  exact (exec_sched_wf_any _ _ _ _ _ _ (proj2 Hinv) He).
Qed.
