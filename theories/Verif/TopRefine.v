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
    by (unfold sched_abs; setoid_rewrite array_abs_lookup; by rewrite Hhs).
  destruct (Hwf _ _ Hq) as (_ & _ & Hzero & Hnz).
  assert (Hg : hsched_get (hsched_abs hs) i = Some (Some p, w2n f.(types_frame_t_length))).
  { unfold hsched_get, hsched_abs. setoid_rewrite array_abs_lookup. rewrite Hf. cbn.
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
  intros Hinv Hh. pose proof (proj1 Hinv) as Hrepr.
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
  { apply Int64.same_if_eq in Hcond. rewrite Hcond. split; [repr_finish|]. exists (w2n t + 1).
    split; [reflexivity | symmetry; exact (nat_to_int64_add t (Int64.repr 1))]. }
  destruct (id_abs (types_frame_t_pid f)) as [p|] eqn:Hp.
  2: { apply id_abs_None in Hp. rewrite Hp in Hcond. discriminate Hcond. }
  pose proof (kinv_sched_proc _ _ _ _ _ _ Hinv Hhs Hf Hp) as Hlt.
  destruct (kinv_proc _ _ Hinv Hlt) as (q & Hq & _ & _).
  rewrite kabs_kptable, (ptable_get_abs _ _ _ Hq). cbv iota.
  wp_apply (Proc_can_acquire_spec kb _ p q Hp Hq).
  - assert (HX : (proc_busy_get (proc_abs q) || proc_suspend_get (proc_abs q))%bool = false)
      by (destruct (_ || _)%bool; done).
    rewrite HX. rewrite (ptable_busy_upd_true_abs _ _ _ Hq). cbn [negb]. cbv iota.
    wp_apply (Proc_acquire_spec kb _ p q Hp Hq). subst r. apply wp_ret.
    split; [repr_finish|]. exists (w2n t + w2n (types_frame_t_length f)).
    split.
    + barocq_simpl "records" goal. rewrite Hp. f_equal.
    + symmetry. apply nat_to_int64_add.
  - assert (HX : (proc_busy_get (proc_abs q) || proc_suspend_get (proc_abs q))%bool = true)
      by (destruct (_ || _)%bool; done).
    rewrite HX. cbn [negb]. apply wp_ret.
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

(** The epilogue of the specification: [pc + 4], and [a0]. *)
Lemma retl_result ks p po b e proc v :
  ptable_get p ks.(kptable) = Some proc ->
  length proc.(pregs) = REG_CNT ->
  proc.(pregs) !!! reg_pc = v ->
  exec_syscall_retl ks p po b (<[ reg_a0 := e ]>) =
  Some (ks_set_reg (ks_set_reg ks p reg_pc (v +₆₄ Int64.repr 4)) p reg_a0 e, po, b).
Proof.
  intros Hp Hlen <-. unfold exec_syscall_retl. rewrite Hp.
  assert (Hl : length (<[reg_a0 := e]> proc.(pregs)) = length proc.(pregs)) by apply length_insert.
  rewrite decide_False by (rewrite Hl, Hlen; intros [H|H]; done).
  unfold ks_set_reg. barocq_simpl "records" goal.
  assert (Hget : forall f, ptable_get p (alter f p (kptable ks)) = Some (f proc))
    by (intros f; rewrite ptable_get_alter, Hp; reflexivity).
  rewrite (ptable_alter_as_set _ _ _ _ (Hget _)), ptable_set_alter.
  assert (Hins : <[reg_pc := proc.(pregs) !!! reg_pc +₆₄ Int64.repr 4]> (<[reg_a0 := e]> proc.(pregs)) =
                 <[reg_a0 := e]> (<[reg_pc := proc.(pregs) !!! reg_pc +₆₄ Int64.repr 4]> proc.(pregs)))
    by (apply list_insert_insert_ne; done).
  rewrite Hins. reflexivity.
Qed.

Lemma alter2_as_insert {A} (f g : A -> A) p (t : list A) x :
  t !! p = Some x -> alter f p (alter g p t) = <[p := f (g x)]> t.
Proof.
  intros Hx. rewrite (alter_as_insert g _ _ _ Hx), (alter_as_insert f _ _ (g x)).
  - apply list_insert_insert_eq.
  - rewrite list_lookup_insert_eq; [done | by eapply lookup_lt_Some].
Qed.

(** The release after the epilogue, as the release before it. *)
Lemma kset2_state kb p pr n1 v1 n2 v2 s :
  kb.(types_kstate_procs) !! p = Some pr ->
  kset_reg (kset_reg kb p n1 v1) p n2 v2
    <| types_kstate_procs :=
       <[p := proc_set_reg n2 v2 (proc_set_reg n1 v1 pr) <| types_proc_t_state := s |>]>
         (kset_reg (kset_reg kb p n1 v1) p n2 v2).(types_kstate_procs) |> =
  kset_reg (kset_reg (kb <| types_kstate_procs :=
                            <[p := pr <| types_proc_t_state := s |>]> kb.(types_kstate_procs) |>) p n1 v1) p n2 v2.
Proof.
  intros Hpr. unfold kset_reg. barocq_simpl "records" goal.
  rewrite (alter2_as_insert _ _ _ _ _ Hpr).
  rewrite (alter2_as_insert _ _ _ _ (pr <| types_proc_t_state := s |>)).
  2: { rewrite list_lookup_insert_eq; [done | by eapply lookup_lt_Some]. }
  rewrite !list_insert_insert_eq. reflexivity.
Qed.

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
  intros Hob Hp -> Hr.
  destruct (lookup_lt_is_Some_2 (types_kstate_procs kb1) p) as [pr Hpr].
  { by rewrite (repr_wf_nprocs _ Hr). }
  pose proof (repr_wf_regs _ Hr _ _ Hpr) as Hregs.
  assert (Hrng : forall r, reg_t2num (reg_abs r) < REG_CNT) by (intros []; compute; lia).
  wp_apply (Proc_get_reg_spec kb1 ob p pr Hob Hpr Types_Reg_pc ltac:(rewrite Hregs; apply Hrng)).
  apply wp_bind. eapply wp_mono;
    [apply (Proc_set_reg_kset kb1 ob p pr _ (r +₆₄ Int64.repr 4) Hob Hpr); rewrite Hregs; apply Hrng |].
  intros ? ->.
  eapply wp_mono.
  { apply (Proc_set_reg_kset _ ob p _ _ _ Hob (kset_reg_lookup _ _ _ _ _ Hpr)).
    rewrite proc_set_reg_length, Hregs. apply Hrng. }
  intros ? ->.
  change (reg_t2num (reg_abs Types_Reg_pc)) with reg_pc in *.
  change (reg_t2num (reg_abs Types_Reg_a0)) with reg_a0 in *.
  rewrite U64_of_i64_id.
  change (types_kstate_errcode (kset_reg kb1 p reg_pc (r +₆₄ Int64.repr 4))) with (types_kstate_errcode kb1).
  change (types_kstate_active_pid (kset_reg (kset_reg kb1 p reg_pc (r +₆₄ Int64.repr 4)) p reg_a0
            (types_kstate_errcode kb1))) with (types_kstate_active_pid kb1).
  assert (Hv : pregs (proc_abs pr) !!! reg_pc = r).
  { rewrite proc_abs_pregs. by apply list_lookup_total_correct. }
  assert (Hget : ptable_get p (kptable (kabs kb1)) = Some (proc_abs pr)).
  { rewrite kabs_kptable. exact (ptable_get_abs _ _ _ Hpr). }
  assert (Hlen : length (pregs (proc_abs pr)) = REG_CNT) by (rewrite proc_abs_pregs; exact Hregs).
  assert (Hpr1 := kset_reg_lookup kb1 p reg_pc (r +₆₄ Int64.repr 4) pr Hpr).
  destruct (Int64.eq (types_kstate_active_pid kb1) ob) eqn:He.
  { apply wp_ret. split.
    - apply (repr_wf_kset_reg _ _ _ _ _ Hpr1), (repr_wf_kset_reg _ _ _ _ _ Hpr), Hr.
    - unfold sys_finish. rewrite He.
      rewrite (retl_result _ _ _ _ _ _ _ Hget Hlen Hv).
      rewrite (kabs_kset_reg _ _ _ _ _ Hpr1), (kabs_kset_reg _ _ _ _ _ Hpr). reflexivity. }
  pose proof (kset_reg_lookup _ p reg_a0 (types_kstate_errcode kb1) _ Hpr1) as Hpr2.
  unfold proc_release.
  wp_apply (Proc_get_state_spec _ ob p _ Hob Hpr2). subst r0.
  eapply wp_mono; [apply (Proc_set_state_spec _ ob p _ Hob Hpr2) |]. intros ? ->.
  set (S := Int64.and (types_proc_t_state pr) (Int64.not (Int64.repr 1))).
  set (kr := kb1 <| types_kstate_procs :=
               <[p := pr <| types_proc_t_state := S |>]> (types_kstate_procs kb1) |>).
  assert (Hf : kset_reg (kset_reg kb1 p reg_pc (r +₆₄ Int64.repr 4)) p reg_a0 (types_kstate_errcode kb1)
      <| types_kstate_procs :=
         <[p := proc_set_reg reg_a0 (types_kstate_errcode kb1) (proc_set_reg reg_pc (r +₆₄ Int64.repr 4) pr)
                <| types_proc_t_state :=
                   Int64.and (types_proc_t_state (proc_set_reg reg_a0 (types_kstate_errcode kb1)
                                (proc_set_reg reg_pc (r +₆₄ Int64.repr 4) pr)))
                             (Int64.not Proc_proc_STATE_ACQUIRED) |>]>
           (types_kstate_procs (kset_reg (kset_reg kb1 p reg_pc (r +₆₄ Int64.repr 4)) p reg_a0
              (types_kstate_errcode kb1))) |> =
     kset_reg (kset_reg kr p reg_pc (r +₆₄ Int64.repr 4)) p reg_a0 (types_kstate_errcode kb1)).
  { exact (kset2_state kb1 p pr reg_pc (r +₆₄ Int64.repr 4) reg_a0 (types_kstate_errcode kb1) S Hpr). }
  rewrite Hf.
  assert (HprR : types_kstate_procs kr !! p = Some (pr <| types_proc_t_state := S |>)).
  { subst kr. barocq_simpl "records" goal.
    rewrite list_lookup_insert_eq; [done | by eapply lookup_lt_Some]. }
  pose proof (kset_reg_lookup kr p reg_pc (r +₆₄ Int64.repr 4) _ HprR) as HprR1.
  split.
  - apply (repr_wf_kset_reg _ _ _ _ _ HprR1), (repr_wf_kset_reg _ _ _ _ _ HprR).
    apply (repr_wf_set_proc_same_pmp _ _ pr); [done | done | done | done | done].
  - unfold sys_finish, exec_release.
    rewrite He, kabs_kptable, (ptable_busy_upd_false_abs _ _ _ Hpr). cbv iota.
    rewrite (kabs_kset_reg _ _ _ _ _ HprR1), (kabs_kset_reg _ _ _ _ _ HprR).
    assert (HgetR : ptable_get p (kptable (kabs kr)) = Some (proc_abs (pr <| types_proc_t_state := S |>))).
    { rewrite kabs_kptable. exact (ptable_get_abs _ _ _ HprR). }
    assert (HlenR : length (pregs (proc_abs (pr <| types_proc_t_state := S |>))) = REG_CNT)
      by (rewrite proc_abs_pregs; exact Hregs).
    assert (HvR : pregs (proc_abs (pr <| types_proc_t_state := S |>)) !!! reg_pc = r)
      by (rewrite proc_abs_pregs; by apply list_lookup_total_correct).
    etransitivity; [exact (retl_result (kabs kr) p _ _ _ _ _ HgetR HlenR HvR)|].
    reflexivity.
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
  apply wp_bind. eapply wp_mono; [apply (Proc_get_reg_spec kb ob p pr Hob Hpr Types_Reg_a0 (Hrng _)) |].
  intros a0 Ea0. cbv beta.
  apply wp_bind. eapply wp_mono; [apply (Proc_get_reg_spec kb ob p pr Hob Hpr Types_Reg_a1 (Hrng _)) |].
  intros a1 Ea1. cbv beta.
  apply wp_bind. eapply wp_mono; [apply (Proc_get_reg_spec kb ob p pr Hob Hpr Types_Reg_a2 (Hrng _)) |].
  intros a2 Ea2. cbv beta.
  apply wp_bind. eapply wp_mono; [apply (Proc_get_reg_spec kb ob p pr Hob Hpr Types_Reg_a3 (Hrng _)) |].
  intros a3 Ea3. cbv beta.
  apply wp_bind. eapply wp_mono; [apply (Proc_get_reg_spec kb ob p pr Hob Hpr Types_Reg_a4 (Hrng _)) |].
  intros a4 Ea4. cbv beta.
  assert (E0 : proc_reg_get (proc_abs pr) reg_a0 = a0) by exact (Harg _ _ Ea0).
  assert (E1 : proc_reg_get (proc_abs pr) reg_a1 = a1) by exact (Harg _ _ Ea1).
  assert (E2 : proc_reg_get (proc_abs pr) reg_a2 = a2) by exact (Harg _ _ Ea2).
  assert (E3 : proc_reg_get (proc_abs pr) reg_a3 = a3) by exact (Harg _ _ Ea3).
  assert (E4 : proc_reg_get (proc_abs pr) reg_a4 = a4) by exact (Harg _ _ Ea4).
  rewrite E0, E1, E2, E3, E4.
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
  { apply (Proc_get_reg_spec kb0 _ p pr Hob Hpr0 Types_Reg_a7). rewrite Hregs. compute. lia. }
  intros r Hr. cbv beta.
  assert (Ea7 : proc_reg_get (proc_abs pr) reg_a7 = r).
  { unfold proc_reg_get. rewrite proc_abs_pregs. by apply list_lookup_total_correct. }
  rewrite Ea7 in Hext'.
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
