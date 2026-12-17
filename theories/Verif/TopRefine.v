From elpi Require Import elpi.
From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util config cap proc sched kernel exec preservation.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word WordZify Wp WpTactics Abs AbsTactics.
From S3K.Verif Require Import GenAbs CapAbs CapTactics ProcAbs SchedAbs KernelAbs KernelInv KernelTactics
  CapSpec ProcSpec SchedSpec SyscallSpec.

Import IntopNotations.

Local Open Scope option_monad_scope.
Local Open Scope nat_scope.

(** * Top-level refinement theorems

The Barocq syscall handler implements [exec_syscall_handler], and the Barocq
scheduler implements [exec_sched]. See VERIFICATION.md, § What is proved. *)

(** ** Scheduler *)

Local Ltac sched_finish :=
  ks_settle; split; [repr_finish|]; eexists; split;
  [ barocq_simpl "records" goal; apply (f_equal Some);
    f_equal; try f_equal; first [kabs_eq | wp_post_rw; reflexivity]
  | barocq_simpl "records" goal; apply int64_eq_unsigned; word_lia ].

Theorem sched_refine kb h t :
  kinv kb -> w2n h < HART_CNT ->
  wp (Sched_sched kb h t) (fun kb' => repr_wf kb' /\ exists fin,
    exec_sched (kabs kb) (w2n h) (w2n t) =
      Some (kabs kb', pid_abs kb'.(types_kstate_active_pid), fin) /\
    kb'.(types_kstate_sched_timeout) = nat_to_int64 fin).
Proof.
  intros Hinv Hh. kinv_facts Hinv.
  pose proof (kinv_sched_shape _ Hinv). pose proof (kinv_sched_procs _ Hinv).
  unfold Sched_sched, U64.mod, exec_sched. rewrite TSLOT_CNT_def.
  ks_run; sched_finish.
Qed.

(** ** Syscalls

[trap.S] releases the caller after syscall handler, when the next
process differs from the caller (VERIFICATION.md, § Trusted base). *)

Definition proc_release (kb : Types_kstate) (pid : int64) : option Types_kstate :=
  let* st := Proc_get_state kb pid in
  Proc_set_state kb pid (Int64.and st (Int64.not Proc_proc_STATE_ACQUIRED)).

Definition syscall_step (kb : Types_kstate) : option Types_kstate :=
  let p := kb.(types_kstate_active_pid) in
  let* kb' := Syscall_handler kb p in
  if Int64.eq kb'.(types_kstate_active_pid) p then ret kb' else proc_release kb' p.

(** *** The epilogue *)

(** [proc_release] clears the busy flag of the process. *)
Lemma proc_release_spec kb pid p :
  procs_wf kb.(types_kstate_procs) -> pid_abs pid = Some p -> p < PROC_CNT ->
  wp (proc_release kb pid) (fun kb' => exists procs',
    kb' = kb <| types_kstate_procs := procs' |> /\
    ptable_busy_upd p false (array_abs proc_abs kb.(types_kstate_procs)) =
      Some (array_abs proc_abs procs') /\
    procs_wf procs').
Proof.
  intros Hw Hp Hlt. destruct (procs_wf_proc _ _ Hw Hlt) as (pr & Hpr & _).
  unfold proc_release. wp_run.
  eexists. split_and!; [reflexivity | | by apply procs_wf_set_state].
  apply (ptable_upd_abs _ _ pr); [done|].
  rewrite proc_busy_set_false_word, proc_abs_set_types_proc_t_state. done.
Qed.

Elpi Barocq.spec "proc_release_spec".

(** The results of the writes of the epilogue, and of the release, as
explicit updates of the process table. *)
Local Ltac ptable_explicit :=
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
  ks_run. all: split; [repr_finish|].
  (* the abstract side, and the writes and the release, as explicit updates of
     the process table *)
  all: unfold sys_finish, exec_release; barocq_simpl "records";
    first [rewrite Hcond, Int64.eq_true | rewrite Int64.eq_false by exact Hcond]; cbv iota.
  all: barocq_simpl "abs" goal; rewrite ?kabs_kptable.
  all: ptable_explicit.
  all: repeat match goal with H : array_abs proc_abs ?t = _ |- _ => rewrite H in *; clear H end.
  all: unfold exec_syscall_retl, ptable_busy_upd, ptable_upd, ptable_get, ptable_set in *; unfold_defs.
  all: repeat match goal with
       | H : <[?p := ?a]> _ !! ?p = Some _ |- _ =>
         rewrite list_lookup_insert_eq in H by (rewrite ?length_insert, array_abs_length, (proj1 Hw); lia);
         injection H as <-
       end.
  all: wp_merge; barocq_simpl "records" goal; rewrite ?kabs_kptable; wp_post_rw.
  all: rewrite ?list_lookup_insert_eq by (rewrite ?length_insert, array_abs_length, (proj1 Hw); lia).
  all: wp_post_rw.
  (* the process: the same registers, written in another order *)
  all: match goal with H : array_abs proc_abs _ !! _ = Some ?x |- _ => destruct x as [regs pmp st] end.
  all: unfold proc_reg_set, proc_busy_set, proc_reg_get in *; cbn in *; unfold_defs.
  all: rewrite ?list_lookup_insert_eq by (rewrite ?length_insert, array_abs_length, (proj1 Hw); lia); cbn.
  all: try rewrite decide_False by (rewrite ?length_insert; lia).
  all: rewrite ?list_insert_insert_eq, ?U64_of_i64_id, (list_insert_insert_ne _ 0 12) by lia; reflexivity.
Qed.

(** *** The dispatch

The implementation numbers syscalls by the constructors of [Syscall_syscall],
the specification by [exec_syscall_decode]. [decode_of c] is the
specification's decoding of the number of [c]. *)

Definition decode_of (c : Syscall_syscall) : systemcall_enum :=
  exec_syscall_decode (Int64.repr (Syscall_syscall_to_Z c)).

(** Every number below the code of [Syscall_Syscall_max] decodes, to the
syscall with that code: by cases on the number. *)
Lemma Syscall_syscall_of_Z_total z :
  (0 <= z < 28)%Z ->
  exists c, Syscall_syscall_of_Z z = Some c /\ Syscall_syscall_to_Z c = z.
Proof.
  intros Hz. assert (Hn : exists n, z = Z.of_nat n) by (exists (Z.to_nat z); lia).
  destruct Hn as [n ->].
  do 28 (destruct n as [|n]; [eexists; split; reflexivity|]). lia.
Qed.

Lemma decode_spec r c :
  w2n r = Z.to_nat (Syscall_syscall_to_Z c) -> exec_syscall_decode r = decode_of c.
Proof.
  intros H. unfold decode_of, exec_syscall_decode. change int64_to_nat with w2n.
  rewrite H. destruct c; reflexivity.
Qed.

Lemma decode_large r : 28 <= w2n r -> exec_syscall_decode r = SYSCALL_INVALID.
Proof.
  intros H. unfold exec_syscall_decode. change int64_to_nat with w2n.
  destruct (w2n r) as [|n]; [lia|].
  repeat (destruct n as [|n]; [lia|]). reflexivity.
Qed.

(** [decode_of] of a constructor, computed. *)
Local Ltac decode_compute :=
  lazymatch goal with
  | |- context[decode_of ?c] => let d := eval vm_compute in (decode_of c) in change (decode_of c) with d
  end.

(** The arm of the dispatch: the refinement of the sub-handler
[exec_syscall_X] of the specification in the goal is [syscall_X_spec]. *)
Ltac sys_arm_apply lem := eapply lem; eassumption.

Elpi Tactic sys_arm_find.
Elpi Accumulate lp:{{
  pred sub-handler i:term, o:constant.
  sub-handler (app [global (const F) | _]) F :-
    rex.match "^exec_syscall_" {coq.gref->id (const F)}, !.
  sub-handler (app L) F :- std.mem L T, sub-handler T F, !.
  sub-handler (fun _ _ B) F :- pi x\ sub-handler (B x) F, !.

  solve (goal _ _ Ty _ _ as G) GL :-
    sub-handler Ty F,
    rex.replace "^exec_" "" {coq.gref->id (const F)} Base,
    coq.locate {calc (Base ^ "_spec")} L,
    coq.ltac.call "sys_arm_apply" [trm (global L)] G GL.
  solve _ _ :- coq.ltac.fail _ "sys_arm: no specification for this sub-handler".
}}.

Ltac sys_arm := elpi sys_arm_find.

Lemma dispatch_refine kb ob p pr r :
  kinv kb -> pid_abs ob = Some p ->
  kb.(types_kstate_procs) !! p = Some pr ->
  length pr.(types_proc_t_regs) = REG_CNT ->
  proc_busy_get (proc_abs pr) = true ->
  pr.(types_proc_t_regs) !! reg_a7 = Some r ->
  ~ (24 <= w2n r < 28) ->
  sys_op_spec ob p
    (if Int64.cmpu Integers.Cge r (U64.of_Z (Syscall_syscall_to_Z Syscall_Syscall_max))
     then ret (Syscall_keep (kb <| types_kstate_errcode := Error_invalid_syscall |>) ob)
     else let* b1 := Syscall_syscall_of_Z (U64.to_Z r) in Syscall_dispatch kb ob b1)
    (exec_syscall_handler (kabs kb) p).
Proof.
  intros Hinv Hob Hpr Hregs Hbusy Ha7 Hext.
  assert (Harg : forall n w, pr.(types_proc_t_regs) !! n = Some w -> proc_reg_get (proc_abs pr) n = w).
  { intros n w H. unfold proc_reg_get. rewrite proc_abs_pregs. by apply list_lookup_total_correct. }
  assert (Hrng : forall x, reg_t2num (reg_abs x) < length pr.(types_proc_t_regs))
    by (intros x; rewrite Hregs; destruct x; compute; lia).
  unfold exec_syscall_handler. rewrite kabs_kptable, (ptable_get_abs _ _ _ Hpr). cbv iota.
  unfold proc_get_args. rewrite decide_False by (rewrite proc_abs_pregs, Hregs; unfold REG_CNT; lia).
  cbv iota. cbn [args_a0 args_a1 args_a2 args_a3 args_a4 args_a7]. rewrite (Harg _ _ Ha7).
  destruct (Int64.cmpu Integers.Cge r (U64.of_Z (Syscall_syscall_to_Z Syscall_Syscall_max))) eqn:Hc;
    wp_norm_cond Hc;
    change (Int64.unsigned (U64.of_Z (Syscall_syscall_to_Z Syscall_Syscall_max))) with 28%Z in Hc.
  { rewrite decode_large by (unfold w2n; lia).
    eapply syscall_invalid_spec; eassumption. }
  destruct (Syscall_syscall_of_Z_total (U64.to_Z r)) as (c & Hof & Hz).
  { unfold U64.to_Z, w2n in *. pose proof (Int64.unsigned_range r). lia. }
  assert (Hw : w2n r = Z.to_nat (Syscall_syscall_to_Z c)) by (rewrite Hz; reflexivity).
  rewrite (decode_spec r c Hw), Hof.
  match goal with |- sys_op_spec ob p _ ?a => change (sys_op_spec ob p (Syscall_dispatch kb ob c) a) end.
  unfold sys_op_spec, Syscall_dispatch.
  pose proof (repr_wf_procs_wf _ (proj1 Hinv)) as Hprocs.
  assert (Hlt : p < PROC_CNT).
  { apply lookup_lt_Some in Hpr. by rewrite (repr_wf_nprocs _ (proj1 Hinv)) in Hpr. }
  wp_run. proc_known Hpr.
  (* the extensions (24 to 27) are excluded *)
  destruct c; decode_compute; cbv iota; first [exfalso; cbn in Hw; lia | sys_arm].
Qed.

(** *** The syscall handler *)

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
  unfold syscall_step, Syscall_handler. cbv zeta.
  apply wp_bind.
  apply wp_bind. eapply wp_mono.
  { apply (Proc_get_reg_spec kb _ p (repr_wf_procs_wf _ Hrepr) Hob Hlt Types_Reg_a7). }
  intros r (proc & Hget & _ & Ea7). cbv beta.
  rewrite (ptable_get_abs _ _ _ Hpr) in Hget. injection Hget as <-.
  change (reg_t2num (reg_abs Types_Reg_a7)) with reg_a7 in Ea7. rewrite <- Ea7 in Hext'.
  assert (Hr : pr.(types_proc_t_regs) !! reg_a7 = Some r).
  { rewrite Ea7. unfold proc_reg_get. rewrite proc_abs_pregs.
    apply list_lookup_lookup_total_lt. rewrite Hregs. compute. lia. }
  apply wp_bind. eapply wp_mono.
  { apply (dispatch_refine kb (types_kstate_active_pid kb) p pr r Hinv Hob Hpr Hregs Hb Hr Hext'). }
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
