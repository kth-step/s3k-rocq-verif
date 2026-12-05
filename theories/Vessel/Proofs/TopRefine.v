From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Barray Intop.

Import IntopNotations.
From S3K.ExecSem Require Import util config cap proc sched kernel exec preservation.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Wp Abs.
From S3K.Vessel.Lib Require Import Param WordRel.
From S3K.Verif Require Import ProcAbs KernelAbs KernelInv Config Handler.
From S3K.Vessel.Proofs Require Import Ops Vessel Abs Data KernelAbs ProcSpec CapSpec SchedSpec SyscallSpec.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Top-level theorems, by data refinement and functional refinement

The four theorems of [TopRefine.v], with the same statements, composed from
the data step ([Data.syscall_step_data], [Data.Sched_sched_data]: the Barocq
program is the vessel at the decoded state) and the functional step ([FSched.v],
[FSyscall.v] and the dispatch below: the vessel at the decoded state against
the specification on [dabs]), with [kabs = dabs ∘ ks_dec] ([Dabs.kabs_dabs])
and [kinv] as [kinv_A] of the decoded state ([Dabs.kinv_dec]). Of
[TopRefine.v], only the definition [syscall_step] (the model of the glue code)
and the facts on the decoding of syscall numbers are used. *)

(** ** From the data step *)

Lemma data_Some (m : option Types_kstate) (k' : kstate_A) (P : Types_kstate -> Prop) :
  option_R _ _ R_K m (Some k') -> (forall kb', ks_dec kb' = k' -> P kb') -> wp m P.
Proof.
  intros HR HP. destruct (option_R_Some_r _ _ _ HR) as (kb' & -> & Hd). exists kb'. split; [done|].
  by apply HP.
Qed.

Lemma w2n_nat_to_int64 n : w2n (nat_to_int64 n) = mod64 (Z.of_nat n).
Proof. unfold w2n, nat_to_int64, mod64. by rewrite Int64.unsigned_repr_eq. Qed.

(** ** Scheduler *)

Theorem sched_refine' kb h t :
  kinv kb -> w2n h < HART_CNT ->
  wp (Sched_sched kb h t) (fun kb' => repr_wf kb' /\ exists fin,
    exec_sched (kabs kb) (w2n h) (w2n t) =
      Some (kabs kb', pid_abs kb'.(types_kstate_active_pid), fin) /\
    kb'.(types_kstate_sched_timeout) = nat_to_int64 fin).
Proof.
  intros Hinv Hh. apply kinv_dec in Hinv.
  destruct (sched_A _ (w2n h) (w2n t) Hinv Hh) as (k' & Hk' & Hr & fin & He & Ht).
  pose proof (Sched_sched_data kb h t) as HR. rewrite Hk' in HR.
  apply (data_Some _ _ _ HR). intros kb' <-.
  split; [by apply repr_wf_dec|]. exists fin. split.
  - rewrite !kabs_dabs, He, id_abs_dec. reflexivity.
  - apply w2n_inj. rewrite w2n_nat_to_int64. exact Ht.
Qed.

Theorem sched_kinv' kb h t :
  kinv kb -> w2n h < HART_CNT ->
  wp (Sched_sched kb h t) (fun kb' => kinv kb' /\ exists fin,
    exec_sched (kabs kb) (w2n h) (w2n t) =
      Some (kabs kb', pid_abs kb'.(types_kstate_active_pid), fin) /\
    kb'.(types_kstate_sched_timeout) = nat_to_int64 fin).
Proof.
  intros Hinv Hh. destruct (sched_refine' kb h t Hinv Hh) as (kb' & Hm & Hr & fin & He & Ht).
  exists kb'. split; [done|]. split; [|by exists fin]. split; [done|].
  exact (exec_sched_wf_any _ _ _ _ _ _ (proj2 Hinv) He).
Qed.

(** ** The epilogue of the handler, on the abstract process table

The handler writes [pc + 4] and [a0] after the arm, and the glue code then
releases the caller if another process was selected; the specification
releases first, then writes both registers ([exec_syscall_retl]). *)

Lemma ka_err_set_procs k t : ka_err (k <| ka_procs := t |>) = ka_err k. Proof. by destruct k. Qed.

Lemma kptable_set_set (ks : kernel_t) t t' :
  ks <| kptable := t |> <| kptable := t' |> = ks <| kptable := t' |>.
Proof. by destruct ks. Qed.

Lemma reg_a0_pc : reg_a0 <> reg_pc.
Proof. by compute. Qed.

Lemma epi_regs (proc : proc_t) e :
  proc_reg_set reg_a0 e (proc_reg_set reg_pc (proc_reg_get proc reg_pc +₆₄ Int64.repr 4) proc) =
  proc <| pregs := <[reg_pc := (proc.(pregs) !!! reg_pc) +₆₄ Int64.repr 4]> (<[reg_a0 := e]> proc.(pregs)) |>.
Proof.
  destruct proc as [regs pmp st]. unfold proc_reg_set, proc_reg_get. cbn.
  by rewrite list_insert_insert_ne by exact reg_a0_pc.
Qed.

Lemma epi_writes ks p e proc T1 T2 :
  ptable_get p ks.(kptable) = Some proc ->
  ptable_reg_upd p reg_pc (proc_reg_get proc reg_pc +₆₄ Int64.repr 4) ks.(kptable) = Some T1 ->
  ptable_reg_upd p reg_a0 e T1 = Some T2 ->
  T2 = <[p := proc_reg_set reg_a0 e (proc_reg_set reg_pc (proc_reg_get proc reg_pc +₆₄ Int64.repr 4) proc)]>
         ks.(kptable).
Proof.
  intros Hg H1 H2.
  destruct (ptable_reg_upd_Some _ _ _ _ _ H1) as (proc1 & Hg1 & _ & ->).
  rewrite Hg in Hg1. injection Hg1 as <-.
  destruct (ptable_reg_upd_Some _ _ _ _ _ H2) as (proc2 & Hg2 & _ & ->).
  unfold ptable_get, ptable_set in *.
  rewrite list_lookup_insert_eq in Hg2 by (eapply lookup_lt_Some; exact Hg). injection Hg2 as <-.
  by rewrite list_insert_insert_eq.
Qed.

Lemma epi_same ks p po b e proc T1 T2 :
  ptable_get p ks.(kptable) = Some proc -> length proc.(pregs) = REG_CNT ->
  ptable_reg_upd p reg_pc (proc_reg_get proc reg_pc +₆₄ Int64.repr 4) ks.(kptable) = Some T1 ->
  ptable_reg_upd p reg_a0 e T1 = Some T2 ->
  exec_syscall_retl ks p po b (<[reg_a0 := e]>) = Some (ks <| kptable := T2 |>, po, b).
Proof.
  intros Hg Hl H1 H2. rewrite (epi_writes _ _ _ _ _ _ Hg H1 H2), epi_regs.
  unfold exec_syscall_retl. rewrite Hg. rewrite decide_False by (rewrite length_insert; lia).
  reflexivity.
Qed.

Lemma epi_release ks p po b e proc T1 T2 T3 :
  ptable_get p ks.(kptable) = Some proc -> length proc.(pregs) = REG_CNT ->
  ptable_reg_upd p reg_pc (proc_reg_get proc reg_pc +₆₄ Int64.repr 4) ks.(kptable) = Some T1 ->
  ptable_reg_upd p reg_a0 e T1 = Some T2 ->
  ptable_busy_upd p false T2 = Some T3 ->
  match exec_release ks p with
  | None => None
  | Some ks' => exec_syscall_retl ks' p po b (<[reg_a0 := e]>)
  end = Some (ks <| kptable := T3 |>, po, b).
Proof.
  intros Hg Hl H1 H2 H3. rewrite (epi_writes _ _ _ _ _ _ Hg H1 H2) in H3.
  destruct (ptable_busy_upd_Some _ _ _ _ H3) as (proc3 & Hg3 & ->).
  assert (Hp : p < length ks.(kptable)) by (eapply lookup_lt_Some; exact Hg).
  unfold ptable_get, ptable_set in *. rewrite list_lookup_insert_eq in Hg3 by done. injection Hg3 as <-.
  unfold exec_release, ptable_busy_upd, ptable_upd. unfold ptable_get. rewrite Hg. cbv iota.
  unfold exec_syscall_retl. rewrite kptable_set. unfold ptable_get, ptable_set.
  rewrite list_lookup_insert_eq by done.
  destruct proc as [regs pmp st]. cbn in Hl.
  rewrite decide_False by (cbn; rewrite ?length_insert; lia).
  rewrite kptable_set_set, !list_insert_insert_eq. do 3 f_equal.
  unfold proc_busy_set, proc_reg_set, proc_reg_get. cbn.
  by rewrite list_insert_insert_ne by (compute; lia).
Qed.

(** ** The dispatch

The number of the syscall, decoded as the specification does
([TopRefine.decode_spec], [TopRefine.decode_large]); the arm, from
[FSyscall.v]. The extensions (24 to 27) are excluded. *)

Local Ltac decode_compute :=
  lazymatch goal with
  | |- context[decode_of ?c] => let d := eval vm_compute in (decode_of c) in change (decode_of c) with d
  end.

Local Ltac arm :=
  lazymatch goal with
  | |- sys_op_A _ _ _ (exec_syscall_pid_get _ _) => eapply syscall_pid_get_A
  | |- sys_op_A _ _ _ (exec_syscall_yield _ _) => eapply syscall_yield_A
  | |- sys_op_A _ _ _ (exec_syscall_sync _ _) => eapply syscall_sync_A
  | |- sys_op_A _ _ _ (exec_syscall_mem_introspect _ _ _ _) => eapply syscall_mem_introspect_A
  | |- sys_op_A _ _ _ (exec_syscall_mem_derive _ _ _ _ _ _ _) => eapply syscall_mem_derive_A
  | |- sys_op_A _ _ _ (exec_syscall_mem_revoke _ _ _) => eapply syscall_mem_revoke_A
  | |- sys_op_A _ _ _ (exec_syscall_mem_delete _ _ _) => eapply syscall_mem_delete_A
  | |- sys_op_A _ _ _ (exec_syscall_mem_grant _ _ _ _) => eapply syscall_mem_grant_A
  | |- sys_op_A _ _ _ (exec_syscall_tsl_introspect _ _ _ _) => eapply syscall_tsl_introspect_A
  | |- sys_op_A _ _ _ (exec_syscall_tsl_derive _ _ _ _ _) => eapply syscall_tsl_derive_A
  | |- sys_op_A _ _ _ (exec_syscall_tsl_revoke _ _ _) => eapply syscall_tsl_revoke_A
  | |- sys_op_A _ _ _ (exec_syscall_tsl_delete _ _ _) => eapply syscall_tsl_delete_A
  | |- sys_op_A _ _ _ (exec_syscall_tsl_grant _ _ _ _) => eapply syscall_tsl_grant_A
  | |- sys_op_A _ _ _ (exec_syscall_mon_introspect _ _ _ _) => eapply syscall_mon_introspect_A
  | |- sys_op_A _ _ _ (exec_syscall_mon_derive _ _ _ _) => eapply syscall_mon_derive_A
  | |- sys_op_A _ _ _ (exec_syscall_mon_revoke _ _ _) => eapply syscall_mon_revoke_A
  | |- sys_op_A _ _ _ (exec_syscall_mon_delete _ _ _) => eapply syscall_mon_delete_A
  | |- sys_op_A _ _ _ (exec_syscall_mon_grant _ _ _ _) => eapply syscall_mon_grant_A
  | |- sys_op_A _ _ _ (exec_syscall_mem_set _ _ _ _ _) => eapply syscall_mem_set_A
  | |- sys_op_A _ _ _ (exec_syscall_mon_suspend _ _ _ _) => eapply syscall_mon_suspend_A
  | |- sys_op_A _ _ _ (exec_syscall_mon_yield _ _ _) => eapply syscall_mon_yield_A
  | |- sys_op_A _ _ _ (exec_syscall_mon_reg_get _ _ _ _) => eapply syscall_mon_reg_get_A
  | |- sys_op_A _ _ _ (exec_syscall_mon_reg_set _ _ _ _ _) => eapply syscall_mon_reg_set_A
  | |- sys_op_A _ _ _ (exec_syscall_mon_mem_set _ _ _ _ _ _) => eapply syscall_mon_mem_set_A
  end; eassumption.

Lemma dispatch_A k ob p pr r :
  kinv_A k -> id_of ob = Some p -> k.(ka_active) = ob -> k.(ka_reload) = false ->
  k.(ka_procs) !! p = Some pr -> proc_busy_get (proc_abs pr) = true ->
  pr.(types_proc_t_regs) !! reg_a7 = Some r -> ~ (24 <= w2n r < 28) ->
  sys_op_A ob p
    (if w_cmpu ops_A Integers.Cge r (w_lit ops_A (Syscall_syscall_to_Z Syscall_Syscall_max))
     then ret (ks_set_err ops_A k (e_lit ops_A (-1)))
     else let* b1 := sys_decode ops_A r in Syscall_dispatch_G ops_A k ob b1)
    (exec_syscall_handler (dabs k) p).
Proof.
  intros Hinv Hob Hact Hrel Hpr Hbusy Ha7 Hext.
  pose proof (ra_procs _ (proj1 Hinv)) as Hw.
  assert (Hlt : p < PROC_CNT) by (destruct Hw as [Hl _]; apply lookup_lt_Some in Hpr; lia).
  assert (Hregs : length pr.(types_proc_t_regs) = REG_CNT) by (destruct Hw as [_ H]; by destruct (H _ _ Hpr)).
  assert (Harg : forall n w, pr.(types_proc_t_regs) !! n = Some w -> proc_reg_get (proc_abs pr) n = w).
  { intros n w H. unfold proc_reg_get. rewrite proc_abs_pregs. by apply list_lookup_total_correct. }
  unfold exec_syscall_handler. change (kptable (dabs k)) with (array_abs proc_abs k.(ka_procs)).
  rewrite (ptable_get_abs _ _ _ Hpr). cbv iota.
  unfold proc_get_args. rewrite decide_False by (rewrite proc_abs_pregs, Hregs; unfold REG_CNT; lia).
  cbv iota. cbn [args_a0 args_a1 args_a2 args_a3 args_a4 args_a7]. rewrite (Harg _ _ Ha7).
  cbn [ops_A w_cmpu w_lit sys_decode ks_set_err e_lit].
  destruct (Int64.cmpu Integers.Cge r (Int64.repr (Syscall_syscall_to_Z Syscall_Syscall_max))) eqn:Hc;
    rewrite cmpu_ge_nat in Hc;
    change (w2n (Int64.repr (Syscall_syscall_to_Z Syscall_Syscall_max))) with 28 in Hc.
  { apply bool_decide_eq_true_1 in Hc. rewrite decode_large by lia.
    eapply syscall_invalid_A; eassumption. }
  apply bool_decide_eq_false_1 in Hc.
  destruct (Syscall_syscall_of_Z_total (U64.to_Z r)) as (c & Hof & Hz).
  { unfold U64.to_Z, w2n in *. pose proof (Int64.unsigned_range r). lia. }
  assert (Hwr : w2n r = Z.to_nat (Syscall_syscall_to_Z c)) by (rewrite Hz; reflexivity).
  rewrite (decode_spec r c Hwr), Hof. cbn [Option.bind].
  unfold Syscall_dispatch_G.
  repeat (erewrite (Proc_get_reg_A k ob p pr) by eassumption; cbn [Option.bind]).
  destruct c; decode_compute; cbv iota; first [exfalso; cbn in Hwr; lia | arm].
Qed.

(** ** The syscall step at the decoded state *)

Theorem syscall_step_A k p :
  kinv_A k -> id_of k.(ka_active) = Some p ->
  ptable_busy_get p (dabs k).(kptable) = Some true ->
  (forall proc, ptable_get p (dabs k).(kptable) = Some proc ->
     ~ (24 <= w2n (proc_reg_get proc reg_a7) < 28)) ->
  exists k', syscall_step_G ops_A k = Some k' /\ repr_A k' /\
    exec_syscall_handler (dabs k) p = Some (dabs k', id_of k'.(ka_active), k'.(ka_reload)).
Proof.
  intros Hinv Hob Hb Hext. pose proof (proj1 Hinv) as Hrepr. pose proof (ra_procs _ Hrepr) as Hw.
  change (kptable (dabs k)) with (array_abs proc_abs k.(ka_procs)) in Hb, Hext.
  unfold ptable_busy_get in Hb.
  destruct (ptable_get p (array_abs proc_abs k.(ka_procs))) as [proc|] eqn:Hget; [|done].
  injection Hb as Hb.
  assert (Hlt : p < PROC_CNT).
  { unfold ptable_get in Hget. apply lookup_lt_Some in Hget. rewrite array_abs_length in Hget.
    destruct Hw as [Hl _]. lia. }
  destruct (proc_exists _ _ Hw Hlt) as [pr Hpr].
  rewrite (ptable_get_abs _ _ _ Hpr) in Hget. injection Hget as <-.
  pose proof (Hext _ eq_refl) as Hext'.
  assert (Hregs : length pr.(types_proc_t_regs) = REG_CNT) by (destruct Hw as [_ H]; by destruct (H _ _ Hpr)).
  set (ob := ka_active k) in *.
  set (k0 := k <| ka_reload := false |>).
  assert (Hinv0 : kinv_A k0).
  { split; [apply repr_A_set_reload, Hrepr | unfold k0; rewrite dabs_set_reload; exact (proj2 Hinv)]. }
  assert (Hpr0 : k0.(ka_procs) !! p = Some pr) by exact Hpr.
  assert (Hact0 : k0.(ka_active) = ob) by apply ka_active_set_reload.
  assert (Hrel0 : k0.(ka_reload) = false) by apply ka_reload_set_reload.
  unfold syscall_step_G, Syscall_handler_G.
  change (ks_active ops_A k) with ob. change (ks_set_reload ops_A k false) with k0.
  rewrite (Proc_get_reg_A k0 ob p pr ltac:(exact Hw) Hob Hlt Hpr0 Types_Reg_a7). cbn [Option.bind].
  set (r := proc_reg_get (proc_abs pr) (reg_t2num (reg_abs Types_Reg_a7))).
  assert (Hr : pr.(types_proc_t_regs) !! reg_a7 = Some r).
  { unfold r, proc_reg_get. rewrite proc_abs_pregs. apply list_lookup_lookup_total_lt.
    rewrite Hregs. compute. lia. }
  destruct (dispatch_A k0 ob p pr r Hinv0 Hob Hact0 Hrel0 Hpr0 Hb Hr Hext') as (k1 & Hk1 & Ha & Hr1).
  rewrite Hk1. cbn [Option.bind].
  unfold k0 in Ha. rewrite dabs_set_reload in Ha. rewrite Ha. clear Ha.
  (* the epilogue: [pc + 4], [a0], and the release by the glue code *)
  pose proof (ra_procs _ Hr1) as Hw1. destruct (proc_exists _ _ Hw1 Hlt) as [pr1 Hpr1].
  assert (Hregs1 : length pr1.(types_proc_t_regs) = REG_CNT) by (destruct Hw1 as [_ H]; by destruct (H _ _ Hpr1)).
  rewrite (Proc_get_reg_A k1 ob p pr1 Hw1 Hob Hlt Hpr1 Types_Reg_pc). cbn [Option.bind].
  destruct (Proc_set_reg_A k1 ob p pr1 Hw1 Hob Hlt Hpr1 Types_Reg_pc
              (w_add ops_A (proc_reg_get (proc_abs pr1) (reg_t2num (reg_abs Types_Reg_pc))) (w_lit ops_A 4)))
    as (P1 & S1 & U1 & W1).
  rewrite S1. cbn [Option.bind].
  destruct (proc_exists (k1 <| ka_procs := P1 |>) p ltac:(rewrite ka_procs_set_procs; exact W1) Hlt)
    as [pr2 Hpr2].
  destruct (Proc_set_reg_A (k1 <| ka_procs := P1 |>) ob p pr2 ltac:(rewrite ka_procs_set_procs; exact W1) Hob Hlt
              Hpr2 Types_Reg_a0
              (e2w ops_A (ks_err ops_A (k1 <| ka_procs := P1 |>)))) as (P2 & S2 & U2 & W2).
  rewrite S2. cbn [Option.bind ops_A n_eq ks_active]. rewrite !ka_active_set_procs.
  rewrite ka_procs_set_procs in U2. cbn [ops_A e2w ks_err] in U2. rewrite ka_err_set_procs, U64_of_i64_id in U2.
  assert (Hg1 : ptable_get p (kptable (dabs k1)) = Some (proc_abs pr1)) by exact (ptable_get_abs _ _ _ Hpr1).
  assert (Hl1 : length (pregs (proc_abs pr1)) = REG_CNT) by (rewrite proc_abs_pregs; exact Hregs1).
  unfold sys_finish_A.
  destruct (decide (ka_active k1 = ob)) as [Ea|Ea].
  - rewrite bool_decide_eq_true_2 by done.
    eexists. split_and!; [reflexivity | by apply repr_A_set_procs, repr_A_set_procs |].
    rewrite (epi_same (dabs k1) p _ _ _ (proc_abs pr1) _ _ Hg1 Hl1 U1 U2).
    rewrite !dabs_set_procs, kptable_set_set, !ka_active_set_procs, !ka_reload_set_procs. reflexivity.
  - rewrite bool_decide_eq_false_2 by done.
    destruct (proc_exists (k1 <| ka_procs := P1 |> <| ka_procs := P2 |>) p
                ltac:(rewrite ka_procs_set_procs; exact W2) Hlt) as [pr3 Hpr3].
    destruct (proc_release_A (k1 <| ka_procs := P1 |> <| ka_procs := P2 |>) ob p pr3
                ltac:(rewrite ka_procs_set_procs; exact W2) Hob Hlt
                Hpr3) as (P3 & S3 & U3 & W3).
    rewrite S3. rewrite ka_procs_set_procs in U3.
    eexists. split_and!; [reflexivity | by apply repr_A_set_procs, repr_A_set_procs, repr_A_set_procs |].
    rewrite (epi_release (dabs k1) p _ _ _ (proc_abs pr1) _ _ _ Hg1 Hl1 U1 U2 U3).
    rewrite !dabs_set_procs, !kptable_set_set, !ka_active_set_procs, !ka_reload_set_procs. reflexivity.
Qed.

(** ** Syscalls *)

Theorem syscall_refine' kb p :
  kinv kb ->
  pid_abs kb.(types_kstate_active_pid) = Some p ->
  ptable_busy_get p (kabs kb).(kptable) = Some true ->
  (forall proc, ptable_get p (kabs kb).(kptable) = Some proc ->
     ~ (24 <= w2n (proc_reg_get proc reg_a7) < 28)) ->
  wp (syscall_step kb) (fun kb' => repr_wf kb' /\
    exec_syscall_handler (kabs kb) p =
      Some (kabs kb', pid_abs kb'.(types_kstate_active_pid), kb'.(types_kstate_reload))).
Proof.
  intros Hinv Hob Hb Hext. apply kinv_dec in Hinv. rewrite id_abs_dec in Hob.
  rewrite kabs_dabs in Hb, Hext |- *.
  destruct (syscall_step_A _ p Hinv Hob Hb Hext) as (k' & Hk' & Hr & He).
  pose proof (syscall_step_data kb) as HR. rewrite Hk' in HR.
  apply (data_Some _ _ _ HR). intros kb' <-. split; [by apply repr_wf_dec|].
  rewrite kabs_dabs, id_abs_dec. exact He.
Qed.

Theorem syscall_step_kinv' kb p :
  kinv kb ->
  pid_abs kb.(types_kstate_active_pid) = Some p ->
  ptable_busy_get p (kabs kb).(kptable) = Some true ->
  (forall proc, ptable_get p (kabs kb).(kptable) = Some proc ->
     ~ (24 <= w2n (proc_reg_get proc reg_a7) < 28)) ->
  wp (syscall_step kb) (fun kb' => kinv kb' /\
    exec_syscall_handler (kabs kb) p =
      Some (kabs kb', pid_abs kb'.(types_kstate_active_pid), kb'.(types_kstate_reload))).
Proof.
  intros Hinv Hob Hb Hext. destruct (syscall_refine' kb p Hinv Hob Hb Hext) as (kb' & Hm & Hr & He).
  exists kb'. split; [done|]. split; [|done]. split; [done|].
  exact (exec_syscall_handler_wf _ _ _ _ _ (proj2 Hinv) Hb He).
Qed.
