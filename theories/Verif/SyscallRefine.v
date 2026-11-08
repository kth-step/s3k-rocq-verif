From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util config cap proc kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Import Wp Arith WpTactics Bits Abs CapAbs CapTactics ProcAbs MemAbs
  KernelAbs KernelInv Refine CapSpec ProcSpec MonSpec TslSpec MemSpec MonRefine TslRefine MemRefine.

Local Open Scope option_monad_scope.
(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Refinement of the syscall wrappers

The arms of [Syscall_dispatch] against the sub-handlers [exec_syscall_*] of the
specification. A sub-handler also performs the epilogue of the syscall (the
caller's [pc + 4] and return registers), which the concrete handler does after
the dispatch, from the error code. [sys_finish] is that epilogue on the
abstraction of the state reached by the arm: the top-level proof only has to
relate it to the concrete epilogue, once. *)

(** ** The result of an arm

When the arm selected another process ([active_pid] differs from the caller's
[ob]), the caller is released: by the specification inside the handler, by
[trap.S] after it (see PLAN.md, decision 2). *)
Definition sys_finish (ob : int64) (p : nat) (kb' : Types_kstate)
  : option (kernel_t * option nat * bool) :=
  match (if Int64.eq kb'.(types_kstate_active_pid) ob then Some (kabs kb')
         else exec_release (kabs kb') p) with
  | None => None
  | Some ks =>
      exec_syscall_retl ks p (pid_abs kb'.(types_kstate_active_pid))
        kb'.(types_kstate_reload) (<[ reg_a0 := kb'.(types_kstate_errcode) ]>)
  end.

Definition sys_refines (ob : int64) (p : nat) (m : option Types_kstate)
  (a : option (kernel_t * option nat * bool)) : Prop :=
  wp m (fun kb' => a = sys_finish ob p kb' /\ repr_wf kb').

(** ** Writing registers of a process

The concrete arms write the result registers one at a time. [kset_reg] is
such a write, as a function of the state, and [ks_set_reg] its abstraction. *)

Definition proc_set_reg (n : nat) (v : int64) (pr : Types_proc_t) : Types_proc_t :=
  pr <| types_proc_t_regs := <[n := v]> pr.(types_proc_t_regs) |>.

Definition kset_reg (kb : Types_kstate) (p n : nat) (v : int64) : Types_kstate :=
  kb <| types_kstate_procs := alter (proc_set_reg n v) p kb.(types_kstate_procs) |>.

Definition ks_set_reg (ks : kernel_t) (p n : nat) (v : int64) : kernel_t :=
  ks <| kptable := alter (fun pr => pr <| pregs := <[n := v]> pr.(pregs) |>) p ks.(kptable) |>.

Lemma alter_as_insert {A} (f : A -> A) p (t : list A) x :
  t !! p = Some x -> alter f p t = <[p := f x]> t.
Proof.
  revert p. induction t as [|y t IH]; intros [|p] H; cbn in *; simplify_eq; f_equal; auto.
Qed.

Lemma ptable_alter_as_set (f : proc_t -> proc_t) p (t : ptable_t) x :
  ptable_get p t = Some x -> alter f p t = ptable_set p (f x) t.
Proof. apply alter_as_insert. Qed.

Lemma kset_reg_lookup kb p n v pr :
  kb.(types_kstate_procs) !! p = Some pr ->
  (kset_reg kb p n v).(types_kstate_procs) !! p = Some (proc_set_reg n v pr).
Proof.
  intros Hpr. unfold kset_reg. barocq_simpl "records" goal.
  rewrite (alter_as_insert _ _ _ _ Hpr), list_lookup_insert_eq; [done|].
  by eapply lookup_lt_Some.
Qed.

Lemma kset_reg_eq kb p n v pr :
  kb.(types_kstate_procs) !! p = Some pr ->
  kb <| types_kstate_procs := <[p := proc_set_reg n v pr]> kb.(types_kstate_procs) |> =
  kset_reg kb p n v.
Proof. intros Hpr. unfold kset_reg. by rewrite (alter_as_insert _ _ _ _ Hpr). Qed.

Lemma kabs_kset_reg kb p n v pr :
  kb.(types_kstate_procs) !! p = Some pr ->
  kabs (kset_reg kb p n v) = ks_set_reg (kabs kb) p n v.
Proof.
  intros Hpr. rewrite <- (kset_reg_eq _ _ _ _ _ Hpr). unfold ks_set_reg.
  rewrite (ptable_alter_as_set _ _ _ (proc_abs pr)).
  2: { rewrite kabs_kptable. exact (ptable_get_abs _ _ _ Hpr). }
  kabs_eq.
Qed.

Lemma Proc_set_reg_kset kb pid p pr r v :
  pid_abs pid = Some p ->
  kb.(types_kstate_procs) !! p = Some pr ->
  reg_t2num (reg_abs r) < length pr.(types_proc_t_regs) ->
  wp (Proc_set_reg kb pid r v) (fun kb' => kb' = kset_reg kb p (reg_t2num (reg_abs r)) v).
Proof.
  intros Hpid Hpr Hr. eapply wp_mono; [by apply (Proc_set_reg_spec kb pid p pr)|].
  intros kb' ->. apply (kset_reg_eq _ _ _ _ _ Hpr).
Qed.

Lemma repr_wf_kset_reg kb p n v pr :
  kb.(types_kstate_procs) !! p = Some pr ->
  repr_wf kb -> repr_wf (kset_reg kb p n v).
Proof.
  intros Hpr Hwf. rewrite <- (kset_reg_eq _ _ _ _ _ Hpr).
  apply (repr_wf_set_proc_same_pmp _ _ pr); [done | done | done | apply length_insert | done].
Qed.

(** Lookups in, and updates of, a process table updated at the same process. *)
Lemma ptable_get_alter (f : proc_t -> proc_t) p (t : ptable_t) :
  ptable_get p (alter f p t) = f <$> ptable_get p t.
Proof.
  unfold ptable_get. setoid_rewrite list_lookup_alter. by rewrite decide_True.
Qed.

Lemma ptable_set_alter (f : proc_t -> proc_t) p x (t : ptable_t) :
  ptable_set p x (alter f p t) = ptable_set p x t.
Proof.
  unfold ptable_set, ptable_t in *. revert p.
  induction t as [|y t IH]; intros [|p]; cbn; f_equal; auto.
Qed.

(** The write of a result register before the epilogue is part of the epilogue. *)
Lemma retl_set_reg ks p n v po b upd :
  n <> reg_pc ->
  exec_syscall_retl (ks_set_reg ks p n v) p po b upd =
  exec_syscall_retl ks p po b (upd ∘ <[n := v]>).
Proof.
  intros Hn. unfold exec_syscall_retl, ks_set_reg.
  barocq_simpl "records" goal.
  rewrite ptable_get_alter.
  destruct (ptable_get p (kptable ks)) as [proc|]; [|done]. cbn.
  barocq_simpl "records" goal.
  assert (Hlen : length (<[n:=v]> (pregs proc)) = length (pregs proc)) by apply length_insert.
  rewrite Hlen.
  assert (Hpc : <[n:=v]> (pregs proc) !!! 0 = pregs proc !!! 0).
  { apply list_lookup_total_insert_ne. intros ->. apply Hn. reflexivity. }
  rewrite Hpc.
  case_decide; [done|].
  rewrite ptable_set_alter. reflexivity.
Qed.

(** A slot argument above the number of PMP entries is refused. *)
Lemma word2pmpreg_opt_large (reg : int64) :
  PMP_CNT < w2n reg -> word2pmpreg_opt reg = None.
Proof.
  intros Hreg. unfold word2pmpreg_opt, word2pmpreg.
  assert (Hnz : reg <> Int64.zero) by (intros ->; change (w2n Int64.zero) with 0 in Hreg; lia).
  rewrite decide_False by done.
  change int64_to_nat with w2n.
  unfold PMP_CNT in Hreg.
  rewrite w2n_sub by (change (Int64.unsigned Int64.one) with 1%Z; unfold w2n in *; lia).
  change (w2n Int64.one) with 1.
  rewrite decide_False by (unfold PMP_CNT; lia). done.
Qed.

(** ** Result registers

The specification writes the result registers in the epilogue, the concrete
code one at a time before it, [a1] first. *)

Lemma retl_ext ks p po b u1 u2 :
  (forall r, u1 r = u2 r) ->
  exec_syscall_retl ks p po b u1 = exec_syscall_retl ks p po b u2.
Proof.
  intros H. unfold exec_syscall_retl.
  destruct (ptable_get p (kptable ks)); [|done]. by rewrite !H.
Qed.

Lemma insert_reverse3 {A} (l : list A) a b c x y z :
  a <> b -> a <> c -> b <> c ->
  <[a := x]> (<[b := y]> (<[c := z]> l)) = <[c := z]> (<[b := y]> (<[a := x]> l)).
Proof.
  intros Hab Hac Hbc.
  rewrite (list_insert_insert_ne _ a b), (list_insert_insert_ne _ a c), (list_insert_insert_ne _ b c) by done.
  reflexivity.
Qed.

Lemma ret2_set ks p b a0 a1 :
  exec_syscall_ret2 ks p b a0 a1 = exec_syscall_ret1 (ks_set_reg ks p reg_a1 a1) p b a0.
Proof. unfold exec_syscall_ret2, exec_syscall_ret1. by rewrite retl_set_reg. Qed.

Lemma ret3_set ks p b a0 a1 a2 :
  exec_syscall_ret3 ks p b a0 a1 a2 =
  exec_syscall_ret1 (ks_set_reg (ks_set_reg ks p reg_a1 a1) p reg_a2 a2) p b a0.
Proof.
  unfold exec_syscall_ret3, exec_syscall_ret1.
  rewrite !retl_set_reg by done. apply retl_ext; intros r. unfold compose. f_equal.
  apply list_insert_insert_ne. done.
Qed.

Lemma ret4_set ks p b a0 a1 a2 a3 :
  exec_syscall_ret4 ks p b a0 a1 a2 a3 =
  exec_syscall_ret1
    (ks_set_reg (ks_set_reg (ks_set_reg ks p reg_a1 a1) p reg_a2 a2) p reg_a3 a3) p b a0.
Proof.
  unfold exec_syscall_ret4, exec_syscall_ret1.
  rewrite !retl_set_reg by done. apply retl_ext; intros r. unfold compose. f_equal.
  apply insert_reverse3; done.
Qed.

Lemma proc_set_reg_length n v q :
  length (proc_set_reg n v q).(types_proc_t_regs) = length q.(types_proc_t_regs).
Proof. apply length_insert. Qed.

(** A permission argument of three bits, on its low byte and on the masked
word. *)
Lemma and_7_low_byte (x : int64) :
  int64_to_byte x &₈ Byte.repr 7 = int64_to_byte x ->
  Int64.and (Int64.and x (Int64.repr 255)) (Int64.repr 7) = Int64.and x (Int64.repr 255).
Proof.
  intros E. apply Int64.same_bits_eq; intros k Hk. change Int64.zwordsize with 64%Z in Hk.
  rewrite !Int64.bits_and, testbit_255 by (change Int64.zwordsize with 64%Z; lia).
  destruct (decide (k < 8)%Z) as [Hlt|Hge].
  - rewrite bool_decide_eq_true_2 by lia.
    apply (f_equal (fun c => Byte.testbit c k)) in E.
    rewrite Byte.bits_and, int64_to_byte_testbit in E by (change Byte.zwordsize with 8%Z; lia).
    assert (H7 : Int64.testbit (Int64.repr 7) k = Byte.testbit (Byte.repr 7) k).
    { assert (Hk' : (k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7)%Z) by lia.
      intuition subst; reflexivity. }
    rewrite H7, andb_true_r. exact E.
  - rewrite bool_decide_eq_false_2 by lia. by rewrite andb_false_r, andb_false_l.
Qed.

(** ** The arms

For a syscall made by the process [p], with identifier [ob], in a state of the
invariant, where the handler has reset [reload]. *)

Section Arms.

Context (kb : Types_kstate) (ob : int64) (p : nat).
Hypothesis Hinv : kinv kb.
Hypothesis Hob : pid_abs ob = Some p.
Hypothesis Hact : kb.(types_kstate_active_pid) = ob.
Hypothesis Hrel : kb.(types_kstate_reload) = false.

(** An arm that keeps the caller running: the epilogue is [exec_syscall_ret1]. *)
Lemma sys_finish_same kb' b :
  kb'.(types_kstate_active_pid) = ob -> kb'.(types_kstate_reload) = b ->
  sys_finish ob p kb' = exec_syscall_ret1 (kabs kb') p b kb'.(types_kstate_errcode).
Proof.
  intros Ha Hb. unfold sys_finish. rewrite Ha, Int64.eq_true, Hb, Hob. reflexivity.
Qed.

Lemma sys_of_refines m a : refines kb m a -> sys_refines ob p m (exec_syscall_finish p a).
Proof.
  intros H. eapply wp_mono; [exact H|]. intros kb' (-> & Hr & Ha & Hl). split; [|done].
  rewrite (sys_finish_same _ false) by congruence. reflexivity.
Qed.

(** An arm that only sets the error code. *)
Lemma sys_err e :
  sys_refines ob p (ret (kb <| types_kstate_errcode := e |>))
    (exec_syscall_ret1 (kabs kb) p false e).
Proof.
  apply wp_ret. split.
  - rewrite (sys_finish_same _ false) by done. reflexivity.
  - apply repr_wf_set_errcode, Hinv.
Qed.

(** *** Calls that do not branch on the arguments *)

Theorem syscall_pid_get_refine :
  sys_refines ob p (ret (Syscall_pid_get kb ob)) (exec_syscall_pid_get (kabs kb) p).
Proof.
  unfold exec_syscall_pid_get, err_success.
  assert (E : nat_to_int64 (S p) = I64.of_u64 ob).
  { rewrite I64_of_u64_id. pose proof (id_abs_word ob) as W. rewrite Hob in W. exact W. }
  rewrite E. apply sys_err.
Qed.

Theorem syscall_sync_refine :
  sys_refines ob p (ret (Syscall_sync kb)) (exec_syscall_sync (kabs kb) p).
Proof.
  apply wp_ret. split.
  - rewrite (sys_finish_same _ true) by done. reflexivity.
  - apply repr_wf_set_errcode, repr_wf_set_reload, Hinv.
Qed.

Theorem syscall_yield_refine :
  sys_refines ob p (ret (Syscall_yield kb)) (exec_syscall_yield (kabs kb) p).
Proof.
  apply wp_ret. split.
  - unfold sys_finish. cbn [Syscall_yield].
    assert (Hz : ob <> Int64.zero) by (eapply id_abs_Some_nonzero; exact Hob).
    unfold Syscall_yield. barocq_simpl "records" goal.
    rewrite Int64.eq_false by (intros E; apply Hz; symmetry; exact E).
    rewrite Hrel. reflexivity.
  - apply repr_wf_set_errcode, repr_wf_set_active_pid, Hinv.
Qed.

(** *** Operations with a refinement *)

Theorem syscall_mon_delete_refine i :
  sys_refines ob p (Mon_delete kb ob i) (exec_syscall_mon_delete (kabs kb) p i).
Proof. exact (sys_of_refines _ _ (mon_delete_refine kb p ob _ i Hinv Hob eq_refl)). Qed.

Theorem syscall_mon_derive_refine i cs :
  sys_refines ob p (Mon_derive kb ob i cs) (exec_syscall_mon_derive (kabs kb) p i cs).
Proof. exact (sys_of_refines _ _ (mon_derive_refine kb p ob _ i _ cs Hinv Hob eq_refl eq_refl)). Qed.

Theorem syscall_mon_revoke_refine i :
  sys_refines ob p (Mon_revoke kb ob i) (exec_syscall_mon_revoke (kabs kb) p i).
Proof. exact (sys_of_refines _ _ (mon_revoke_refine kb p ob _ i Hinv Hob eq_refl)). Qed.

Theorem syscall_tsl_delete_refine i :
  sys_refines ob p (Tsl_delete kb ob i) (exec_syscall_tsl_delete (kabs kb) p i).
Proof. exact (sys_of_refines _ _ (tsl_delete_refine kb p ob _ i Hinv Hob eq_refl)). Qed.

Theorem syscall_tsl_derive_refine i cs ts :
  sys_refines ob p (Tsl_derive kb ob i cs ts) (exec_syscall_tsl_derive (kabs kb) p i cs ts).
Proof. exact (sys_of_refines _ _ (tsl_derive_refine kb p ob _ i _ cs _ ts Hinv Hob eq_refl eq_refl eq_refl)). Qed.

Theorem syscall_tsl_revoke_refine i :
  sys_refines ob p (Tsl_revoke kb ob i) (exec_syscall_tsl_revoke (kabs kb) p i).
Proof. exact (sys_of_refines _ _ (tsl_revoke_refine kb p ob _ i Hinv Hob eq_refl)). Qed.

Theorem syscall_mem_delete_refine i :
  sys_refines ob p (Mem_delete kb ob i) (exec_syscall_mem_delete (kabs kb) p i).
Proof. exact (sys_of_refines _ _ (mem_delete_refine kb p ob _ i Hinv Hob eq_refl)). Qed.

Theorem syscall_mem_revoke_refine i :
  sys_refines ob p (Mem_revoke kb ob i) (exec_syscall_mem_revoke (kabs kb) p i).
Proof. exact (sys_of_refines _ _ (mem_revoke_refine kb p ob _ i Hinv Hob eq_refl)). Qed.

Theorem syscall_mon_suspend_refine i b :
  sys_refines ob p (Mon_suspend kb ob i (Int64.cmpu Integers.Cne b (Int64.repr 0)))
    (exec_syscall_mon_suspend (kabs kb) p i b).
Proof.
  assert (E : forall d : Decision (b <> Int64.zero),
             @bool_decide _ d = Int64.cmpu Integers.Cne b (Int64.repr 0)).
  { intros d. rewrite cmpu_ne_eq, eq_dec_bool. change (Int64.repr 0) with Int64.zero.
    rewrite <- bool_decide_not. apply bool_decide_ext. done. }
  unfold exec_syscall_mon_suspend. rewrite E.
  exact (sys_of_refines _ _ (mon_suspend_refine kb p ob _ i _ Hinv Hob eq_refl)).
Qed.

(** *** Calls through a monitor capability *)

(** The arms that first read the process controlled by capability [i]. *)
Lemma sys_mon_target i (f : int64 -> option Types_kstate)
    (g : cap_t mon_t -> option (kernel_t * option nat * bool)) :
  (forall t c, pid_abs t = Some c.(cdata).(mpid) ->
     cap_owner_get (kmon_tbl (kabs kb)) p (w2n i) = Some c ->
     sys_refines ob p (f t) (g c)) ->
  sys_refines ob p
    (let* t := Mon_get_pid kb ob i in
     if Int64.eq t Types_invalid_pid
     then ret (kb <| types_kstate_errcode := Error_invalid_access |>)
     else f t)
    (match cap_owner_get (kmon_tbl (kabs kb)) p (w2n i) with
     | None => exec_syscall_ret1 (kabs kb) p false err_invalid_access
     | Some ci => g ci
     end).
Proof.
  intros Hf. unfold sys_refines.
  pose proof (kinv_mon_wf _ Hinv) as Hwf.
  wp_apply (Mon_get_pid_spec _ _ _ i Hwf Hob).
  rewrite kabs_kmon_tbl in *.
  destruct (cap_owner_get (mon_table_abs (types_kstate_mon_table kb)) p (w2n i)) as [c|] eqn:Hc.
  - destruct Hpost as (v & Hv & Hva & ->).
    destruct (mon_target _ _ _ _ Hinv Hv Hva) as (Htarget & _).
    apply wp_if_false.
    + apply Int64.eq_false. eapply id_abs_Some_nonzero. exact Htarget.
    + by apply Hf.
  - subst r. apply wp_if_true; [reflexivity|]. exact (sys_err _).
Qed.

Theorem syscall_mon_grant_refine i j :
  sys_refines ob p (Syscall_mon_grant kb ob i j) (exec_syscall_mon_grant (kabs kb) p i j).
Proof.
  exact (sys_mon_target i (fun t => Mon_transfer kb ob j t)
    (fun ci => let '(ks', err) := exec_mon_transfer (kabs kb) p (w2n j) ci.(cdata).(mpid) in
               exec_syscall_ret1 ks' p false err)
    (fun t c Ht _ => sys_of_refines _ _ (mon_transfer_refine kb p ob _ j _ t Hinv Hob eq_refl Ht))).
Qed.

Theorem syscall_tsl_grant_refine i j :
  sys_refines ob p (Syscall_tsl_grant kb ob i j) (exec_syscall_tsl_grant (kabs kb) p i j).
Proof.
  exact (sys_mon_target i (fun t => Tsl_transfer kb ob j t)
    (fun ci => let '(ks', err) := exec_tsl_transfer (kabs kb) p (w2n j) ci.(cdata).(mpid) in
               exec_syscall_ret1 ks' p false err)
    (fun t c Ht _ => sys_of_refines _ _ (tsl_transfer_refine kb p ob _ j _ t Hinv Hob eq_refl Ht))).
Qed.

Theorem syscall_mem_grant_refine i j :
  sys_refines ob p (Syscall_mem_grant kb ob i j) (exec_syscall_mem_grant (kabs kb) p i j).
Proof.
  exact (sys_mon_target i (fun t => Mem_transfer kb ob j t)
    (fun ci => exec_syscall_finish p (exec_mem_transfer (kabs kb) p (w2n j) ci.(cdata).(mpid)))
    (fun t c Ht _ => sys_of_refines _ _ (mem_transfer_refine kb p ob _ j _ t Hinv Hob eq_refl Ht))).
Qed.

(** *** PMP set *)

Lemma sys_mem_set own ownb i reg conf :
  pid_abs ownb = Some own ->
  sys_refines ob p
    (if Int64.cmpu Integers.Cgt reg Config_max_pmp_slot
     then ret (kb <| types_kstate_errcode := Error_invalid_argument |>)
     else Mem_pmp_set kb ownb i reg conf)
    (match word2pmpreg_opt reg with
     | None => exec_syscall_ret1 (kabs kb) p false err_invalid_argument
     | Some pmpreg =>
         exec_syscall_finish p (exec_mem_pmp_set (kabs kb) own (w2n i) pmpreg (pmpconf_unpack conf))
     end).
Proof.
  intros Hown.
  destruct (Int64.cmpu Integers.Cgt reg Config_max_pmp_slot) eqn:Hc;
    rewrite cmpu_gt_nat in Hc; change (w2n Config_max_pmp_slot) with 8 in Hc.
  - apply bool_decide_eq_true_1 in Hc.
    rewrite word2pmpreg_opt_large by (unfold PMP_CNT; lia). exact (sys_err _).
  - apply bool_decide_eq_false_1 in Hc.
    assert (Hreg : w2n reg <= PMP_CNT) by (unfold PMP_CNT; lia).
    rewrite word2pmpreg_opt_slot by done.
    exact (sys_of_refines _ _ (mem_pmp_set_refine kb own ownb _ i reg conf Hinv Hown eq_refl Hreg)).
Qed.

Theorem syscall_mem_set_refine i reg conf :
  sys_refines ob p (Syscall_mem_set kb ob i reg conf) (exec_syscall_mem_set (kabs kb) p i reg conf).
Proof. exact (sys_mem_set p ob i reg conf Hob). Qed.

Theorem syscall_mon_mem_set_refine i j reg conf :
  sys_refines ob p (Syscall_mon_mem_set kb ob i j reg conf)
    (exec_syscall_mon_mem_set (kabs kb) p i j reg conf).
Proof.
  exact (sys_mon_target i _
    (fun ci => match word2pmpreg_opt reg with
               | None => exec_syscall_ret1 (kabs kb) p false err_invalid_argument
               | Some pmpreg =>
                   exec_syscall_finish p
                     (exec_mem_pmp_set (kabs kb) ci.(cdata).(mpid) (w2n j) pmpreg (pmpconf_unpack conf))
               end)
    (fun t c Ht _ => sys_mem_set c.(cdata).(mpid) t j reg conf Ht)).
Qed.

(** *** Registers of a monitored process *)

Lemma cmpu_reg_cnt reg :
  Int64.cmpu Integers.Cle (nat_to_int64 REG_CNT) reg = Int64.cmpu Integers.Cge reg Config_num_regs.
Proof. reflexivity. Qed.

Theorem syscall_mon_reg_set_refine i reg v :
  sys_refines ob p (Syscall_mon_reg_set kb ob i reg v) (exec_syscall_mon_reg_set (kabs kb) p i reg v).
Proof.
  unfold Syscall_mon_reg_set, exec_syscall_mon_reg_set. cbv zeta. rewrite cmpu_reg_cnt.
  destruct (Int64.cmpu Integers.Cge reg Config_num_regs) eqn:Hc.
  - exact (sys_err _).
  - rewrite cmpu_ge_nat in Hc. apply bool_decide_eq_false_1 in Hc.
    change (w2n Config_num_regs) with 32 in Hc.
    assert (Hreg : w2n reg < REG_CNT) by (unfold REG_CNT; lia).
    exact (sys_of_refines _ _ (mon_reg_set_refine kb p ob _ i reg v Hinv Hob eq_refl Hreg)).
Qed.

(** *** Memory derive *)

Theorem syscall_mem_derive_refine i cs b s perm :
  sys_refines ob p (Syscall_mem_derive kb ob i cs b s perm)
    (exec_syscall_mem_derive (kabs kb) p i cs b s perm).
Proof.
  unfold Syscall_mem_derive, exec_syscall_mem_derive. cbv zeta.
  destruct (Int64.cmpu Integers.Cne (Int64.and (Int64.and perm (Int64.repr 255)) (Int64.repr 7))
              (Int64.and perm (Int64.repr 255))) eqn:Hc;
    rewrite cmpu_ne_eq, eq_dec_bool in Hc.
  - apply negb_true_iff, bool_decide_eq_false_1 in Hc.
    rewrite decide_True; [exact (sys_err _)|].
    intros E. apply Hc. by apply and_7_low_byte.
  - apply negb_false_iff, bool_decide_eq_true_1 in Hc.
    rewrite decide_False.
    2: { intros []. apply (f_equal int64_to_byte) in Hc.
         by rewrite int64_to_byte_and, int64_to_byte_and_255, int64_to_byte_repr in Hc by lia. }
    rewrite <- (int64_to_byte_and_255 perm).
    exact (sys_of_refines _ _ (mem_derive_refine kb p ob _ i _ cs _ b _ s _ _
             Hinv Hob eq_refl eq_refl eq_refl eq_refl Hc eq_refl)).
Qed.

(** *** Arms writing result registers

The caller exists, with all its registers. *)

Context (pr : Types_proc_t).
Hypothesis Hpr : kb.(types_kstate_procs) !! p = Some pr.
Hypothesis Hregs : length pr.(types_proc_t_regs) = REG_CNT.

Lemma Hpr1 v : (kset_reg kb p reg_a1 v).(types_kstate_procs) !! p = Some (proc_set_reg reg_a1 v pr).
Proof. by apply kset_reg_lookup. Qed.

Lemma Hpr2 v w :
  (kset_reg (kset_reg kb p reg_a1 v) p reg_a2 w).(types_kstate_procs) !! p =
  Some (proc_set_reg reg_a2 w (proc_set_reg reg_a1 v pr)).
Proof. by apply kset_reg_lookup, Hpr1. Qed.

Lemma sys_ret2_set e v :
  exec_syscall_ret2 (kabs kb) p false e v =
    sys_finish ob p (kset_reg kb p reg_a1 v <| types_kstate_errcode := e |>) /\
  repr_wf (kset_reg kb p reg_a1 v <| types_kstate_errcode := e |>).
Proof.
  split.
  - rewrite (sys_finish_same _ false) by done. rewrite kabs_set_types_kstate_errcode.
    rewrite (kabs_kset_reg _ _ _ _ _ Hpr). apply ret2_set.
  - apply repr_wf_set_errcode. apply (repr_wf_kset_reg _ _ _ _ _ Hpr), Hinv.
Qed.

Lemma sys_ret3_set e v w :
  exec_syscall_ret3 (kabs kb) p false e v w =
    sys_finish ob p (kset_reg (kset_reg kb p reg_a1 v) p reg_a2 w <| types_kstate_errcode := e |>) /\
  repr_wf (kset_reg (kset_reg kb p reg_a1 v) p reg_a2 w <| types_kstate_errcode := e |>).
Proof.
  split.
  - rewrite (sys_finish_same _ false) by done. rewrite kabs_set_types_kstate_errcode.
    rewrite (kabs_kset_reg _ _ _ _ _ (Hpr1 v)), (kabs_kset_reg _ _ _ _ _ Hpr). apply ret3_set.
  - apply repr_wf_set_errcode.
    apply (repr_wf_kset_reg _ _ _ _ _ (Hpr1 v)), (repr_wf_kset_reg _ _ _ _ _ Hpr), Hinv.
Qed.

Lemma sys_ret4_set e v w x :
  exec_syscall_ret4 (kabs kb) p false e v w x =
    sys_finish ob p (kset_reg (kset_reg (kset_reg kb p reg_a1 v) p reg_a2 w) p reg_a3 x
                       <| types_kstate_errcode := e |>) /\
  repr_wf (kset_reg (kset_reg (kset_reg kb p reg_a1 v) p reg_a2 w) p reg_a3 x
             <| types_kstate_errcode := e |>).
Proof.
  split.
  - rewrite (sys_finish_same _ false) by done. rewrite kabs_set_types_kstate_errcode.
    rewrite (kabs_kset_reg _ _ _ _ _ (Hpr2 v w)), (kabs_kset_reg _ _ _ _ _ (Hpr1 v)),
      (kabs_kset_reg _ _ _ _ _ Hpr). apply ret4_set.
  - apply repr_wf_set_errcode.
    apply (repr_wf_kset_reg _ _ _ _ _ (Hpr2 v w)), (repr_wf_kset_reg _ _ _ _ _ (Hpr1 v)),
      (repr_wf_kset_reg _ _ _ _ _ Hpr), Hinv.
Qed.

Ltac reg_in_range := rewrite ?proc_set_reg_length, Hregs; compute; lia.

Lemma sys_ret2_arm e v :
  wp (let* ks := Proc_set_reg kb ob Types_Reg_a1 v in
      ret (ks <| types_kstate_errcode := e |>))
     (fun kb' => exec_syscall_ret2 (kabs kb) p false e v = sys_finish ob p kb' /\ repr_wf kb').
Proof.
  apply wp_bind. eapply wp_mono;
    [apply (Proc_set_reg_kset kb ob p pr _ v Hob Hpr); reg_in_range |].
  intros ? ->. apply wp_ret. exact (sys_ret2_set e v).
Qed.

Lemma sys_ret3_arm e v w :
  wp (let* ks := Proc_set_reg kb ob Types_Reg_a1 v in
      let* ks := Proc_set_reg ks ob Types_Reg_a2 w in
      ret (ks <| types_kstate_errcode := e |>))
     (fun kb' => exec_syscall_ret3 (kabs kb) p false e v w = sys_finish ob p kb' /\ repr_wf kb').
Proof.
  apply wp_bind. eapply wp_mono;
    [apply (Proc_set_reg_kset kb ob p pr _ v Hob Hpr); reg_in_range |].
  intros ? ->. apply wp_bind. eapply wp_mono;
    [apply (Proc_set_reg_kset _ ob p _ _ w Hob (Hpr1 v)); reg_in_range |].
  intros ? ->. apply wp_ret. exact (sys_ret3_set e v w).
Qed.

Lemma sys_ret4_arm e v w x :
  wp (let* ks := Proc_set_reg kb ob Types_Reg_a1 v in
      let* ks := Proc_set_reg ks ob Types_Reg_a2 w in
      let* ks := Proc_set_reg ks ob Types_Reg_a3 x in
      ret (ks <| types_kstate_errcode := e |>))
     (fun kb' => exec_syscall_ret4 (kabs kb) p false e v w x = sys_finish ob p kb' /\ repr_wf kb').
Proof.
  apply wp_bind. eapply wp_mono;
    [apply (Proc_set_reg_kset kb ob p pr _ v Hob Hpr); reg_in_range |].
  intros ? ->. apply wp_bind. eapply wp_mono;
    [apply (Proc_set_reg_kset _ ob p _ _ w Hob (Hpr1 v)); reg_in_range |].
  intros ? ->. apply wp_bind. eapply wp_mono;
    [apply (Proc_set_reg_kset _ ob p _ _ x Hob (Hpr2 v w)); reg_in_range |].
  intros ? ->. apply wp_ret. exact (sys_ret4_set e v w x).
Qed.

(** *** Introspection *)

Theorem syscall_mon_introspect_refine i j :
  sys_refines ob p (Syscall_mon_introspect kb ob i j) (exec_syscall_mon_introspect (kabs kb) p i j).
Proof.
  unfold sys_refines, Syscall_mon_introspect, exec_syscall_mon_introspect, exec_mon_introspect.
  change int64_to_nat with w2n. cbv zeta. rewrite kabs_kmon_tbl.
  pose proof (kinv_mon_wf _ Hinv) as Hwf.
  wp_apply (Mon_introspect_check_spec _ _ _ i j Hwf Hob).
  destruct (cap_owner_get (mon_table_abs (types_kstate_mon_table kb)) p (w2n i)) as [c|].
  2: { subst r. apply wp_if_true; [reflexivity|]. exact (sys_ret2_arm _ _). }
  destruct (decide (w2n i <= w2n j /\ w2n j < w2n i + csize c)) as [Hd|Hd].
  2: { subst r. apply wp_if_true; [reflexivity|]. exact (sys_ret2_arm _ _). }
  destruct Hpost as [-> Hlt]. apply wp_if_false; [reflexivity|].
  destruct (lookup_lt_is_Some_2 _ _ Hlt) as [v Hv].
  pose proof (proj1 Hinv) as Hrepr.
  wp_apply (Mon_introspect_raw_spec _ j v Hv (repr_wf_mon _ Hrepr)
              (Forall_lookup_1 _ _ _ _ (repr_wf_mon_cap _ Hrepr) Hv)).
  subst r. rewrite cap_get_abs, Hv. cbn [fmap option_fmap option_map].
  destruct (mon_abs v); exact (sys_ret2_arm _ _).
Qed.

Theorem syscall_tsl_introspect_refine i j :
  sys_refines ob p (Syscall_tsl_introspect kb ob i j) (exec_syscall_tsl_introspect (kabs kb) p i j).
Proof.
  unfold sys_refines, Syscall_tsl_introspect, exec_syscall_tsl_introspect, exec_tsl_introspect.
  change int64_to_nat with w2n. cbv zeta. rewrite kabs_ktsl_tbl.
  pose proof (kinv_tsl_wf _ Hinv) as Hwf.
  wp_apply (Tsl_introspect_check_spec _ _ _ i j Hwf Hob).
  destruct (cap_owner_get (tsl_table_abs (types_kstate_tsl_table kb)) p (w2n i)) as [c|].
  2: { subst r. apply wp_if_true; [reflexivity|]. exact (sys_ret3_arm _ _ _). }
  destruct (decide (w2n i <= w2n j /\ w2n j < w2n i + csize c)) as [Hd|Hd].
  2: { subst r. apply wp_if_true; [reflexivity|]. exact (sys_ret3_arm _ _ _). }
  destruct Hpost as [-> Hlt]. apply wp_if_false; [reflexivity|].
  destruct (lookup_lt_is_Some_2 _ _ Hlt) as [v Hv].
  pose proof (proj1 Hinv) as Hrepr.
  wp_apply (Tsl_introspect_raw0_spec _ j v Hv (repr_wf_tsl _ Hrepr)).
  wp_apply (Tsl_introspect_raw1_spec _ j v Hv (repr_wf_tsl _ Hrepr)).
  subst r r0. rewrite cap_get_abs, Hv. cbn [fmap option_fmap option_map].
  destruct (tsl_abs v); exact (sys_ret3_arm _ _ _).
Qed.

Theorem syscall_mem_introspect_refine i j :
  sys_refines ob p (Syscall_mem_introspect kb ob i j) (exec_syscall_mem_introspect (kabs kb) p i j).
Proof.
  unfold sys_refines, Syscall_mem_introspect, exec_syscall_mem_introspect, exec_mem_introspect.
  change int64_to_nat with w2n. cbv zeta. rewrite kabs_kmem_tbl.
  pose proof (kinv_mem_wf _ Hinv) as Hwf.
  wp_apply (Mem_introspect_check_spec _ _ _ i j Hwf Hob).
  destruct (cap_owner_get (mem_table_abs (types_kstate_mem_table kb)) p (w2n i)) as [c|].
  2: { subst r. apply wp_if_true; [reflexivity|]. exact (sys_ret4_arm _ _ _ _). }
  destruct (decide (w2n i <= w2n j /\ w2n j < w2n i + csize c)) as [Hd|Hd].
  2: { subst r. apply wp_if_true; [reflexivity|]. exact (sys_ret4_arm _ _ _ _). }
  destruct Hpost as [-> Hlt]. apply wp_if_false; [reflexivity|].
  destruct (lookup_lt_is_Some_2 _ _ Hlt) as [v Hv].
  pose proof (proj1 Hinv) as Hrepr.
  wp_apply (Mem_introspect_raw_spec _ j v Hv (repr_wf_mem _ Hrepr)
              (Forall_lookup_1 _ _ _ _ (repr_wf_mem_cap _ Hrepr) Hv)).
  wp_apply (Mem_introspect_base_spec _ j v Hv (repr_wf_mem _ Hrepr)).
  wp_apply (Mem_introspect_size_spec _ j v Hv (repr_wf_mem _ Hrepr)).
  subst r r0 r1. rewrite cap_get_abs, Hv. cbn [fmap option_fmap option_map].
  destruct (mem_abs v); exact (sys_ret4_arm _ _ _ _).
Qed.

(** *** Reading a register of a monitored process *)

Theorem syscall_mon_reg_get_refine i reg :
  sys_refines ob p (Syscall_mon_reg_get kb ob i reg) (exec_syscall_mon_reg_get (kabs kb) p i reg).
Proof.
  unfold sys_refines, Syscall_mon_reg_get, exec_syscall_mon_reg_get. cbv zeta. rewrite cmpu_reg_cnt.
  destruct (Int64.cmpu Integers.Cge reg Config_num_regs) eqn:Hc.
  { exact (sys_err _). }
  rewrite cmpu_ge_nat in Hc. apply bool_decide_eq_false_1 in Hc.
  change (w2n Config_num_regs) with 32 in Hc.
  kinv_facts Hinv. unfold Mon_reg_get_check, exec_mon_reg_get. change int64_to_nat with w2n.
  wp_apply (Mon_valid_access_spec _ _ _ i Hmon_wf Hob).
  all: rewrite kabs_kmon_tbl, Hpost; cbn [negb].
  2: { apply wp_ret. apply wp_if_true; [reflexivity|]. exact (sys_ret2_arm _ _). }
  destruct (mon_target _ _ _ _ Hinv Hpost0 Hpost1) as (Htarget & q & Hq & Hqregs & _).
  rewrite kabs_kptable, (ptable_get_abs _ _ _ Hq). cbv iota.
  rewrite proc_abs_pregs, decide_False by (intros Hne; apply Hne; exact Hqregs).
  wp_step. wp_step.
  wp_apply (Proc_is_busy_spec kb _ _ q Htarget Hq).
  - apply wp_ret. apply wp_if_true; [reflexivity|]. rewrite <- Hpost2. exact (sys_ret2_arm _ _).
  - apply wp_ret. apply wp_if_false; [reflexivity|].
    rewrite <- Hpost2. wp_step. wp_step. wp_step.
    wp_apply (Proc_get_reg_idx_spec kb _ _ q Htarget Hq reg ltac:(rewrite Hqregs; unfold REG_CNT; lia)).
    assert (E : proc_reg_get (proc_abs q) (w2n reg) = r).
    { unfold proc_reg_get. rewrite proc_abs_pregs. by apply list_lookup_total_correct. }
    rewrite E. exact (sys_ret2_arm _ _).
Qed.

(** *** Yield to a monitored process

The caller is running, so it cannot be the process it yields to. *)

Hypothesis Hbusy : proc_busy_get (proc_abs pr) = true.

Theorem syscall_mon_yield_refine i :
  sys_refines ob p (Mon_yield kb ob i) (exec_syscall_mon_yield (kabs kb) p i).
Proof.
  unfold sys_refines, Mon_yield, exec_syscall_mon_yield. change int64_to_nat with w2n. cbv zeta.
  kinv_facts Hinv.
  wp_apply (Mon_valid_access_spec _ _ _ i Hmon_wf Hob).
  all: rewrite kabs_kmon_tbl, Hpost; cbn [negb].
  2: { exact (sys_err _). }
  destruct (mon_target _ _ _ _ Hinv Hpost0 Hpost1) as (Htarget & q & Hq & Hqregs & _).
  rewrite kabs_kptable, decide_True.
  2: { rewrite array_abs_length. by eapply lookup_lt_Some. }
  rewrite (ptable_get_abs _ _ _ Hq). cbv iota.
  wp_step. wp_step. wp_step. wp_step.
  wp_apply (Proc_can_acquire_spec kb _ _ q Htarget Hq).
  2: { assert (HX : (proc_busy_get (proc_abs q) || proc_suspend_get (proc_abs q))%bool = true)
         by (destruct (_ || _)%bool; done).
       rewrite HX. exact (sys_err _). }
  assert (HX : (proc_busy_get (proc_abs q) || proc_suspend_get (proc_abs q))%bool = false)
    by (destruct (_ || _)%bool; done).
  rewrite HX. cbn [negb]. cbv iota.
  rewrite (ptable_busy_upd_true_abs _ _ _ Hq). cbv iota.
  assert (Hne : types_mon_t_pid x <> ob).
  { intros E. rewrite E, Hob in Htarget. injection Htarget as Hm.
    rewrite <- Hm, Hpr in Hq. injection Hq as <-. rewrite Hbusy in HX. done. }
  wp_apply (Proc_acquire_spec kb _ _ q Htarget Hq). subst r. apply wp_ret.
  split.
  - unfold sys_finish, exec_release.
    barocq_simpl "records" goal.
    rewrite Int64.eq_false by exact Hne. rewrite Htarget.
    barocq_simpl "abs" goal. barocq_simpl "records" goal.
    destruct (ptable_busy_upd p false _); reflexivity.
  - repr_finish.
Qed.

(** *** Invalid syscalls *)

Theorem syscall_invalid_refine :
  sys_refines ob p (ret (kb <| types_kstate_errcode := Error_invalid_syscall |>))
    (exec_syscall_invalid (kabs kb) p).
Proof. exact (sys_err _). Qed.

End Arms.
