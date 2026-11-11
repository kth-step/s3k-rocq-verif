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

(** ** Result registers, from the writes of the arms

An arm writes the result registers with [Proc_set_reg], whose specification
gives the abstract table as [ptable_reg_upd] of the previous one. Such a write
before the epilogue is part of the update of the registers of the epilogue. *)
Lemma retl_reg_upd ks T T' p n v po b upd :
  ptable_reg_upd p n v T = Some T' -> n <> reg_pc ->
  exec_syscall_retl (ks <| kptable := T' |>) p po b upd =
  exec_syscall_retl (ks <| kptable := T |>) p po b (upd ∘ <[n := v]>).
Proof.
  intros H Hn. unfold ptable_reg_upd in H.
  destruct (ptable_get p T) as [proc|] eqn:Hg; [|done].
  case_decide as Hlt; [|done]. injection H as <-.
  assert (Hp : p < length T) by (unfold ptable_get in Hg; by eapply lookup_lt_Some).
  unfold exec_syscall_retl, ptable_get, ptable_set in *. destruct ks. cbn.
  rewrite list_lookup_insert_eq, Hg by done.
  unfold proc_reg_set. destruct proc as [regs pmp st]. cbn in *. rewrite length_insert.
  assert (Hpc : <[n:=v]> regs !!! 0 = regs !!! 0).
  { apply list_lookup_total_insert_ne. intros E. apply Hn. lia. }
  rewrite Hpc. case_decide; [done|].
  rewrite list_insert_insert_eq. reflexivity.
Qed.

Lemma retl_eq ks1 ks2 p po b u1 u2 :
  ks1 = ks2 -> (forall r, u1 r = u2 r) ->
  exec_syscall_retl ks1 p po b u1 = exec_syscall_retl ks2 p po b u2.
Proof.
  intros <- H. unfold exec_syscall_retl.
  destruct (ptable_get p (kptable ks1)); [|done]. by rewrite !H.
Qed.

(** Two updates of the registers writing the same values at distinct
registers, in any order. *)
Ltac regs_eq :=
  intros ?r; unfold compose; apply list_eq; intros ?k;
  rewrite !list_lookup_insert, ?length_insert;
  cbv beta iota delta [reg_a0 reg_a1 reg_a2 reg_a3 reg_t2num reg_abs];
  repeat case_decide; first [reflexivity | lia].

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

Lemma Hplt : p < PROC_CNT.
Proof. pose proof (lookup_lt_Some _ _ _ Hpr). by rewrite (repr_wf_nprocs _ (proj1 Hinv)) in *. Qed.

(** An arm that writes result registers and sets the error code: the writes,
specified by [Proc_set_reg_spec], are the update of the registers of the
epilogue ([retl_reg_upd]), in another order. *)
Ltac sys_ret_finish :=
  split; [| repr_finish];
  rewrite (sys_finish_same _ false) by (barocq_simpl "records" goal; done);
  unfold exec_syscall_ret1, exec_syscall_ret2, exec_syscall_ret3, exec_syscall_ret4;
  barocq_simpl "abs" goal; barocq_simpl "records";
  repeat match goal with
  | H : ptable_reg_upd _ _ _ _ = Some ?T' |- context[?ks <| kptable := ?T' |>] =>
    rewrite (retl_reg_upd ks _ _ _ _ _ _ _ _ H) by done
  end;
  apply retl_eq; [reflexivity | regs_eq].

Ltac sys_ret :=
  pose proof (proj1 Hinv); pose proof (repr_wf_procs_wf _ (proj1 Hinv)); pose proof Hplt;
  wp_run; sys_ret_finish.

(** *** Introspection *)

Theorem syscall_mon_introspect_refine i j :
  sys_refines ob p (Syscall_mon_introspect kb ob i j) (exec_syscall_mon_introspect (kabs kb) p i j).
Proof.
  unfold sys_refines, Syscall_mon_introspect, exec_syscall_mon_introspect, exec_mon_introspect.
  change int64_to_nat with w2n. cbv zeta. rewrite kabs_kmon_tbl.
  pose proof (kinv_mon_wf _ Hinv) as Hwf.
  wp_apply (Mon_introspect_check_spec _ _ _ i j Hwf Hob).
  destruct (cap_owner_get (mon_table_abs (types_kstate_mon_table kb)) p (w2n i)) as [c|].
  2: { subst r. apply wp_if_true; [reflexivity|]. sys_ret. }
  destruct (decide (w2n i <= w2n j /\ w2n j < w2n i + csize c)) as [Hd|Hd].
  2: { subst r. apply wp_if_true; [reflexivity|]. sys_ret. }
  destruct Hpost as [-> Hlt]. apply wp_if_false; [reflexivity|].
  destruct (lookup_lt_is_Some_2 _ _ Hlt) as [v Hv].
  pose proof (proj1 Hinv) as Hrepr.
  wp_apply (Mon_introspect_raw_spec _ j v Hv (repr_wf_mon _ Hrepr)
              (Forall_lookup_1 _ _ _ _ (repr_wf_mon_cap _ Hrepr) Hv)).
  subst r. rewrite cap_get_abs, Hv. cbn [fmap option_fmap option_map].
  destruct (mon_abs v); sys_ret.
Qed.

Theorem syscall_tsl_introspect_refine i j :
  sys_refines ob p (Syscall_tsl_introspect kb ob i j) (exec_syscall_tsl_introspect (kabs kb) p i j).
Proof.
  unfold sys_refines, Syscall_tsl_introspect, exec_syscall_tsl_introspect, exec_tsl_introspect.
  change int64_to_nat with w2n. cbv zeta. rewrite kabs_ktsl_tbl.
  pose proof (kinv_tsl_wf _ Hinv) as Hwf.
  wp_apply (Tsl_introspect_check_spec _ _ _ i j Hwf Hob).
  destruct (cap_owner_get (tsl_table_abs (types_kstate_tsl_table kb)) p (w2n i)) as [c|].
  2: { subst r. apply wp_if_true; [reflexivity|]. sys_ret. }
  destruct (decide (w2n i <= w2n j /\ w2n j < w2n i + csize c)) as [Hd|Hd].
  2: { subst r. apply wp_if_true; [reflexivity|]. sys_ret. }
  destruct Hpost as [-> Hlt]. apply wp_if_false; [reflexivity|].
  destruct (lookup_lt_is_Some_2 _ _ Hlt) as [v Hv].
  pose proof (proj1 Hinv) as Hrepr.
  wp_apply (Tsl_introspect_raw0_spec _ j v Hv (repr_wf_tsl _ Hrepr)).
  wp_apply (Tsl_introspect_raw1_spec _ j v Hv (repr_wf_tsl _ Hrepr)).
  subst r r0. rewrite cap_get_abs, Hv. cbn [fmap option_fmap option_map].
  destruct (tsl_abs v); sys_ret.
Qed.

Theorem syscall_mem_introspect_refine i j :
  sys_refines ob p (Syscall_mem_introspect kb ob i j) (exec_syscall_mem_introspect (kabs kb) p i j).
Proof.
  unfold sys_refines, Syscall_mem_introspect, exec_syscall_mem_introspect, exec_mem_introspect.
  change int64_to_nat with w2n. cbv zeta. rewrite kabs_kmem_tbl.
  pose proof (kinv_mem_wf _ Hinv) as Hwf.
  wp_apply (Mem_introspect_check_spec _ _ _ i j Hwf Hob).
  destruct (cap_owner_get (mem_table_abs (types_kstate_mem_table kb)) p (w2n i)) as [c|].
  2: { subst r. apply wp_if_true; [reflexivity|]. sys_ret. }
  destruct (decide (w2n i <= w2n j /\ w2n j < w2n i + csize c)) as [Hd|Hd].
  2: { subst r. apply wp_if_true; [reflexivity|]. sys_ret. }
  destruct Hpost as [-> Hlt]. apply wp_if_false; [reflexivity|].
  destruct (lookup_lt_is_Some_2 _ _ Hlt) as [v Hv].
  pose proof (proj1 Hinv) as Hrepr.
  wp_apply (Mem_introspect_raw_spec _ j v Hv (repr_wf_mem _ Hrepr)
              (Forall_lookup_1 _ _ _ _ (repr_wf_mem_cap _ Hrepr) Hv)).
  wp_apply (Mem_introspect_base_spec _ j v Hv (repr_wf_mem _ Hrepr)).
  wp_apply (Mem_introspect_size_spec _ j v Hv (repr_wf_mem _ Hrepr)).
  subst r r0 r1. rewrite cap_get_abs, Hv. cbn [fmap option_fmap option_map].
  destruct (mem_abs v); sys_ret.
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
  kinv_facts Hinv. pose proof (kinv_mon_inv _ Hinv) as Hmon_inv.
  unfold Mon_reg_get_check, exec_mon_reg_get. change int64_to_nat with w2n.
  rewrite kabs_kmon_tbl, kabs_kptable.
  wp_apply (Mon_valid_access_spec _ _ _ i Hmon_inv Hob).
  all: abs_rw; abs_fields; cbn [negb].
  2: { apply wp_ret. apply wp_if_true; [reflexivity|]. sys_ret. }
  wp_step. wp_step.
  wp_apply (Proc_is_busy_spec kb _ _ Hprocs ltac:(eassumption) ltac:(eassumption)).
  all: abs_rw; abs_decide; cbv iota.
  - apply wp_ret. apply wp_if_true; [reflexivity|]. sys_ret.
  - apply wp_ret. apply wp_if_false; [reflexivity|].
    wp_step. wp_step. wp_step.
    wp_apply (Proc_get_reg_idx_spec kb _ _ Hprocs ltac:(eassumption) ltac:(eassumption) reg
                ltac:(unfold REG_CNT; lia)).
    abs_rw. subst r. sys_ret.
Qed.

(** *** Yield to a monitored process

The caller is running, so it cannot be the process it yields to. *)

Hypothesis Hbusy : proc_busy_get (proc_abs pr) = true.

Theorem syscall_mon_yield_refine i :
  sys_refines ob p (Mon_yield kb ob i) (exec_syscall_mon_yield (kabs kb) p i).
Proof.
  unfold sys_refines, Mon_yield, exec_syscall_mon_yield. change int64_to_nat with w2n. cbv zeta.
  kinv_facts Hinv. pose proof (kinv_mon_inv _ Hinv) as Hmon_inv.
  rewrite kabs_kmon_tbl, kabs_kptable.
  wp_apply (Mon_valid_access_spec _ _ _ i Hmon_inv Hob).
  all: abs_rw; abs_fields; cbn [negb].
  2: { exact (sys_err _). }
  rewrite array_abs_length, (proj1 Hprocs), decide_True by assumption. cbv iota.
  wp_step. wp_step. wp_step. wp_step.
  wp_apply (Proc_can_acquire_spec kb _ _ Hprocs ltac:(eassumption) ltac:(eassumption)).
  all: abs_rw; cbn [negb]; cbv iota.
  2: { exact (sys_err _). }
  (* the caller is busy, so it is not the process yielded to *)
  assert (Hne : types_mon_t_pid x <> ob).
  { intros E. rewrite E, Hob in *.
    match goal with H : Some p = Some _ |- _ => injection H as Hm end. rewrite <- Hm in *.
    proc_known Hpr. match goal with H : (_ || _)%bool = false |- _ => by rewrite Hbusy in H end. }
  wp_apply (Proc_acquire_spec kb _ _ Hprocs ltac:(eassumption) ltac:(eassumption)). subst r.
  apply wp_ret. split; [|repr_finish].
  unfold sys_finish, exec_release. barocq_simpl "records" goal.
  rewrite Int64.eq_false by exact Hne.
  barocq_simpl "abs" goal. barocq_simpl "records" goal. abs_rw. abs_ids.
  destruct (ptable_busy_upd p false _); reflexivity.
Qed.

(** *** Invalid syscalls *)

Theorem syscall_invalid_refine :
  sys_refines ob p (ret (kb <| types_kstate_errcode := Error_invalid_syscall |>))
    (exec_syscall_invalid (kabs kb) p).
Proof. exact (sys_err _). Qed.

End Arms.
