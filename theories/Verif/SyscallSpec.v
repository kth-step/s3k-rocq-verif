From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util config cap proc kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Wp WordZify WpTactics Abs AbsTactics.
From S3K.Verif Require Import GenAbs Bits CapAbs CapInv CapTactics ProcAbs MemAbs KernelAbs KernelInv
  KernelTactics CapSpec ProcSpec MonSpec TslSpec MemSpec.

Local Open Scope option_monad_scope.
(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Specifications of the syscall wrappers

The arms of [Syscall_dispatch] against the sub-handlers [exec_syscall_*] of the
specification. A sub-handler also performs the epilogue of the syscall (the
caller's [pc + 4] and return registers), which the concrete handler does after
the dispatch, from the error code. [sys_finish] is that epilogue on the
abstraction of the state reached by the arm: the top-level proof only has to
relate it to the concrete epilogue, once. *)

(** ** The result of an arm

When the arm selected another process ([active_pid] differs from the caller's
[ob]), the caller is released: by the specification inside the handler, by
[trap.S] after it (see VERIFICATION.md, § Trusted base). *)
Definition sys_finish (ob : int64) (p : nat) (kb' : Types_kstate)
  : option (kernel_t * option nat * bool) :=
  match (if Int64.eq kb'.(types_kstate_active_pid) ob then Some (kabs kb')
         else exec_release (kabs kb') p) with
  | None => None
  | Some ks =>
      exec_syscall_retl ks p (pid_abs kb'.(types_kstate_active_pid))
        kb'.(types_kstate_reload) (<[ reg_a0 := kb'.(types_kstate_errcode) ]>)
  end.

Definition sys_op_spec (ob : int64) (p : nat) (m : option Types_kstate)
  (a : option (kernel_t * option nat * bool)) : Prop :=
  wp m (fun kb' => a = sys_finish ob p kb' /\ repr_wf kb').

(** ** Result registers

The writes of an arm before the epilogue are part of the update of the
registers of the epilogue ([retl_reg_upd], in [KernelAbs]). Two updates of the
registers writing the same values at distinct registers, in any order. *)
Local Ltac regs_eq :=
  intros ?r; unfold compose; apply list_eq; intros ?k;
  unfold_defs;
  rewrite !list_lookup_insert, ?length_insert;
  cbv beta iota delta [reg_a0 reg_a1 reg_a2 reg_a3 reg_t2num reg_abs];
  repeat case_decide; first [reflexivity | lia].

(** ** Arms that keep the caller

Most arms are followed, in [Syscall_dispatch], by [Syscall_keep], which sets
the return values: the caller continues ([active_pid] is the caller), without
reload. [sys_keep ob m] is such an arm [m]. *)

Definition sys_keep (ob : int64) (m : option Types_kstate) : option Types_kstate :=
  let* kb' := m in ret (Syscall_keep kb' ob).

(** ** The arms

For a syscall made by the process [p], with identifier [ob], in a state of the
invariant. *)

Section Arms.

Context (kb : Types_kstate) (ob : int64) (p : nat).
Hypothesis Hinv : kinv kb.
Hypothesis Hob : pid_abs ob = Some p.

Lemma sys_pid_nz : ob <> Int64.zero.
Proof. exact (id_abs_Some_nonzero _ _ Hob). Qed.

Lemma sys_pid_idx : w2n ob - 1 = p.
Proof. exact (proj2 (id_abs_Some _ _ Hob)). Qed.

(** An arm that keeps the caller running: the epilogue is [exec_syscall_ret1]. *)
Lemma sys_finish_same kb' b :
  kb'.(types_kstate_active_pid) = ob -> kb'.(types_kstate_reload) = b ->
  sys_finish ob p kb' = exec_syscall_ret1 (kabs kb') p b kb'.(types_kstate_errcode).
Proof.
  intros Ha Hb. unfold sys_finish. rewrite Ha, Int64.eq_true, Hb, Hob. reflexivity.
Qed.

(** [sys_keep_spec m a]: the arm [m], before [Syscall_keep], succeeds with a
state of the representation invariant, whose abstraction and error code give
the result [a] of the specification, by the epilogue of an arm that keeps the
caller. *)
Definition sys_keep_spec (m : option Types_kstate)
  (a : option (kernel_t * option nat * bool)) : Prop :=
  wp m (fun kb' => a = exec_syscall_ret1 (kabs kb') p false kb'.(types_kstate_errcode) /\ repr_wf kb').

Lemma sys_keep_ok m a : sys_keep_spec m a -> sys_op_spec ob p (sys_keep ob m) a.
Proof.
  intros H. unfold sys_keep, sys_op_spec. apply wp_bind.
  eapply wp_mono; [exact H|]. intros kb' [-> Hr]. apply wp_ret. unfold Syscall_keep. split.
  - rewrite (sys_finish_same _ false) by (barocq_simpl "records" goal; done).
    by rewrite kabs_set_types_kstate_reload, kabs_set_types_kstate_active_pid.
  - by apply repr_wf_set_reload, repr_wf_set_active_pid.
Qed.

Lemma sys_op_of_cap_op m a : cap_op_spec kb m a -> sys_keep_spec m (exec_syscall_finish p a).
Proof. intros H. eapply wp_mono; [exact H|]. by intros kb' [-> Hr]. Qed.

(** An operation specified on the caller's word. *)
Local Ltac cap_op H :=
  let X := fresh in pose proof H as X; rewrite sys_pid_idx in X; exact (sys_op_of_cap_op _ _ X).

(** An arm that only sets the error code. *)
Lemma sys_err e :
  sys_keep_spec (ret (kb <| types_kstate_errcode := e |>)) (exec_syscall_ret1 (kabs kb) p false e).
Proof. apply wp_ret. split; [done | apply repr_wf_set_errcode, Hinv]. Qed.

(** *** Calls that do not branch on the arguments *)

Theorem syscall_pid_get_spec :
  sys_op_spec ob p (sys_keep ob (ret (Syscall_pid_get kb ob))) (exec_syscall_pid_get (kabs kb) p).
Proof.
  apply sys_keep_ok. unfold exec_syscall_pid_get, err_success.
  assert (E : nat_to_int64 (S p) = I64.of_u64 ob).
  { rewrite I64_of_u64_id. pose proof (id_abs_word ob) as W. rewrite Hob in W. exact W. }
  rewrite E. apply sys_err.
Qed.

Theorem syscall_sync_spec :
  sys_op_spec ob p (ret (Syscall_sync kb ob)) (exec_syscall_sync (kabs kb) p).
Proof.
  apply wp_ret. unfold Syscall_sync. split.
  - rewrite (sys_finish_same _ true) by (barocq_simpl "records" goal; done). reflexivity.
  - apply repr_wf_set_errcode, repr_wf_set_reload, repr_wf_set_active_pid, Hinv.
Qed.

Theorem syscall_yield_spec :
  sys_op_spec ob p (ret (Syscall_yield kb)) (exec_syscall_yield (kabs kb) p).
Proof.
  apply wp_ret. split.
  - unfold sys_finish. cbn [Syscall_yield].
    assert (Hz : ob <> Int64.zero) by (eapply id_abs_Some_nonzero; exact Hob).
    unfold Syscall_yield. barocq_simpl "records" goal.
    rewrite Int64.eq_false by (intros E; apply Hz; symmetry; exact E).
    reflexivity.
  - apply repr_wf_set_errcode, repr_wf_set_reload, repr_wf_set_active_pid, Hinv.
Qed.

(** *** Operations with a specification ([cap_op_spec]) *)

Theorem syscall_mon_delete_spec i :
  sys_op_spec ob p (sys_keep ob (Mon_delete kb ob i)) (exec_syscall_mon_delete (kabs kb) p i).
Proof. apply sys_keep_ok. cap_op (mon_delete_spec kb ob _ i Hinv sys_pid_nz eq_refl). Qed.

Theorem syscall_mon_derive_spec i cs :
  sys_op_spec ob p (sys_keep ob (Mon_derive kb ob i cs)) (exec_syscall_mon_derive (kabs kb) p i cs).
Proof. apply sys_keep_ok. cap_op (mon_derive_spec kb ob _ i _ cs Hinv sys_pid_nz eq_refl eq_refl). Qed.

Theorem syscall_mon_revoke_spec i :
  sys_op_spec ob p (sys_keep ob (Mon_revoke kb ob i)) (exec_syscall_mon_revoke (kabs kb) p i).
Proof. apply sys_keep_ok. cap_op (mon_revoke_spec kb ob _ i Hinv sys_pid_nz eq_refl). Qed.

Theorem syscall_tsl_delete_spec i :
  sys_op_spec ob p (sys_keep ob (Tsl_delete kb ob i)) (exec_syscall_tsl_delete (kabs kb) p i).
Proof. apply sys_keep_ok. cap_op (tsl_delete_spec kb ob _ i Hinv sys_pid_nz eq_refl). Qed.

Theorem syscall_tsl_derive_spec i cs ts :
  sys_op_spec ob p (sys_keep ob (Tsl_derive kb ob i cs ts)) (exec_syscall_tsl_derive (kabs kb) p i cs ts).
Proof. apply sys_keep_ok. cap_op (tsl_derive_spec kb ob _ i _ cs _ ts Hinv sys_pid_nz eq_refl eq_refl eq_refl). Qed.

Theorem syscall_tsl_revoke_spec i :
  sys_op_spec ob p (sys_keep ob (Tsl_revoke kb ob i)) (exec_syscall_tsl_revoke (kabs kb) p i).
Proof. apply sys_keep_ok. cap_op (tsl_revoke_spec kb ob _ i Hinv sys_pid_nz eq_refl). Qed.

Theorem syscall_mem_delete_spec i :
  sys_op_spec ob p (sys_keep ob (Mem_delete kb ob i)) (exec_syscall_mem_delete (kabs kb) p i).
Proof. apply sys_keep_ok. cap_op (mem_delete_spec kb ob _ i Hinv sys_pid_nz eq_refl). Qed.

Theorem syscall_mem_revoke_spec i :
  sys_op_spec ob p (sys_keep ob (Mem_revoke kb ob i)) (exec_syscall_mem_revoke (kabs kb) p i).
Proof. apply sys_keep_ok. cap_op (mem_revoke_spec kb ob _ i Hinv sys_pid_nz eq_refl). Qed.

Theorem syscall_mon_suspend_spec i b :
  sys_op_spec ob p (sys_keep ob (Mon_suspend kb ob i (Int64.cmpu Integers.Cne b (Int64.repr 0))))
    (exec_syscall_mon_suspend (kabs kb) p i b).
Proof.
  assert (E : forall d : Decision (b <> Int64.zero),
             @bool_decide _ d = Int64.cmpu Integers.Cne b (Int64.repr 0)).
  { intros d. symmetry. case_bool_decide; wp_cond. }
  unfold exec_syscall_mon_suspend. rewrite E. apply sys_keep_ok.
  cap_op (mon_suspend_spec kb ob _ i (Int64.cmpu Integers.Cne b (Int64.repr 0)) Hinv sys_pid_nz eq_refl).
Qed.

(** *** Calls through a monitor capability *)

(** The arms that first read the process controlled by capability [i]. *)
Lemma sys_mon_target i (f : int64 -> option Types_kstate)
    (g : cap_t mon_t -> option (kernel_t * option nat * bool)) :
  (forall t c, t <> Int64.zero -> w2n t - 1 = c.(cdata).(mpid) ->
     cap_owner_get (kmon_tbl (kabs kb)) p (w2n i) = Some c ->
     sys_keep_spec (f t) (g c)) ->
  sys_keep_spec
    (let* t := Mon_get_pid kb ob i in
     if Int64.eq t Types_invalid_pid
     then ret (kb <| types_kstate_errcode := Error_invalid_access |>)
     else f t)
    (match cap_owner_get (kmon_tbl (kabs kb)) p (w2n i) with
     | None => exec_syscall_ret1 (kabs kb) p false err_invalid_access
     | Some ci => g ci
     end).
Proof.
  intros Hf. unfold sys_keep_spec.
  pose proof (kinv_mon_wf _ Hinv) as Hwf.
  wp_apply (Mon_get_pid_spec _ _ i Hwf sys_pid_nz).
  rewrite sys_pid_idx, kabs_kmon_tbl in *.
  destruct (cap_owner_get (mon_table_abs (types_kstate_mon_table kb)) p (w2n i)) as [c|] eqn:Hc.
  - destruct Hpost as (v & Hv & Hva & ->).
    destruct (mon_target _ _ _ _ Hinv Hv Hva) as [Htarget _].
    apply id_abs_Some in Htarget as [Hz Ht].
    apply wp_if_false.
    + by apply Int64.eq_false.
    + by apply Hf.
  - subst r. apply wp_if_true; [reflexivity|]. exact (sys_err _).
Qed.

Theorem syscall_mon_grant_spec i j :
  sys_op_spec ob p (sys_keep ob (Syscall_mon_grant kb ob i j)) (exec_syscall_mon_grant (kabs kb) p i j).
Proof.
  apply sys_keep_ok. apply (sys_mon_target i (fun t => Mon_transfer kb ob j t)
    (fun ci => let '(ks', err) := exec_mon_transfer (kabs kb) p (w2n j) ci.(cdata).(mpid) in
               exec_syscall_ret1 ks' p false err)).
  intros t c Hz Ht _. pose proof (mon_transfer_spec kb ob _ j t Hinv sys_pid_nz eq_refl Hz) as X.
  rewrite sys_pid_idx, Ht in X. exact (sys_op_of_cap_op _ _ X).
Qed.

Theorem syscall_tsl_grant_spec i j :
  sys_op_spec ob p (sys_keep ob (Syscall_tsl_grant kb ob i j)) (exec_syscall_tsl_grant (kabs kb) p i j).
Proof.
  apply sys_keep_ok. apply (sys_mon_target i (fun t => Tsl_transfer kb ob j t)
    (fun ci => let '(ks', err) := exec_tsl_transfer (kabs kb) p (w2n j) ci.(cdata).(mpid) in
               exec_syscall_ret1 ks' p false err)).
  intros t c Hz Ht _. pose proof (tsl_transfer_spec kb ob _ j t Hinv sys_pid_nz eq_refl Hz) as X.
  rewrite sys_pid_idx, Ht in X. exact (sys_op_of_cap_op _ _ X).
Qed.

Theorem syscall_mem_grant_spec i j :
  sys_op_spec ob p (sys_keep ob (Syscall_mem_grant kb ob i j)) (exec_syscall_mem_grant (kabs kb) p i j).
Proof.
  apply sys_keep_ok. apply (sys_mon_target i (fun t => Mem_transfer kb ob j t)
    (fun ci => exec_syscall_finish p (exec_mem_transfer (kabs kb) p (w2n j) ci.(cdata).(mpid)))).
  intros t c Hz Ht _. pose proof (mem_transfer_spec kb ob _ j t Hinv sys_pid_nz eq_refl Hz) as X.
  rewrite sys_pid_idx, Ht in X. exact (sys_op_of_cap_op _ _ X).
Qed.

(** *** PMP set *)

Lemma sys_mem_set own ownb i reg conf :
  ownb <> Int64.zero -> w2n ownb - 1 = own ->
  sys_keep_spec
    (if Int64.cmpu Integers.Cgt reg Config_max_pmp_slot
     then ret (kb <| types_kstate_errcode := Error_invalid_argument |>)
     else Mem_pmp_set kb ownb i reg conf)
    (match word2pmpreg_opt reg with
     | None => exec_syscall_ret1 (kabs kb) p false err_invalid_argument
     | Some pmpreg =>
         exec_syscall_finish p (exec_mem_pmp_set (kabs kb) own (w2n i) pmpreg (pmpconf_unpack conf))
     end).
Proof.
  intros Hz <-. unfold sys_keep_spec. wp_branch.
  - rewrite word2pmpreg_opt_large by word_lia. exact (sys_err _).
  - rewrite word2pmpreg_opt_slot by word_lia.
    exact (sys_op_of_cap_op _ _ (mem_pmp_set_spec kb ownb _ i reg conf Hinv Hz eq_refl
             ltac:(word_lia))).
Qed.

Theorem syscall_mem_set_spec i reg conf :
  sys_op_spec ob p (sys_keep ob (Syscall_mem_set kb ob i reg conf)) (exec_syscall_mem_set (kabs kb) p i reg conf).
Proof. apply sys_keep_ok. exact (sys_mem_set p ob i reg conf sys_pid_nz sys_pid_idx). Qed.

Theorem syscall_mon_mem_set_spec i j reg conf :
  sys_op_spec ob p (sys_keep ob (Syscall_mon_mem_set kb ob i j reg conf))
    (exec_syscall_mon_mem_set (kabs kb) p i j reg conf).
Proof.
  apply sys_keep_ok. exact (sys_mon_target i _
    (fun ci => match word2pmpreg_opt reg with
               | None => exec_syscall_ret1 (kabs kb) p false err_invalid_argument
               | Some pmpreg =>
                   exec_syscall_finish p
                     (exec_mem_pmp_set (kabs kb) ci.(cdata).(mpid) (w2n j) pmpreg (pmpconf_unpack conf))
               end)
    (fun t c Hz Ht _ => sys_mem_set c.(cdata).(mpid) t j reg conf Hz Ht)).
Qed.

(** *** Registers of a monitored process *)

Lemma cmpu_reg_cnt reg :
  Int64.cmpu Integers.Cle (nat_to_int64 REG_CNT) reg = Int64.cmpu Integers.Cge reg Config_num_regs.
Proof. reflexivity. Qed.

Theorem syscall_mon_reg_set_spec i reg v :
  sys_op_spec ob p (sys_keep ob (Syscall_mon_reg_set kb ob i reg v)) (exec_syscall_mon_reg_set (kabs kb) p i reg v).
Proof.
  apply sys_keep_ok. unfold Syscall_mon_reg_set, exec_syscall_mon_reg_set. cbv zeta.
  (* the same test on both sides *)
  rewrite cmpu_reg_cnt. destruct (Int64.cmpu Integers.Cge reg Config_num_regs) eqn:Hc.
  - exact (sys_err _).
  - wp_norm_cond Hc. cap_op (mon_reg_set_spec kb ob _ i reg v Hinv sys_pid_nz eq_refl ltac:(word_lia)).
Qed.

(** *** Memory derive *)

Theorem syscall_mem_derive_spec i cs b s perm :
  sys_op_spec ob p (sys_keep ob (Syscall_mem_derive kb ob i cs b s perm))
    (exec_syscall_mem_derive (kabs kb) p i cs b s perm).
Proof.
  apply sys_keep_ok. unfold sys_keep_spec, Syscall_mem_derive, exec_syscall_mem_derive. cbv zeta.
  (* the permissions are three bits, tested on the word and on the byte *)
  wp_branch.
  - rewrite decide_True; [exact (sys_err _)|].
    intros E. apply Hcond. by apply and_7_low_byte.
  - rewrite decide_False.
    2: { intros []. apply (f_equal int64_to_byte) in Hcond.
         by rewrite int64_to_byte_and, int64_to_byte_and_255, int64_to_byte_repr in Hcond by lia. }
    rewrite <- (int64_to_byte_and_255 perm).
    cap_op (mem_derive_spec kb ob _ i _ cs _ b _ s _ _
              Hinv sys_pid_nz eq_refl eq_refl eq_refl eq_refl Hcond eq_refl).
Qed.

(** *** Arms writing result registers

The caller exists, with all its registers. *)

Context (pr : Types_proc_t).
Hypothesis Hpr : kb.(types_kstate_procs) !! p = Some pr.
Hypothesis Hregs : length pr.(types_proc_t_regs) = REG_CNT.

Lemma Hplt : p < PROC_CNT.
Proof. pose proof (lookup_lt_Some _ _ _ Hpr). by rewrite (repr_wf_nprocs _ (proj1 Hinv)) in *. Qed.

(** State the caller by its word, as the helpers' specifications do. *)
Local Ltac sys_pid_words :=
  pose proof Hplt; pose proof sys_pid_nz; pose proof Hpr;
  rewrite <- sys_pid_idx in *; pose proof (id_abs_nonzero _ sys_pid_nz).

(** An arm that writes result registers and sets the error code: the writes,
specified by [Proc_set_reg_spec], are the update of the registers of the
epilogue ([retl_reg_upd]), in another order. *)
Local Ltac sys_ret_finish :=
  split; [| repr_finish];
  unfold exec_syscall_ret1, exec_syscall_ret2, exec_syscall_ret3, exec_syscall_ret4;
  barocq_simpl "abs" goal; barocq_simpl "records";
  repeat match goal with
  | H : ptable_reg_upd _ _ _ _ = Some ?T' |- context[?ks <| kptable := ?T' |>] =>
    rewrite (retl_reg_upd ks _ _ _ _ _ _ _ _ H) by done
  end;
  apply retl_eq; [reflexivity | regs_eq].

Local Ltac sys_ret :=
  pose proof (proj1 Hinv); pose proof (repr_wf_procs_wf _ (proj1 Hinv)); pose proof Hplt;
  ks_run; sys_ret_finish.

(** *** Introspection *)

Theorem syscall_mon_introspect_spec i j :
  sys_op_spec ob p (sys_keep ob (Syscall_mon_introspect kb ob i j)) (exec_syscall_mon_introspect (kabs kb) p i j).
Proof.
  apply sys_keep_ok. unfold sys_keep_spec, Syscall_mon_introspect, exec_syscall_mon_introspect, exec_mon_introspect.
  change int64_to_nat with w2n. cbv zeta. rewrite kabs_kmon_tbl.
  pose proof (kinv_mon_wf _ Hinv) as Hwf.
  wp_apply (Mon_introspect_check_spec _ _ i j Hwf sys_pid_nz). rewrite sys_pid_idx in *.
  destruct (cap_owner_get (mon_table_abs (types_kstate_mon_table kb)) p (w2n i)) as [c|].
  2: { subst r. apply wp_if_true; [reflexivity|]. sys_ret. }
  destruct (decide (w2n i <= w2n j /\ w2n j < w2n i + csize c)) as [Hd|Hd].
  2: { subst r. apply wp_if_true; [reflexivity|]. sys_ret. }
  destruct Hpost as [-> Hlt]. apply wp_if_false; [reflexivity|].
  destruct (lookup_lt_is_Some_2 _ _ Hlt) as [v Hv].
  pose proof (proj1 Hinv) as Hrepr.
  wp_apply (Mon_introspect_raw_spec _ j v Hv (repr_wf_mon _ Hrepr)
              (Forall_lookup_1 _ _ _ _ (repr_wf_mon_cap _ Hrepr) Hv)).
  rewrite cap_get_abs, Hv. cbn [fmap option_fmap option_map].
  destruct (mon_abs v); sys_ret.
Qed.

Theorem syscall_tsl_introspect_spec i j :
  sys_op_spec ob p (sys_keep ob (Syscall_tsl_introspect kb ob i j)) (exec_syscall_tsl_introspect (kabs kb) p i j).
Proof.
  apply sys_keep_ok. unfold sys_keep_spec, Syscall_tsl_introspect, exec_syscall_tsl_introspect, exec_tsl_introspect.
  change int64_to_nat with w2n. cbv zeta. rewrite kabs_ktsl_tbl.
  pose proof (kinv_tsl_wf _ Hinv) as Hwf.
  wp_apply (Tsl_introspect_check_spec _ _ i j Hwf sys_pid_nz). rewrite sys_pid_idx in *.
  destruct (cap_owner_get (tsl_table_abs (types_kstate_tsl_table kb)) p (w2n i)) as [c|].
  2: { subst r. apply wp_if_true; [reflexivity|]. sys_ret. }
  destruct (decide (w2n i <= w2n j /\ w2n j < w2n i + csize c)) as [Hd|Hd].
  2: { subst r. apply wp_if_true; [reflexivity|]. sys_ret. }
  destruct Hpost as [-> Hlt]. apply wp_if_false; [reflexivity|].
  destruct (lookup_lt_is_Some_2 _ _ Hlt) as [v Hv].
  pose proof (proj1 Hinv) as Hrepr.
  wp_apply (Tsl_introspect_raw0_spec _ j v Hv (repr_wf_tsl _ Hrepr)).
  wp_apply (Tsl_introspect_raw1_spec _ j v Hv (repr_wf_tsl _ Hrepr)).
  rewrite cap_get_abs, Hv. cbn [fmap option_fmap option_map].
  destruct (tsl_abs v); sys_ret.
Qed.

Theorem syscall_mem_introspect_spec i j :
  sys_op_spec ob p (sys_keep ob (Syscall_mem_introspect kb ob i j)) (exec_syscall_mem_introspect (kabs kb) p i j).
Proof.
  apply sys_keep_ok. unfold sys_keep_spec, Syscall_mem_introspect, exec_syscall_mem_introspect, exec_mem_introspect.
  change int64_to_nat with w2n. cbv zeta. rewrite kabs_kmem_tbl.
  pose proof (kinv_mem_wf _ Hinv) as Hwf.
  wp_apply (Mem_introspect_check_spec _ _ i j Hwf sys_pid_nz). rewrite sys_pid_idx in *.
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
  rewrite cap_get_abs, Hv. cbn [fmap option_fmap option_map].
  destruct (mem_abs v); sys_ret.
Qed.

(** *** Reading a register of a monitored process *)

Theorem syscall_mon_reg_get_spec i reg :
  sys_op_spec ob p (sys_keep ob (Syscall_mon_reg_get kb ob i reg)) (exec_syscall_mon_reg_get (kabs kb) p i reg).
Proof.
  apply sys_keep_ok. unfold sys_keep_spec, Syscall_mon_reg_get, exec_syscall_mon_reg_get. cbv zeta. rewrite cmpu_reg_cnt.
  destruct (Int64.cmpu Integers.Cge reg Config_num_regs) eqn:Hc.
  { exact (sys_err _). }
  wp_norm_cond Hc. change (Int64.unsigned Config_num_regs) with 32%Z in Hc.
  kinv_facts Hinv. pose proof (kinv_mon_inv _ Hinv) as Hmon_inv.
  unfold Mon_reg_get_check, exec_mon_reg_get. change int64_to_nat with w2n.
  rewrite kabs_kmon_tbl, kabs_kptable.
  sys_pid_words. ks_run.
  all: cbn; barocq_simpl "records" goal; cbn; abs_decide; cbv iota; sys_ret_finish.
Qed.

(** *** Yield to a monitored process

The caller is running, so it cannot be the process it yields to. *)

Hypothesis Hbusy : proc_busy_get (proc_abs pr) = true.

Theorem syscall_mon_yield_spec i :
  sys_op_spec ob p (Syscall_mon_yield kb ob i) (exec_syscall_mon_yield (kabs kb) p i).
Proof.
  unfold sys_op_spec, Syscall_mon_yield, Mon_yield, exec_syscall_mon_yield. change int64_to_nat with w2n. cbv zeta.
  kinv_facts Hinv. pose proof (kinv_mon_inv _ Hinv) as Hmon_inv.
  rewrite kabs_kmon_tbl, kabs_kptable.
  pose proof sys_pid_nz. ks_run.
  (* the helpers' specifications state the caller by its word *)
  all: try rewrite sys_pid_idx in *.
  all: repeat progress (cbn; barocq_simpl "records" goal; cbn; wp_post_rw; abs_decide).
  2-3: unfold Syscall_keep; split;
    [ rewrite (sys_finish_same _ false) by (barocq_simpl "records" goal; done);
      barocq_simpl "abs" goal; barocq_simpl "records" goal; reflexivity
    | repr_finish ].
  (* the caller is busy, so it is not the process yielded to *)
  assert (Hne : types_mon_t_pid x <> ob).
  { intros E. rewrite E, sys_pid_idx in *.
    proc_known Hpr. match goal with H : (_ || _)%bool = false |- _ => by rewrite Hbusy in H end. }
  split; [|repr_finish].
  unfold sys_finish, exec_release. barocq_simpl "records" goal.
  rewrite Int64.eq_false by exact Hne.
  barocq_simpl "abs" goal. barocq_simpl "records" goal. wp_post_rw. barocq_simpl "cond" erewrite.
  destruct (ptable_busy_upd p false _); reflexivity.
Qed.

(** *** Invalid syscalls *)

Theorem syscall_invalid_spec :
  sys_op_spec ob p (sys_keep ob (ret (kb <| types_kstate_errcode := Error_invalid_syscall |>)))
    (exec_syscall_invalid (kabs kb) p).
Proof. apply sys_keep_ok, sys_err. Qed.

End Arms.
