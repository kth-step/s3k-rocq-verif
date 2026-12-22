From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util config cap proc kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Wp WordZify WpTactics Abs AbsTactics.
From S3K.Verif Require Import Common Bits CapAbs CapInv CapTactics ProcAbs MemAbs KernelAbs KernelInv
  KernelTactics CapSpec ProcSpec MonSpec TslSpec MemSpec.

Local Open Scope option_monad_scope.
(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Specifications of the syscall wrappers *)

(** ** The result of an arm *)

(** The specification releases the caller and writes [pc] and [a0] inside the handler,
Barocq only does this after the syscall handler. *)
Definition sys_finish (pid : int64) (kb' : Types_kstate)
  : option (kernel_t * option nat * bool) :=
  match (if Int64.eq kb'.(types_kstate_active_pid) pid then Some (kabs kb')
         else exec_release (kabs kb') (w2n pid - 1)) with
  | None => None
  | Some ks =>
      exec_syscall_retl ks (w2n pid - 1) (pid_abs kb'.(types_kstate_active_pid))
        kb'.(types_kstate_reload) (<[ reg_a0 := kb'.(types_kstate_errcode) ]>)
  end.

Definition sys_op_spec (pid : int64) (m : option Types_kstate)
  (a : option (kernel_t * option nat * bool)) : Prop :=
  wp m (fun kb' => a = sys_finish pid kb' /\ repr_wf kb').

(** The specification writes the result registers in one update, Barocq one by one and
in another order. *)
Local Ltac regs_eq :=
  intros ?r; unfold compose; apply list_eq; intros ?k;
  unfold_defs;
  rewrite !list_lookup_insert, ?length_insert;
  cbv beta iota delta [reg_a0 reg_a1 reg_a2 reg_a3 reg_t2num reg_abs];
  repeat case_decide; first [reflexivity | lia].

(** ** Arms that keep the caller *)

Definition sys_keep (pid : int64) (m : option Types_kstate) : option Types_kstate :=
  let* kb' := m in ret (Syscall_keep kb' pid).

(** ** The arms *)

Section Arms.

Context (kb : Types_kstate) (pid : int64).
Local Notation p := (w2n pid - 1).
Hypothesis Hinv : kinv kb.
Hypothesis Hpid : pid <> Int64.zero.

Lemma sys_finish_same kb' b :
  kb'.(types_kstate_active_pid) = pid -> kb'.(types_kstate_reload) = b ->
  sys_finish pid kb' = exec_syscall_ret1 (kabs kb') p b kb'.(types_kstate_errcode).
Proof.
  intros Ha Hb. unfold sys_finish. rewrite Ha, Int64.eq_true, Hb, (id_abs_nonzero _ Hpid). reflexivity.
Qed.

(** [sys_op_spec] for [m] before [Syscall_keep], when [active_pid] and [reload] are
not set yet. *)
Definition sys_keep_spec (m : option Types_kstate)
  (a : option (kernel_t * option nat * bool)) : Prop :=
  wp m (fun kb' => a = exec_syscall_ret1 (kabs kb') p false kb'.(types_kstate_errcode) /\ repr_wf kb').

Lemma sys_keep_ok m a : sys_keep_spec m a -> sys_op_spec pid (sys_keep pid m) a.
Proof.
  intros H. unfold sys_keep, sys_op_spec. apply wp_bind.
  eapply wp_mono; [exact H|]. intros kb' [-> Hr]. apply wp_ret. unfold Syscall_keep. split.
  - rewrite (sys_finish_same _ false) by (record_simpl; done).
    by rewrite kabs_set_types_kstate_reload, kabs_set_types_kstate_active_pid.
  - by apply repr_wf_set_reload, repr_wf_set_active_pid.
Qed.

(** Operations return a state and a status in the specification, but store the status
in [errcode] in Barocq. *)
Lemma sys_op_of_cap_op m a : cap_op_spec kb m a -> sys_keep_spec m (exec_syscall_finish p a).
Proof. intros H. eapply wp_mono; [exact H|]. by intros kb' [-> Hr]. Qed.

Local Ltac cap_op H := exact (sys_op_of_cap_op _ _ H).

Lemma sys_err e :
  sys_keep_spec (ret (kb <| types_kstate_errcode := e |>)) (exec_syscall_ret1 (kabs kb) p false e).
Proof. apply wp_ret. split; [done | apply repr_wf_set_errcode, Hinv]. Qed.

(** *** Calls that do not branch on the arguments *)

Theorem syscall_pid_get_spec :
  sys_op_spec pid (sys_keep pid (ret (Syscall_pid_get kb pid))) (exec_syscall_pid_get (kabs kb) p).
Proof.
  apply sys_keep_ok. unfold exec_syscall_pid_get, err_success.
  assert (E : nat_to_int64 (S p) = I64.of_u64 pid).
  { rewrite I64_of_u64_id. pose proof (id_abs_word pid) as W. rewrite (id_abs_nonzero _ Hpid) in W. exact W. }
  rewrite E. apply sys_err.
Qed.

Theorem syscall_sync_spec :
  sys_op_spec pid (ret (Syscall_sync kb pid)) (exec_syscall_sync (kabs kb) p).
Proof.
  apply wp_ret. unfold Syscall_sync. split.
  - rewrite (sys_finish_same _ true) by (record_simpl; done). reflexivity.
  - apply repr_wf_set_errcode, repr_wf_set_reload, repr_wf_set_active_pid, Hinv.
Qed.

Theorem syscall_yield_spec :
  sys_op_spec pid (ret (Syscall_yield kb)) (exec_syscall_yield (kabs kb) p).
Proof.
  apply wp_ret. split.
  - unfold sys_finish. cbn [Syscall_yield].
    unfold Syscall_yield. record_simpl.
    rewrite Int64.eq_false by (intros E; apply Hpid; symmetry; exact E).
    reflexivity.
  - apply repr_wf_set_errcode, repr_wf_set_reload, repr_wf_set_active_pid, Hinv.
Qed.

(** *** Capability operations *)

Theorem syscall_mon_delete_spec i :
  sys_op_spec pid (sys_keep pid (Mon_delete kb pid i)) (exec_syscall_mon_delete (kabs kb) p i).
Proof. apply sys_keep_ok. cap_op (mon_delete_spec kb pid _ i Hinv Hpid eq_refl). Qed.

Theorem syscall_mon_derive_spec i cs :
  sys_op_spec pid (sys_keep pid (Mon_derive kb pid i cs)) (exec_syscall_mon_derive (kabs kb) p i cs).
Proof. apply sys_keep_ok. cap_op (mon_derive_spec kb pid _ i _ cs Hinv Hpid eq_refl eq_refl). Qed.

Theorem syscall_mon_revoke_spec i :
  sys_op_spec pid (sys_keep pid (Mon_revoke kb pid i)) (exec_syscall_mon_revoke (kabs kb) p i).
Proof. apply sys_keep_ok. cap_op (mon_revoke_spec kb pid _ i Hinv Hpid eq_refl). Qed.

Theorem syscall_tsl_delete_spec i :
  sys_op_spec pid (sys_keep pid (Tsl_delete kb pid i)) (exec_syscall_tsl_delete (kabs kb) p i).
Proof. apply sys_keep_ok. cap_op (tsl_delete_spec kb pid _ i Hinv Hpid eq_refl). Qed.

Theorem syscall_tsl_derive_spec i cs ts :
  sys_op_spec pid (sys_keep pid (Tsl_derive kb pid i cs ts)) (exec_syscall_tsl_derive (kabs kb) p i cs ts).
Proof. apply sys_keep_ok. cap_op (tsl_derive_spec kb pid _ i _ cs _ ts Hinv Hpid eq_refl eq_refl eq_refl). Qed.

Theorem syscall_tsl_revoke_spec i :
  sys_op_spec pid (sys_keep pid (Tsl_revoke kb pid i)) (exec_syscall_tsl_revoke (kabs kb) p i).
Proof. apply sys_keep_ok. cap_op (tsl_revoke_spec kb pid _ i Hinv Hpid eq_refl). Qed.

Theorem syscall_mem_delete_spec i :
  sys_op_spec pid (sys_keep pid (Mem_delete kb pid i)) (exec_syscall_mem_delete (kabs kb) p i).
Proof. apply sys_keep_ok. cap_op (mem_delete_spec kb pid _ i Hinv Hpid eq_refl). Qed.

Theorem syscall_mem_revoke_spec i :
  sys_op_spec pid (sys_keep pid (Mem_revoke kb pid i)) (exec_syscall_mem_revoke (kabs kb) p i).
Proof. apply sys_keep_ok. cap_op (mem_revoke_spec kb pid _ i Hinv Hpid eq_refl). Qed.

(** The flag is a [bool_decide] in the specification, a word comparison in Barocq. *)
Theorem syscall_mon_suspend_spec i b :
  sys_op_spec pid (sys_keep pid (Mon_suspend kb pid i (Int64.cmpu Integers.Cne b (Int64.repr 0))))
    (exec_syscall_mon_suspend (kabs kb) p i b).
Proof.
  assert (E : forall d : Decision (b <> Int64.zero),
             @bool_decide _ d = Int64.cmpu Integers.Cne b (Int64.repr 0)).
  { intros d. symmetry. case_bool_decide; wp_cond. }
  unfold exec_syscall_mon_suspend. rewrite E. apply sys_keep_ok.
  cap_op (mon_suspend_spec kb pid _ i (Int64.cmpu Integers.Cne b (Int64.repr 0)) Hinv Hpid eq_refl).
Qed.

(** *** Calls through a monitor capability *)

(** For a capability the caller does not own, [cap_owner_get] returns [None], but
[Mon_get_pid] returns the invalid identifier 0, which the arm then tests. *)
Lemma sys_mon_target i (f : int64 -> option Types_kstate)
    (g : cap_t mon_t -> option (kernel_t * option nat * bool)) :
  (forall t c, t <> Int64.zero -> w2n t - 1 = c.(cdata).(mpid) ->
     cap_owner_get (kmon_tbl (kabs kb)) p (w2n i) = Some c ->
     sys_keep_spec (f t) (g c)) ->
  sys_keep_spec
    (let* t := Mon_get_pid kb pid i in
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
  wp_apply (Mon_get_pid_spec _ _ i Hwf Hpid).
  rewrite kabs_kmon_tbl in *.
  destruct (cap_owner_get (mon_table_abs (types_kstate_mon_table kb)) p (w2n i)) as [c|] eqn:Hc.
  - destruct Hpost as (v & Hv & Hva & ->).
    destruct (mon_target _ _ _ _ Hinv Hv Hva) as (Hz & Ht & _).
    apply wp_if_false.
    + by apply Int64.eq_false.
    + by apply Hf.
  - subst r. apply wp_if_true; [reflexivity|]. exact (sys_err _).
Qed.

Theorem syscall_mon_grant_spec i j :
  sys_op_spec pid (sys_keep pid (Syscall_mon_grant kb pid i j)) (exec_syscall_mon_grant (kabs kb) p i j).
Proof.
  apply sys_keep_ok. apply (sys_mon_target i (fun t => Mon_transfer kb pid j t)
    (fun ci => let '(ks', err) := exec_mon_transfer (kabs kb) p (w2n j) ci.(cdata).(mpid) in
               exec_syscall_ret1 ks' p false err)).
  intros t c Hz Ht _. pose proof (mon_transfer_spec kb pid _ j t Hinv Hpid eq_refl Hz) as X.
  rewrite Ht in X. exact (sys_op_of_cap_op _ _ X).
Qed.

Theorem syscall_tsl_grant_spec i j :
  sys_op_spec pid (sys_keep pid (Syscall_tsl_grant kb pid i j)) (exec_syscall_tsl_grant (kabs kb) p i j).
Proof.
  apply sys_keep_ok. apply (sys_mon_target i (fun t => Tsl_transfer kb pid j t)
    (fun ci => let '(ks', err) := exec_tsl_transfer (kabs kb) p (w2n j) ci.(cdata).(mpid) in
               exec_syscall_ret1 ks' p false err)).
  intros t c Hz Ht _. pose proof (tsl_transfer_spec kb pid _ j t Hinv Hpid eq_refl Hz) as X.
  rewrite Ht in X. exact (sys_op_of_cap_op _ _ X).
Qed.

Theorem syscall_mem_grant_spec i j :
  sys_op_spec pid (sys_keep pid (Syscall_mem_grant kb pid i j)) (exec_syscall_mem_grant (kabs kb) p i j).
Proof.
  apply sys_keep_ok. apply (sys_mon_target i (fun t => Mem_transfer kb pid j t)
    (fun ci => exec_syscall_finish p (exec_mem_transfer (kabs kb) p (w2n j) ci.(cdata).(mpid)))).
  intros t c Hz Ht _. pose proof (mem_transfer_spec kb pid _ j t Hinv Hpid eq_refl Hz) as X.
  rewrite Ht in X. exact (sys_op_of_cap_op _ _ X).
Qed.

(** *** PMP set *)

(** The specification decodes [reg] to an optional PMP entry, failing if it is too
large; Barocq compares the word with the number of slots and stores it as is. *)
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
  sys_op_spec pid (sys_keep pid (Syscall_mem_set kb pid i reg conf)) (exec_syscall_mem_set (kabs kb) p i reg conf).
Proof. apply sys_keep_ok. exact (sys_mem_set p pid i reg conf Hpid eq_refl). Qed.

Theorem syscall_mon_mem_set_spec i j reg conf :
  sys_op_spec pid (sys_keep pid (Syscall_mon_mem_set kb pid i j reg conf))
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

(** The bound on register indices, written [REG_CNT <= reg] or [reg >= num_regs]. *)
Lemma cmpu_reg_cnt reg :
  Int64.cmpu Integers.Cle (nat_to_int64 REG_CNT) reg = Int64.cmpu Integers.Cge reg Config_num_regs.
Proof. reflexivity. Qed.

Theorem syscall_mon_reg_set_spec i reg v :
  sys_op_spec pid (sys_keep pid (Syscall_mon_reg_set kb pid i reg v)) (exec_syscall_mon_reg_set (kabs kb) p i reg v).
Proof.
  apply sys_keep_ok. unfold Syscall_mon_reg_set, exec_syscall_mon_reg_set. cbv zeta.
  rewrite cmpu_reg_cnt. destruct (Int64.cmpu Integers.Cge reg Config_num_regs) eqn:Hc.
  - exact (sys_err _).
  - wp_norm_cond Hc. cap_op (mon_reg_set_spec kb pid _ i reg v Hinv Hpid eq_refl ltac:(word_lia)).
Qed.

(** *** Memory derive *)

(** The specification checks and decodes the permissions as a byte, Barocq as a word
masked with 255. *)
Theorem syscall_mem_derive_spec i cs b s perm :
  sys_op_spec pid (sys_keep pid (Syscall_mem_derive kb pid i cs b s perm))
    (exec_syscall_mem_derive (kabs kb) p i cs b s perm).
Proof.
  apply sys_keep_ok. unfold sys_keep_spec, Syscall_mem_derive, exec_syscall_mem_derive. cbv zeta.
  wp_branch.
  - rewrite decide_True; [exact (sys_err _)|].
    intros E. apply Hcond. by apply and_7_low_byte.
  - rewrite decide_False.
    2: { intros []. apply (f_equal int64_to_byte) in Hcond.
         by rewrite int64_to_byte_and, int64_to_byte_and_255, int64_to_byte_repr in Hcond by lia. }
    rewrite <- (int64_to_byte_and_255 perm).
    cap_op (mem_derive_spec kb pid _ i _ cs _ b _ s _ _
              Hinv Hpid eq_refl eq_refl eq_refl eq_refl Hcond eq_refl).
Qed.

(** *** Arms writing result registers *)

Context (pr : Types_proc_t).
Hypothesis Hpr : kb.(types_kstate_procs) !! p = Some pr.
Hypothesis Hregs : length pr.(types_proc_t_regs) = REG_CNT.

Lemma Hplt : p < PROC_CNT.
Proof. pose proof (lookup_lt_Some _ _ _ Hpr). by rewrite (repr_wf_nprocs _ (proj1 Hinv)) in *. Qed.

(** Barocq writes [a1]-[a3] in the arm, before the epilogue; the specification writes
them in the epilogue. *)
Local Ltac sys_ret_finish :=
  split; [| repr_finish];
  unfold exec_syscall_ret1, exec_syscall_ret2, exec_syscall_ret3, exec_syscall_ret4;
  barocq_simpl "abs"; record_simpl in *;
  repeat match goal with
  | H : ptable_reg_upd _ _ _ _ = Some ?T' |- context[?ks <| kptable := ?T' |>] =>
    rewrite (retl_reg_upd ks _ _ _ _ _ _ _ _ H) by done
  end;
  apply retl_eq; [reflexivity | regs_eq].

Local Ltac sys_ret :=
  pose proof (proj1 Hinv); pose proof (repr_wf_procs_wf _ (proj1 Hinv)); pose proof Hplt;
  ks_run; sys_ret_finish.

(** *** Introspection *)

(** For an empty slot the specification returns zero, while Barocq packs the slot like
any other. *)
Theorem syscall_mon_introspect_spec i j :
  sys_op_spec pid (sys_keep pid (Syscall_mon_introspect kb pid i j)) (exec_syscall_mon_introspect (kabs kb) p i j).
Proof.
  apply sys_keep_ok. unfold sys_keep_spec, Syscall_mon_introspect, exec_syscall_mon_introspect, exec_mon_introspect.
  change int64_to_nat with (w2n (W:=int64)). cbv zeta. rewrite kabs_kmon_tbl.
  pose proof (kinv_mon_wf _ Hinv) as Hwf.
  wp_apply (Mon_introspect_check_spec _ _ i j Hwf Hpid).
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
  sys_op_spec pid (sys_keep pid (Syscall_tsl_introspect kb pid i j)) (exec_syscall_tsl_introspect (kabs kb) p i j).
Proof.
  apply sys_keep_ok. unfold sys_keep_spec, Syscall_tsl_introspect, exec_syscall_tsl_introspect, exec_tsl_introspect.
  change int64_to_nat with (w2n (W:=int64)). cbv zeta. rewrite kabs_ktsl_tbl.
  pose proof (kinv_tsl_wf _ Hinv) as Hwf.
  wp_apply (Tsl_introspect_check_spec _ _ i j Hwf Hpid).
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
  sys_op_spec pid (sys_keep pid (Syscall_mem_introspect kb pid i j)) (exec_syscall_mem_introspect (kabs kb) p i j).
Proof.
  apply sys_keep_ok. unfold sys_keep_spec, Syscall_mem_introspect, exec_syscall_mem_introspect, exec_mem_introspect.
  change int64_to_nat with (w2n (W:=int64)). cbv zeta. rewrite kabs_kmem_tbl.
  pose proof (kinv_mem_wf _ Hinv) as Hwf.
  wp_apply (Mem_introspect_check_spec _ _ i j Hwf Hpid).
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

(** The specification checks the access and reads the register in one operation, Barocq
checks first ([Mon_reg_get_check]) and reads in the arm. *)
Theorem syscall_mon_reg_get_spec i reg :
  sys_op_spec pid (sys_keep pid (Syscall_mon_reg_get kb pid i reg)) (exec_syscall_mon_reg_get (kabs kb) p i reg).
Proof.
  apply sys_keep_ok. unfold sys_keep_spec, Syscall_mon_reg_get, exec_syscall_mon_reg_get. cbv zeta. rewrite cmpu_reg_cnt.
  destruct (Int64.cmpu Integers.Cge reg Config_num_regs) eqn:Hc.
  { exact (sys_err _). }
  wp_norm_cond Hc. change (Int64.unsigned Config_num_regs) with 32%Z in Hc.
  kinv_facts Hinv. pose proof (kinv_mon_inv _ Hinv) as Hmon_inv.
  unfold Mon_reg_get_check, exec_mon_reg_get. change int64_to_nat with (w2n (W:=int64)).
  rewrite kabs_kmon_tbl, kabs_kptable.
  pose proof Hplt. ks_run.
  all: cbn; record_simpl; cbn; abs_decide; cbv iota; sys_ret_finish.
Qed.

(** *** Yield to a monitored process *)

Hypothesis Hbusy : proc_busy_get (proc_abs pr) = true.

(** The specification always releases the caller on success, Barocq only if the next
process differs from it. *)
Theorem syscall_mon_yield_spec i :
  sys_op_spec pid (Syscall_mon_yield kb pid i) (exec_syscall_mon_yield (kabs kb) p i).
Proof.
  unfold sys_op_spec, Syscall_mon_yield, Mon_yield, exec_syscall_mon_yield. change int64_to_nat with (w2n (W:=int64)). cbv zeta.
  kinv_facts Hinv. pose proof (kinv_mon_inv _ Hinv) as Hmon_inv.
  rewrite kabs_kmon_tbl, kabs_kptable.
  ks_run.
  all: repeat progress (cbn; record_simpl; cbn; wp_post_rw; abs_decide).
  2-3: unfold Syscall_keep; split;
    [ rewrite (sys_finish_same _ false) by (record_simpl; done);
      barocq_simpl "abs"; record_simpl; reflexivity
    | repr_finish ].
  assert (Hne : types_mon_t_pid x <> pid).
  { intros E. rewrite E in *.
    proc_known Hpr. match goal with H : (_ || _)%bool = false |- _ => by rewrite Hbusy in H end. }
  split; [|repr_finish].
  unfold sys_finish, exec_release. record_simpl.
  rewrite Int64.eq_false by exact Hne.
  barocq_simpl "abs". record_simpl. wp_post_rw. barocq_esimpl "cond".
  destruct (ptable_busy_upd p false _); reflexivity.
Qed.

(** *** Invalid syscalls *)

Theorem syscall_invalid_spec :
  sys_op_spec pid (sys_keep pid (ret (kb <| types_kstate_errcode := Error_invalid_syscall |>)))
    (exec_syscall_invalid (kabs kb) p).
Proof. apply sys_keep_ok, sys_err. Qed.

End Arms.
