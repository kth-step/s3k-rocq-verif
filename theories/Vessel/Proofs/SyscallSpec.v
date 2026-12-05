From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Intop.
From S3K.ExecSem Require Import util config cap proc kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Abs.
From S3K.Vessel.Lib Require Import WordRel.
From S3K.Verif Require Import Bits ProcAbs MemAbs KernelAbs KernelInv Config.
From S3K.Vessel.Proofs Require Import Ops Vessel Abs KernelAbs ProcSpec CapSpec MonSpec TslSpec MemSpec.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Functional step: the arms of the syscall dispatch, part 1

The arms of [Syscall_dispatch_G] at the decoded instance against the
sub-handlers [exec_syscall_*], as in [SyscallSpec.v]. The arguments are the
registers of the caller: words, read as numbers by the dispatch ([w2n]). *)

(** ** The result of an arm

As [SyscallSpec.sys_finish]: the epilogue of the handler on the abstraction of
the state reached by the arm. The caller [ob] (one-based) is the process [p];
it is released when the arm selected another process. *)
Definition sys_finish_A (ob p : nat) (k' : kstate_A) : option (kernel_t * option nat * bool) :=
  match (if decide (k'.(ka_active) = ob) then Some (dabs k') else exec_release (dabs k') p) with
  | None => None
  | Some ks =>
      exec_syscall_retl ks p (id_of k'.(ka_active)) k'.(ka_reload) (<[ reg_a0 := k'.(ka_err) ]>)
  end.

Definition sys_op_A (ob p : nat) (m : option kstate_A) (a : option (kernel_t * option nat * bool)) : Prop :=
  exists k', m = Some k' /\ a = sys_finish_A ob p k' /\ repr_A k'.

Lemma ka_active_set_active k n : ka_active (k <| ka_active := n |>) = n. Proof. by destruct k. Qed.
Lemma ka_active_set_reload k b : ka_active (k <| ka_reload := b |>) = ka_active k. Proof. by destruct k. Qed.
Lemma ka_reload_set_active k n : ka_reload (k <| ka_active := n |>) = ka_reload k. Proof. by destruct k. Qed.
Lemma ka_reload_set_reload k b : ka_reload (k <| ka_reload := b |>) = b. Proof. by destruct k. Qed.
Lemma ka_active_set_procs k t : ka_active (k <| ka_procs := t |>) = ka_active k. Proof. by destruct k. Qed.
Lemma ka_reload_set_procs k t : ka_reload (k <| ka_procs := t |>) = ka_reload k. Proof. by destruct k. Qed.
Lemma ka_procs_set_procs k t : ka_procs (k <| ka_procs := t |>) = t. Proof. by destruct k. Qed.
Lemma kptable_set (ks : kernel_t) t : kptable (ks <| kptable := t |>) = t. Proof. by destruct ks. Qed.

(** Error codes compared with zero by the arms. *)
Lemma e_ne_access : Int64.cmp Integers.Cne err_invalid_access (Int64.repr 0) = true. Proof. reflexivity. Qed.
Lemma e_ne_state : Int64.cmp Integers.Cne err_invalid_state (Int64.repr 0) = true. Proof. reflexivity. Qed.
Lemma e_ne_success : Int64.cmp Integers.Cne (err_success 0) (Int64.repr 0) = false. Proof. reflexivity. Qed.

Lemma w2n_small w : (Z.of_nat (w2n w) < Int64.modulus)%Z.
Proof. apply (R_n64_lt_modulus w). reflexivity. Qed.

(** The slot argument of PMP set, as the specification decodes it. *)
Lemma pmp_slot_abs_slot_of reg : w2n reg <= PMP_CNT -> pmp_slot_abs (U32.of_u64 reg) = slot_of (w2n reg).
Proof.
  intros H. unfold pmp_slot_abs, slot_of, U32.of_u64. pose proof (Int64.unsigned_range reg).
  rewrite Int.unsigned_repr; [reflexivity|].
  unfold w2n, PMP_CNT in *. change Int.max_unsigned with 4294967295%Z. lia.
Qed.

(** The register bound of [Syscall_mon_reg_get] and [Syscall_mon_reg_set]. *)
Lemma cmpu_reg_cnt_A reg :
  Int64.cmpu Integers.Cle (nat_to_int64 REG_CNT) reg = bool_decide (32 <= w2n reg).
Proof. rewrite cmpu_le_nat. reflexivity. Qed.

(** ** The arms

For a syscall made by the process [p], with identifier [ob], in a state of the
invariant, where the handler has reset [reload]. *)

Section Arms.

Context (k : kstate_A) (ob p : nat).
Hypothesis Hinv : kinv_A k.
Hypothesis Hob : id_of ob = Some p.
Hypothesis Hact : k.(ka_active) = ob.
Hypothesis Hrel : k.(ka_reload) = false.

Local Lemma Hrepr : repr_A k.
Proof. apply Hinv. Qed.

(** An arm that keeps the caller running: the epilogue is [exec_syscall_ret1]. *)
Lemma sys_finish_same_A k' b :
  k'.(ka_active) = ob -> k'.(ka_reload) = b ->
  sys_finish_A ob p k' = exec_syscall_ret1 (dabs k') p b k'.(ka_err).
Proof. intros Ha Hb. unfold sys_finish_A. rewrite decide_True by done. rewrite Ha, Hob, Hb. reflexivity. Qed.

Lemma sys_op_of_op_A m a : op_A k m a -> sys_op_A ob p m (exec_syscall_finish p a).
Proof.
  intros (k' & -> & -> & Hr & Ha & Hl). exists k'. split_and!; [done | | done].
  rewrite (sys_finish_same_A k' false) by congruence. reflexivity.
Qed.

(** An arm that only sets the error code. *)
Lemma sys_err_A e : sys_op_A ob p (Some (k <| ka_err := e |>)) (exec_syscall_ret1 (dabs k) p false e).
Proof.
  exists (k <| ka_err := e |>). split_and!; [done | | by apply repr_A_set_err, Hrepr].
  rewrite (sys_finish_same_A _ false).
  - by rewrite dabs_set_err, ka_err_set_err.
  - by rewrite ka_active_set_err.
  - by rewrite ka_reload_set_err.
Qed.

(** *** Calls that do not branch on the arguments *)

Theorem syscall_pid_get_A :
  sys_op_A ob p (Some (Syscall_pid_get_G ops_A k ob)) (exec_syscall_pid_get (dabs k) p).
Proof.
  unfold Syscall_pid_get_G, exec_syscall_pid_get, err_success. cbn [ops_A ks_set_err n2e].
  destruct (proj1 (id_of_Some _ _) Hob) as [Hnz Hp]. replace (S p) with ob by lia.
  apply sys_err_A.
Qed.

Theorem syscall_sync_A :
  sys_op_A ob p (Some (Syscall_sync_G ops_A k)) (exec_syscall_sync (dabs k) p).
Proof.
  unfold Syscall_sync_G. cbn [ops_A ks_set_err ks_set_reload e_lit].
  eexists. split_and!; [reflexivity | | by apply repr_A_set_err, repr_A_set_reload, Hrepr].
  rewrite (sys_finish_same_A _ true).
  - rewrite dabs_set_err, dabs_set_reload, ka_err_set_err. reflexivity.
  - by rewrite ka_active_set_err, ka_active_set_reload.
  - by rewrite ka_reload_set_err, ka_reload_set_reload.
Qed.

Theorem syscall_yield_A :
  sys_op_A ob p (Some (Syscall_yield_G ops_A k)) (exec_syscall_yield (dabs k) p).
Proof.
  unfold Syscall_yield_G, exec_syscall_yield, sys_finish_A. cbn [ops_A ks_set_err ks_set_active n_lit e_lit].
  rewrite lit_0. destruct (proj1 (id_of_Some _ _) Hob) as [Hnz _].
  eexists. split_and!; [reflexivity | | by apply repr_A_set_err, repr_A_set_active, Hrepr].
  unfold sys_finish_A. rewrite ka_active_set_err, ka_active_set_active, decide_False by lia.
  rewrite dabs_set_err, dabs_set_active, ka_reload_set_err, ka_reload_set_active, Hrel, ka_err_set_err.
  by destruct (exec_release (dabs k) p).
Qed.

(** *** Operations with a specification ([op_A]) *)

Theorem syscall_mon_delete_A i :
  sys_op_A ob p (Mon_delete_G ops_A k ob (w2n i)) (exec_syscall_mon_delete (dabs k) p i).
Proof. exact (sys_op_of_op_A _ _ (mon_delete_A k ob p Hinv Hob (w2n i))). Qed.

Theorem syscall_mon_derive_A i cs :
  sys_op_A ob p (Mon_derive_G ops_A k ob (w2n i) (w2n cs)) (exec_syscall_mon_derive (dabs k) p i cs).
Proof. exact (sys_op_of_op_A _ _ (mon_derive_A k ob p Hinv Hob (w2n i) (w2n cs) (w2n_small cs))). Qed.

Theorem syscall_mon_revoke_A i :
  sys_op_A ob p (Mon_revoke_G ops_A k ob (w2n i)) (exec_syscall_mon_revoke (dabs k) p i).
Proof. exact (sys_op_of_op_A _ _ (mon_revoke_A k ob p Hinv Hob (w2n i))). Qed.

Theorem syscall_tsl_delete_A i :
  sys_op_A ob p (Tsl_delete_G ops_A k ob (w2n i)) (exec_syscall_tsl_delete (dabs k) p i).
Proof. exact (sys_op_of_op_A _ _ (tsl_delete_A k ob p Hinv Hob (w2n i))). Qed.

Theorem syscall_tsl_derive_A i cs ts :
  sys_op_A ob p (Tsl_derive_G ops_A k ob (w2n i) (w2n cs) (w2n ts))
    (exec_syscall_tsl_derive (dabs k) p i cs ts).
Proof. exact (sys_op_of_op_A _ _ (tsl_derive_A k ob p Hinv Hob (w2n i) (w2n cs) (w2n ts))). Qed.

Theorem syscall_tsl_revoke_A i :
  sys_op_A ob p (Tsl_revoke_G ops_A k ob (w2n i)) (exec_syscall_tsl_revoke (dabs k) p i).
Proof. exact (sys_op_of_op_A _ _ (tsl_revoke_A k ob p Hinv Hob (w2n i))). Qed.

Theorem syscall_mem_delete_A i :
  sys_op_A ob p (Mem_delete_G ops_A k ob (w2n i)) (exec_syscall_mem_delete (dabs k) p i).
Proof. exact (sys_op_of_op_A _ _ (mem_delete_A k ob p Hinv Hob (w2n i))). Qed.

Theorem syscall_mem_revoke_A i :
  sys_op_A ob p (Mem_revoke_G ops_A k ob (w2n i)) (exec_syscall_mem_revoke (dabs k) p i).
Proof. exact (sys_op_of_op_A _ _ (mem_revoke_A k ob p Hinv Hob (w2n i))). Qed.

Theorem syscall_mon_suspend_A i b :
  sys_op_A ob p (Mon_suspend_G ops_A k ob (w2n i) (Int64.cmpu Integers.Cne b (Int64.repr 0)))
    (exec_syscall_mon_suspend (dabs k) p i b).
Proof.
  assert (E : forall d : Decision (b <> Int64.zero),
             @bool_decide _ d = Int64.cmpu Integers.Cne b (Int64.repr 0)).
  { intros d. rewrite cmpu_ne_eq, eq_dec_bool. change (Int64.repr 0) with Int64.zero.
    rewrite <- bool_decide_not. apply bool_decide_ext. done. }
  unfold exec_syscall_mon_suspend. rewrite E.
  exact (sys_op_of_op_A _ _ (mon_suspend_A k ob p Hinv Hob (w2n i) _)).
Qed.

(** *** Calls through a monitor capability

The arms that first read the process controlled by capability [i]
([Mon_get_pid_A]: its identifier, one-based). *)
Lemma sys_mon_target_A i (f : nat -> option kstate_A)
    (g : cap_t mon_t -> option (kernel_t * option nat * bool)) :
  (forall c, cap_owner_get (dtable_abs k.(ka_mon)) p i = Some c ->
     sys_op_A ob p (f (S c.(cdata).(mpid))) (g c)) ->
  sys_op_A ob p
    (let* t := Mon_get_pid_G ops_A k ob i in
     if n_eq ops_A t (n_lit ops_A 0) then ret (ks_set_err ops_A k (e_lit ops_A (-2))) else f t)
    (match cap_owner_get (kmon_tbl (dabs k)) p i with
     | None => exec_syscall_ret1 (dabs k) p false err_invalid_access
     | Some ci => g ci
     end).
Proof.
  intros Hf. rewrite (Mon_get_pid_A k ob p Hinv Hob i).
  change (kmon_tbl (dabs k)) with (dtable_abs k.(ka_mon)).
  cbn [Option.bind Option.ret ops_A n_eq n_lit ks_set_err e_lit]. rewrite lit_0.
  destruct (cap_owner_get (dtable_abs k.(ka_mon)) p i) as [c|] eqn:Hc.
  - rewrite bool_decide_eq_false_2 by lia. by apply Hf.
  - rewrite bool_decide_eq_true_2 by done. apply sys_err_A.
Qed.

Theorem syscall_mon_grant_A i j :
  sys_op_A ob p (Syscall_mon_grant_G ops_A k ob (w2n i) (w2n j))
    (exec_syscall_mon_grant (dabs k) p i j).
Proof.
  unfold Syscall_mon_grant_G, exec_syscall_mon_grant. apply sys_mon_target_A. intros c _.
  apply (sys_op_of_op_A _ (Some (exec_mon_transfer (dabs k) p (w2n j) c.(cdata).(mpid)))).
  apply mon_transfer_A; [exact Hinv | exact Hob | apply id_of_Some; lia].
Qed.

Theorem syscall_tsl_grant_A i j :
  sys_op_A ob p (Syscall_tsl_grant_G ops_A k ob (w2n i) (w2n j))
    (exec_syscall_tsl_grant (dabs k) p i j).
Proof.
  unfold Syscall_tsl_grant_G, exec_syscall_tsl_grant. apply sys_mon_target_A. intros c _.
  apply (sys_op_of_op_A _ (Some (exec_tsl_transfer (dabs k) p (w2n j) c.(cdata).(mpid)))).
  apply tsl_transfer_A; [exact Hinv | exact Hob | apply id_of_Some; lia].
Qed.

Theorem syscall_mem_grant_A i j :
  sys_op_A ob p (Syscall_mem_grant_G ops_A k ob (w2n i) (w2n j))
    (exec_syscall_mem_grant (dabs k) p i j).
Proof.
  unfold Syscall_mem_grant_G, exec_syscall_mem_grant. apply sys_mon_target_A. intros c _.
  apply sys_op_of_op_A, mem_transfer_A; [exact Hinv | exact Hob | apply id_of_Some; lia].
Qed.

Theorem syscall_invalid_A :
  sys_op_A ob p (Some (k <| ka_err := Int64.repr (-1) |>)) (exec_syscall_invalid (dabs k) p).
Proof. apply sys_err_A. Qed.

(** *** Memory derive

The permissions are three bits, tested on the word and on the byte. *)
Theorem syscall_mem_derive_A i cs b s perm :
  sys_op_A ob p (Syscall_mem_derive_G ops_A k ob (w2n i) (w2n cs) (w2n b) (w2n s) perm)
    (exec_syscall_mem_derive (dabs k) p i cs b s perm).
Proof.
  unfold Syscall_mem_derive_G, exec_syscall_mem_derive.
  cbn [ops_A w_and w_lit w_cmpu e_lit ks_set_err]. change int64_to_nat with w2n.
  set (pm := Int64.and perm (Int64.repr 255)). rewrite cmpu_ne_eq, eq_dec_bool.
  destruct (decide (Int64.and pm (Int64.repr 7) = pm)) as [E|E].
  - rewrite bool_decide_eq_true_2 by done. cbn [negb].
    rewrite decide_False.
    2: { intros []. apply (f_equal int64_to_byte) in E. subst pm.
         by rewrite int64_to_byte_and, int64_to_byte_and_255, int64_to_byte_repr in E by lia. }
    rewrite <- (int64_to_byte_and_255 perm). fold pm.
    exact (sys_op_of_op_A _ _ (mem_derive_A k ob p Hinv Hob (w2n i) (w2n cs) (w2n b) (w2n s) pm
             (w2n_small b) (w2n_small s) E)).
  - rewrite bool_decide_eq_false_2 by done. cbn [negb].
    rewrite decide_True; [apply sys_err_A|].
    intros E'. apply E. subst pm. by apply and_7_low_byte.
Qed.

(** *** Registers of a monitored process *)

Theorem syscall_mon_reg_set_A i reg v :
  sys_op_A ob p (Syscall_mon_reg_set_G ops_A k ob (w2n i) (w2n reg) v)
    (exec_syscall_mon_reg_set (dabs k) p i reg v).
Proof.
  unfold Syscall_mon_reg_set_G, exec_syscall_mon_reg_set. cbn [ops_A n_cmpu n_lit e_lit ks_set_err].
  unfold cmp_n. rewrite lit_32, cmpu_reg_cnt_A. change int64_to_nat with w2n.
  case_bool_decide as Hr.
  - apply sys_err_A.
  - exact (sys_op_of_op_A _ _ (mon_reg_set_A k ob p Hinv Hob (w2n i) (w2n reg) v ltac:(unfold REG_CNT; lia))).
Qed.

(** *** PMP set *)

Lemma sys_mem_set_A ob' p' i reg conf :
  id_of ob' = Some p' ->
  sys_op_A ob p
    (if n_cmpu ops_A Cgt (w2n reg) (n_lit ops_A 8) then ret (ks_set_err ops_A k (e_lit ops_A (-3)))
     else Mem_pmp_set_G ops_A k ob' i (w2n reg) conf)
    (match word2pmpreg_opt reg with
     | None => exec_syscall_ret1 (dabs k) p false err_invalid_argument
     | Some pmpreg => exec_syscall_finish p (exec_mem_pmp_set (dabs k) p' i pmpreg (pmpconf_unpack conf))
     end).
Proof.
  intros Hob'. cbn [ops_A n_cmpu n_lit e_lit ks_set_err]. unfold cmp_n.
  change (lit_n 8) with 8. case_bool_decide as Hr.
  - rewrite word2pmpreg_opt_large by (unfold PMP_CNT; lia). apply sys_err_A.
  - rewrite word2pmpreg_opt_slot by (unfold PMP_CNT; lia).
    rewrite pmp_slot_abs_slot_of by (unfold PMP_CNT; lia).
    exact (sys_op_of_op_A _ _ (mem_pmp_set_A k ob' p' Hinv Hob' i (w2n reg) conf ltac:(unfold PMP_CNT; lia))).
Qed.

Theorem syscall_mem_set_A i reg conf :
  sys_op_A ob p (Syscall_mem_set_G ops_A k ob (w2n i) (w2n reg) conf)
    (exec_syscall_mem_set (dabs k) p i reg conf).
Proof. exact (sys_mem_set_A ob p (w2n i) reg conf Hob). Qed.

Theorem syscall_mon_mem_set_A i j reg conf :
  sys_op_A ob p (Syscall_mon_mem_set_G ops_A k ob (w2n i) (w2n j) (w2n reg) conf)
    (exec_syscall_mon_mem_set (dabs k) p i j reg conf).
Proof.
  unfold Syscall_mon_mem_set_G, exec_syscall_mon_mem_set. apply sys_mon_target_A. intros c _.
  apply sys_mem_set_A. apply id_of_Some. lia.
Qed.

(** *** Arms writing result registers

The caller exists. Its registers are written with [Proc_set_reg_G], whose
writes are part of the update of the registers of the epilogue
([KernelAbs.retl_reg_upd]), in another order. *)

Context (pr : Types_proc_t).
Hypothesis Hpr : k.(ka_procs) !! p = Some pr.

Local Lemma Hplt : p < PROC_CNT.
Proof. destruct (ra_procs _ Hrepr) as [Hl _]. apply lookup_lt_Some in Hpr. lia. Qed.

Lemma set_reg_A k1 r v :
  procs_wf k1.(ka_procs) -> exists procs',
  Proc_set_reg_G ops_A k1 ob r v = Some (k1 <| ka_procs := procs' |>) /\
  ptable_reg_upd p (reg_t2num (reg_abs r)) v (array_abs proc_abs k1.(ka_procs)) =
    Some (array_abs proc_abs procs') /\
  procs_wf procs'.
Proof.
  intros Hw. destruct (proc_exists _ _ Hw Hplt) as [pr1 Hpr1].
  exact (Proc_set_reg_A k1 ob p pr1 Hw Hob Hplt Hpr1 r v).
Qed.

Lemma retl_reg_upd_A ks T T' n v po b upd :
  ptable_reg_upd p n v T = Some T' -> n <> reg_pc -> kptable ks = T ->
  exec_syscall_retl (ks <| kptable := T' |>) p po b upd =
  exec_syscall_retl ks p po b (upd ∘ <[n := v]>).
Proof. intros H Hn <-. rewrite (retl_reg_upd ks _ T' p n v po b upd H Hn). by destruct ks. Qed.

(** Two updates of the registers writing the same values at distinct
registers, in any order (as in [SyscallSpec]). *)
Local Ltac regs_eq :=
  intros ?r; unfold compose; apply list_eq; intros ?i;
  rewrite !list_lookup_insert, ?length_insert;
  cbv beta iota delta [reg_a0 reg_a1 reg_a2 reg_a3 reg_t2num reg_abs];
  repeat case_decide; first [reflexivity | lia].

(** The writes of the arm, one by one. *)
Local Ltac set_regs :=
  repeat match goal with
  | |- context [Proc_set_reg_G ops_A ?k1 ob ?r ?v] =>
    let P := fresh "P" in let H := fresh "Hs" in let U := fresh "U" in let W := fresh "W" in
    destruct (set_reg_A k1 r v ltac:(first [exact (ra_procs _ Hrepr) | rewrite ka_procs_set_procs; assumption]))
      as (P & H & U & W);
    rewrite H; cbn [Option.bind Option.ret]
  end.

(** The end of an arm that wrote result registers and kept the caller running. *)
Local Ltac sys_ret_A :=
  eexists; split_and!; [reflexivity | |
    repeat first [apply repr_A_set_err | apply repr_A_set_procs; [assumption|]]; apply Hrepr];
  rewrite (sys_finish_same_A _ false)
    by (rewrite ?ka_active_set_err, ?ka_active_set_procs, ?ka_reload_set_err, ?ka_reload_set_procs; done);
  unfold exec_syscall_ret1, exec_syscall_ret2, exec_syscall_ret3, exec_syscall_ret4;
  rewrite ?ka_err_set_err, ?dabs_set_err;
  repeat (rewrite dabs_set_procs;
          erewrite retl_reg_upd_A by first [eassumption | reflexivity | vm_compute; lia]);
  apply retl_eq; [reflexivity | regs_eq].

(** *** Introspection *)

Theorem syscall_mon_introspect_A i j :
  sys_op_A ob p (Syscall_mon_introspect_G ops_A k ob (w2n i) (w2n j))
    (exec_syscall_mon_introspect (dabs k) p i j).
Proof.
  unfold Syscall_mon_introspect_G, exec_syscall_mon_introspect, exec_mon_introspect.
  change int64_to_nat with w2n. cbv zeta.
  change (kmon_tbl (dabs k)) with (dtable_abs k.(ka_mon)).
  pose proof (Mon_introspect_check_A k ob p Hinv Hob (w2n i) (w2n j)) as Hc.
  cbn [ops_A e_ne e_lit w_lit ks_set_err].
  destruct (cap_owner_get (dtable_abs k.(ka_mon)) p (w2n i)) as [c|].
  2: { rewrite Hc. cbn [Option.bind Option.ret]. rewrite e_ne_access. set_regs. sys_ret_A. }
  revert Hc. case_decide as Hd; intros Hc.
  2: { rewrite Hc. cbn [Option.bind Option.ret]. rewrite e_ne_access. set_regs. sys_ret_A. }
  destruct Hc as [-> Hlt]. cbn [Option.bind Option.ret]. rewrite e_ne_success.
  destruct (lookup_lt_is_Some_2 k.(ka_mon) (w2n j)) as [a Ha].
  { rewrite (dwf_len _ _ (kinv_mon_wf_A _ Hinv)). lia. }
  rewrite (Mon_introspect_raw_A k Hinv _ a Ha). cbn [Option.bind Option.ret].
  rewrite dtable_get, Ha. cbn [fmap option_fmap option_map].
  destruct (dcap_abs a); set_regs; sys_ret_A.
Qed.

Theorem syscall_tsl_introspect_A i j :
  sys_op_A ob p (Syscall_tsl_introspect_G ops_A k ob (w2n i) (w2n j))
    (exec_syscall_tsl_introspect (dabs k) p i j).
Proof.
  unfold Syscall_tsl_introspect_G, exec_syscall_tsl_introspect, exec_tsl_introspect.
  change int64_to_nat with w2n. cbv zeta.
  change (ktsl_tbl (dabs k)) with (dtable_abs k.(ka_tsl)).
  pose proof (Tsl_introspect_check_A k ob p Hinv Hob (w2n i) (w2n j)) as Hc.
  cbn [ops_A e_ne e_lit w_lit ks_set_err].
  destruct (cap_owner_get (dtable_abs k.(ka_tsl)) p (w2n i)) as [c|].
  2: { rewrite Hc. cbn [Option.bind Option.ret]. rewrite e_ne_access. set_regs. sys_ret_A. }
  revert Hc. case_decide as Hd; intros Hc.
  2: { rewrite Hc. cbn [Option.bind Option.ret]. rewrite e_ne_access. set_regs. sys_ret_A. }
  destruct Hc as [-> Hlt]. cbn [Option.bind Option.ret]. rewrite e_ne_success.
  destruct (lookup_lt_is_Some_2 k.(ka_tsl) (w2n j)) as [a Ha].
  { rewrite (dwf_len _ _ (kinv_tsl_wf_A _ Hinv)). lia. }
  rewrite (Tsl_introspect_raw0_A k Hinv _ a Ha), (Tsl_introspect_raw1_A k Hinv _ a Ha).
  cbn [Option.bind Option.ret].
  rewrite dtable_get, Ha. cbn [fmap option_fmap option_map].
  destruct (dcap_abs a); set_regs; sys_ret_A.
Qed.

Theorem syscall_mem_introspect_A i j :
  sys_op_A ob p (Syscall_mem_introspect_G ops_A k ob (w2n i) (w2n j))
    (exec_syscall_mem_introspect (dabs k) p i j).
Proof.
  unfold Syscall_mem_introspect_G, exec_syscall_mem_introspect, exec_mem_introspect.
  change int64_to_nat with w2n. cbv zeta.
  change (kmem_tbl (dabs k)) with (dtable_abs k.(ka_mem)).
  pose proof (Mem_introspect_check_A k ob p Hinv Hob (w2n i) (w2n j)) as Hc.
  cbn [ops_A e_ne e_lit w_lit ks_set_err].
  destruct (cap_owner_get (dtable_abs k.(ka_mem)) p (w2n i)) as [c|].
  2: { rewrite Hc. cbn [Option.bind Option.ret]. rewrite e_ne_access. set_regs. sys_ret_A. }
  revert Hc. case_decide as Hd; intros Hc.
  2: { rewrite Hc. cbn [Option.bind Option.ret]. rewrite e_ne_access. set_regs. sys_ret_A. }
  destruct Hc as [-> Hlt]. cbn [Option.bind Option.ret]. rewrite e_ne_success.
  destruct (lookup_lt_is_Some_2 k.(ka_mem) (w2n j)) as [a Ha].
  { rewrite (dwf_len _ _ (kinv_mem_wf_A _ Hinv)). lia. }
  rewrite (Mem_introspect_raw_A k Hinv _ a Ha), (Mem_introspect_base_A k Hinv _ a Ha),
    (Mem_introspect_size_A k Hinv _ a Ha).
  cbn [Option.bind Option.ret].
  rewrite dtable_get, Ha. cbn [fmap option_fmap option_map].
  destruct (dcap_abs a); set_regs; sys_ret_A.
Qed.

(** *** Reading a register of a monitored process *)

Theorem syscall_mon_reg_get_A i reg :
  sys_op_A ob p (Syscall_mon_reg_get_G ops_A k ob (w2n i) (w2n reg))
    (exec_syscall_mon_reg_get (dabs k) p i reg).
Proof.
  unfold Syscall_mon_reg_get_G, exec_syscall_mon_reg_get, exec_mon_reg_get. cbv zeta.
  cbn [ops_A n_cmpu n_lit e_lit e_ne w_lit ks_set_err aget ks_mon mc_pid].
  unfold cmp_n. rewrite lit_32, cmpu_reg_cnt_A. change int64_to_nat with w2n.
  case_bool_decide as Hr; [apply sys_err_A|].
  change (kmon_tbl (dabs k)) with (dtable_abs k.(ka_mon)).
  change (kptable (dabs k)) with (array_abs proc_abs k.(ka_procs)).
  pose proof (Mon_reg_get_check_A k ob p Hinv Hob (w2n i)) as Hc.
  pose proof (mon_access k ob p Hinv Hob (w2n i)) as Hacc.
  destruct (cap_owner_get (dtable_abs k.(ka_mon)) p (w2n i)) as [c|].
  2: { rewrite Hc. cbn [Option.bind Option.ret]. rewrite e_ne_access. set_regs. sys_ret_A. }
  destruct Hc as (pr' & Hpr' & Hc). destruct Hacc as [_ (a & Ha & Hnz & Ho & ->)].
  rewrite Hc. cbn [Option.bind Option.ret]. cbn [cdata mpid] in Hpr' |- *.
  rewrite (ptable_get_abs _ _ _ Hpr'). cbn beta iota.
  pose proof (ra_procs _ Hrepr) as Hw.
  rewrite decide_False; cycle 1.
  { cbn [proc_abs pregs]. destruct Hw as [_ H]. destruct (H _ _ Hpr') as [-> _]. tauto. }
  destruct (proc_busy_get (proc_abs pr')).
  - rewrite e_ne_state. set_regs. sys_ret_A.
  - rewrite e_ne_success. rewrite Ha. cbn [Option.bind Option.ret].
    destruct (kinv_mon_pid k _ a Hinv Ha Hnz) as [Hid Hp].
    rewrite (Proc_get_reg_idx_A k _ _ pr' Hw Hid Hp Hpr' (w2n reg)) by (unfold REG_CNT; lia).
    cbn [Option.bind Option.ret]. set_regs. sys_ret_A.
Qed.

(** *** Yield to a monitored process

The caller is running, so it cannot be the process it yields to. *)

Hypothesis Hbusy : proc_busy_get (proc_abs pr) = true.

Theorem syscall_mon_yield_A i :
  sys_op_A ob p (Mon_yield_G ops_A k ob (w2n i)) (exec_syscall_mon_yield (dabs k) p i).
Proof.
  unfold Mon_yield_G, exec_syscall_mon_yield. change int64_to_nat with w2n. cbv zeta.
  change (kmon_tbl (dabs k)) with (dtable_abs k.(ka_mon)).
  change (kptable (dabs k)) with (array_abs proc_abs k.(ka_procs)).
  pose proof (mon_access k ob p Hinv Hob (w2n i)) as Hacc.
  destruct (cap_owner_get (dtable_abs k.(ka_mon)) p (w2n i)) as [c|].
  2: { rewrite Hacc. cbn [Option.bind Option.ret negb ops_A ks_set_err e_lit]. apply sys_err_A. }
  destruct Hacc as [-> (a & Ha & Hnz & Ho & ->)].
  cbn [Option.bind Option.ret negb ops_A ks_set_err ks_set_active ks_set_reload e_lit aget ks_mon mc_pid
    cdata mpid].
  rewrite Ha. cbn [Option.bind Option.ret].
  pose proof (ra_procs _ Hrepr) as Hw.
  destruct (kinv_mon_pid k _ a Hinv Ha Hnz) as [Hid Hp].
  destruct (proc_exists _ _ Hw Hp) as [pr' Hpr'].
  rewrite decide_True by (rewrite array_abs_length; destruct Hw as [-> _]; done).
  rewrite (ptable_get_abs _ _ _ Hpr'). cbn beta iota.
  rewrite (Proc_can_acquire_A k _ _ pr' Hid Hp Hpr'). cbn [Option.bind Option.ret].
  destruct (proc_busy_get (proc_abs pr') || proc_suspend_get (proc_abs pr'))%bool eqn:Hb;
    cbn [negb]; [apply sys_err_A|].
  (* the caller is busy, so it is not the process yielded to *)
  assert (Hne : ma_pid a <> ob).
  { intros E. pose proof Hid as Hid'. rewrite E, Hob in Hid'. injection Hid' as Hpe.
    rewrite E, <- Hpe, Hpr in Hpr'. injection Hpr' as <-. by rewrite Hbusy in Hb. }
  destruct (Proc_acquire_A k _ _ pr' Hw Hid Hp Hpr') as (procs' & Hacq & Hu & Hw').
  rewrite Hacq. cbn [Option.bind Option.ret]. rewrite Hu.
  eexists. split_and!; [reflexivity | |
    by apply repr_A_set_err, repr_A_set_reload, repr_A_set_active, repr_A_set_procs, Hrepr].
  unfold sys_finish_A, exec_release.
  rewrite ka_active_set_err, ka_active_set_reload, ka_active_set_active, decide_False by done.
  rewrite ka_reload_set_err, ka_reload_set_reload, ka_err_set_err, Hid.
  rewrite dabs_set_err, dabs_set_reload, dabs_set_active, dabs_set_procs, kptable_set.
  destruct (ptable_busy_upd p false (array_abs proc_abs procs')); reflexivity.
Qed.

End Arms.
