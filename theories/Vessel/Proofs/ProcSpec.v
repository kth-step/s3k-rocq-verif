From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Intop.
From S3K.ExecSem Require Import util config proc kernel.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Abs.
From S3K.Vessel.Lib Require Import WordRel.
From S3K.Verif Require Import Bits ProcAbs MemAbs KernelInv.
From S3K.Vessel.Proofs Require Import Ops Vessel Abs KernelAbs.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Functional step: the process helpers

The vessels of the [Proc] module at the decoded instance, against the
primitives of the specification on the abstract process table, as in
[ProcSpec.v]. Processes are not decoded: the reasoning on their state words,
registers and PMP entries is the same as there. The identifier [pid] is a
number, one-based. *)

(** A process identifier below [PROC_CNT] is far below [2^64]. *)
Lemma pid_small pid p : id_of pid = Some p -> p < PROC_CNT -> (Z.of_nat pid < Int64.modulus)%Z.
Proof.
  unfold id_of. case_decide; [done|]. intros [= <-] Hp.
  rewrite modulus64. lia.
Qed.

(** The index of the process: [pid - 1]. *)
Lemma pid_index pid p : id_of pid = Some p -> p < PROC_CNT -> sub_n pid (lit_n 1) = p.
Proof.
  intros Hpid Hp. pose proof (pid_small _ _ Hpid Hp) as Hs. unfold id_of in Hpid.
  case_decide; [done|]. injection Hpid as <-. change (lit_n 1) with 1.
  rewrite sub_n_small by lia. done.
Qed.

(** Setting the PMP entry [j] (as [ProcSpec.ptable_pmp_upd_set]). *)
Lemma ptable_pmp_upd_set procs p pr j conf pmp' :
  procs !! p = Some pr ->
  j < PMP_CNT -> length pr.(types_proc_t_pmp).(types_pmp_t_addr) = PMP_CNT ->
  pmp_abs pmp' = <[j := default pmpconf_zero conf]> (pmp_abs pr.(types_proc_t_pmp)) ->
  ptable_pmp_upd p (num2pmpreg_t j) conf (array_abs proc_abs procs) =
    Some (array_abs proc_abs (<[p := pr <| types_proc_t_pmp := pmp' |>]> procs)).
Proof.
  intros Hpr Hj Hlen Hpmp. unfold ptable_pmp_upd. rewrite (ptable_get_abs _ _ _ Hpr). cbn.
  rewrite pmp_abs_length, pmpreg_t2num_num2pmpreg_t, decide_True by lia.
  unfold ptable_set. rewrite array_abs_insert. do 2 f_equal.
  unfold proc_pmp_set, proc_abs. rewrite pmpreg_t2num_num2pmpreg_t by done.
  destruct pr. cbn -[pmp_abs] in *. rewrite Hpmp. by destruct conf.
Qed.

Section Specs.

Context (k : kstate_A) (pid p : nat) (pr : Types_proc_t).
Hypothesis Hw : procs_wf k.(ka_procs).
Hypothesis Hpid : id_of pid = Some p.
Hypothesis Hp : p < PROC_CNT.
Hypothesis Hpr : k.(ka_procs) !! p = Some pr.

Local Lemma Hregs : length pr.(types_proc_t_regs) = REG_CNT.
Proof. destruct Hw as [_ H]. by destruct (H _ _ Hpr). Qed.

Local Lemma Hpmps : length pr.(types_proc_t_pmp).(types_pmp_t_addr) = PMP_CNT.
Proof. destruct Hw as [_ H]. by destruct (H _ _ Hpr). Qed.

Local Ltac run :=
  cbn [ops_A aget aset ks_procs ks_set_procs pr_state pr_set_state pr_regs pr_set_regs pr_pmp
       pr_set_pmp pmp_addr pmp_set_addr pmp_cfg pmp_set_cfg n_sub n_lit w_lit w_and w_or w_not
       w_cmpu w_eq w_shl w_shru n2w reg_idx mbind option_bind];
  rewrite ?(pid_index _ _ Hpid Hp), ?Hpr; cbn [mbind option_bind ret Option.bind Option.ret].

Lemma Proc_get_state_A : Proc_get_state_G ops_A k pid = Some pr.(types_proc_t_state).
Proof. unfold Proc_get_state_G. run. done. Qed.

Lemma Proc_set_state_A st :
  Proc_set_state_G ops_A k pid st =
    Some (k <| ka_procs := <[p := pr <| types_proc_t_state := st |>]> k.(ka_procs) |>).
Proof.
  unfold Proc_set_state_G. run. unfold aset_A. rewrite decide_True; [done|].
  by apply lookup_lt_Some in Hpr.
Qed.

Lemma Proc_is_busy_A : Proc_is_busy_G ops_A k pid = Some (proc_busy_get (proc_abs pr)).
Proof. unfold Proc_is_busy_G. rewrite Proc_get_state_A. cbn. by rewrite proc_busy_get_word. Qed.

Lemma Proc_is_suspended_A : Proc_is_suspended_G ops_A k pid = Some (proc_suspend_get (proc_abs pr)).
Proof. unfold Proc_is_suspended_G. rewrite Proc_get_state_A. cbn. by rewrite proc_suspend_get_word. Qed.

Lemma Proc_can_acquire_A :
  Proc_can_acquire_G ops_A k pid =
    Some (negb (proc_busy_get (proc_abs pr) || proc_suspend_get (proc_abs pr))).
Proof.
  unfold Proc_can_acquire_G. rewrite Proc_get_state_A. cbn.
  by rewrite <- proc_can_acquire_word.
Qed.

(** An update of the state word, as an update of the abstract table. *)
Lemma state_upd (f : proc_t -> proc_t) st :
  f (proc_abs pr) = proc_abs (pr <| types_proc_t_state := st |>) ->
  ptable_upd p f (array_abs proc_abs k.(ka_procs)) =
    Some (array_abs proc_abs (<[p := pr <| types_proc_t_state := st |>]> k.(ka_procs))) /\
  procs_wf (<[p := pr <| types_proc_t_state := st |>]> k.(ka_procs)).
Proof.
  intros Hf. split; [eapply ptable_upd_abs; [exact Hpr | exact Hf]|].
  by apply (procs_wf_insert_same_pmp _ _ pr).
Qed.

Lemma Proc_acquire_A : exists procs',
  Proc_acquire_G ops_A k pid = Some (k <| ka_procs := procs' |>) /\
  ptable_busy_upd p true (array_abs proc_abs k.(ka_procs)) = Some (array_abs proc_abs procs') /\
  procs_wf procs'.
Proof.
  unfold Proc_acquire_G. rewrite Proc_get_state_A. cbn [mbind option_bind Option.bind].
  rewrite Proc_set_state_A. eexists. split; [reflexivity|]. apply state_upd.
  rewrite proc_busy_set_true_word. done.
Qed.

Lemma Proc_suspend_set_A b : exists procs',
  Proc_suspend_set_G ops_A k pid b = Some (k <| ka_procs := procs' |>) /\
  ptable_suspend_upd p b (array_abs proc_abs k.(ka_procs)) = Some (array_abs proc_abs procs') /\
  procs_wf procs'.
Proof.
  unfold Proc_suspend_set_G. rewrite Proc_get_state_A. cbn [mbind option_bind Option.bind Option.ret].
  destruct b; rewrite Proc_set_state_A; eexists; (split; [reflexivity|]); apply state_upd;
    rewrite proc_suspend_set_word; done.
Qed.

Lemma proc_release_A : exists procs',
  proc_release_G ops_A k pid = Some (k <| ka_procs := procs' |>) /\
  ptable_busy_upd p false (array_abs proc_abs k.(ka_procs)) = Some (array_abs proc_abs procs') /\
  procs_wf procs'.
Proof.
  unfold proc_release_G. rewrite Proc_get_state_A. cbn [mbind option_bind Option.bind].
  rewrite Proc_set_state_A. eexists. split; [reflexivity|]. apply state_upd.
  rewrite proc_busy_set_false_word. done.
Qed.

(** ** Registers *)

Lemma reg_idx_A r : Z.to_nat (Types_reg_t_to_Z r) = reg_t2num (reg_abs r).
Proof. by destruct r. Qed.

Lemma reg_t2num_lt r : reg_t2num (reg_abs r) < REG_CNT.
Proof. destruct r; compute; lia. Qed.

Lemma Proc_get_reg_idx_A reg :
  reg < REG_CNT ->
  Proc_get_reg_idx_G ops_A k pid reg = Some (proc_reg_get (proc_abs pr) reg).
Proof.
  intros Hr. unfold Proc_get_reg_idx_G. run.
  destruct (lookup_lt_is_Some_2 pr.(types_proc_t_regs) reg ltac:(rewrite Hregs; done)) as [v Hv].
  rewrite Hv. unfold proc_reg_get. cbn. by rewrite (list_lookup_total_correct _ _ _ Hv).
Qed.

Lemma Proc_get_reg_A r :
  Proc_get_reg_G ops_A k pid r = Some (proc_reg_get (proc_abs pr) (reg_t2num (reg_abs r))).
Proof.
  rewrite <- (Proc_get_reg_idx_A _ (reg_t2num_lt r)). unfold Proc_get_reg_G, Proc_get_reg_idx_G.
  cbn [ops_A reg_idx]. by rewrite reg_idx_A.
Qed.

Lemma Proc_set_reg_idx_A reg v :
  reg < REG_CNT -> exists procs',
  Proc_set_reg_idx_G ops_A k pid reg v = Some (k <| ka_procs := procs' |>) /\
  ptable_reg_upd p reg v (array_abs proc_abs k.(ka_procs)) = Some (array_abs proc_abs procs') /\
  procs_wf procs'.
Proof.
  intros Hr. unfold Proc_set_reg_idx_G. run. unfold aset_A.
  rewrite decide_True by (rewrite Hregs; done). cbn [mbind option_bind Option.bind].
  rewrite decide_True by (rewrite ?length_insert; by apply lookup_lt_Some in Hpr).
  eexists. split; [reflexivity|]. split.
  - unfold ptable_reg_upd. rewrite (ptable_get_abs _ _ _ Hpr). cbn [proc_abs pregs].
    rewrite decide_True by (rewrite Hregs; done). unfold ptable_set. rewrite array_abs_insert.
    done.
  - eapply procs_wf_insert_same_pmp; [eassumption | done | apply length_insert | done].
Qed.

Lemma Proc_set_reg_A r v : exists procs',
  Proc_set_reg_G ops_A k pid r v = Some (k <| ka_procs := procs' |>) /\
  ptable_reg_upd p (reg_t2num (reg_abs r)) v (array_abs proc_abs k.(ka_procs)) =
    Some (array_abs proc_abs procs') /\
  procs_wf procs'.
Proof.
  destruct (Proc_set_reg_idx_A _ v (reg_t2num_lt r)) as (procs' & H1 & H2 & H3).
  exists procs'. split; [|done]. rewrite <- H1. unfold Proc_set_reg_G, Proc_set_reg_idx_G.
  cbn [ops_A reg_idx]. by rewrite reg_idx_A.
Qed.

(** ** PMP entries *)

Lemma cfg_shift_A slot : slot < PMP_CNT ->
  Proc_pmp_cfg_shift_G ops_A slot = Int64.repr (8 * Z.of_nat slot).
Proof.
  intros Hs. unfold Proc_pmp_cfg_shift_G. cbn [ops_A w_shl n2w w_lit].
  rewrite shl_3; rewrite w2n_n2w_n; try (rewrite modulus64; unfold PMP_CNT in Hs; lia); done.
Qed.

Lemma Proc_pmp_is_set_A slot :
  slot < PMP_CNT ->
  Proc_pmp_is_set_G ops_A k pid slot =
    Some (bool_decide (is_Some (proc_pmp_get (proc_abs pr) (num2pmpreg_t slot)))).
Proof.
  intros Hs. unfold Proc_pmp_is_set_G. rewrite cfg_shift_A by done. run.
  f_equal. unfold Int64.cmpu. rewrite eq_dec_bool, <- bool_decide_not.
  rewrite pmp_abs_is_set by (rewrite Hpmps; unfold PMP_CNT in *; lia).
  unfold proc_pmp_get. cbn [proc_abs ppmp]. by rewrite pmpreg_t2num_num2pmpreg_t.
Qed.

Lemma Proc_pmp_set_A slot conf addr :
  slot < PMP_CNT -> exists procs',
  Proc_pmp_set_G ops_A k pid slot conf addr = Some (k <| ka_procs := procs' |>) /\
  ptable_pmp_upd p (num2pmpreg_t slot) (Some (pmpconf_of conf addr))
    (array_abs proc_abs k.(ka_procs)) = Some (array_abs proc_abs procs') /\
  procs_wf procs'.
Proof.
  intros Hs. unfold Proc_pmp_set_G. rewrite cfg_shift_A by done. run. unfold aset_A.
  rewrite decide_True by (rewrite Hpmps; done). cbn [mbind option_bind Option.bind].
  rewrite decide_True by (rewrite ?length_insert; by apply lookup_lt_Some in Hpr).
  eexists. split; [reflexivity|].
  assert (Hpmp : pmp_abs (pr.(types_proc_t_pmp) <| types_pmp_t_addr := <[slot := addr]> pr.(types_proc_t_pmp).(types_pmp_t_addr) |>
             <| types_pmp_t_cfg := Int64.or (Int64.and pr.(types_proc_t_pmp).(types_pmp_t_cfg) (Int64.not (byte_mask slot)))
                  (Int64.shl (Int64.and conf (Int64.repr 255)) (Int64.repr (8 * Z.of_nat slot))) |>) =
    <[slot := {| wpmp_conf := int64_to_byte conf; wpmp_addr := addr |}]> (pmp_abs pr.(types_proc_t_pmp))).
  { apply pmp_abs_set; rewrite ?Hpmps; unfold PMP_CNT in *; lia. }
  split.
  - apply ptable_pmp_upd_set; [done | done | apply Hpmps | exact Hpmp].
  - eapply procs_wf_set_pmp; [done | exact Hpmp | done].
Qed.

Lemma Proc_pmp_clear_A slot :
  slot < PMP_CNT -> exists procs',
  Proc_pmp_clear_G ops_A k pid slot = Some (k <| ka_procs := procs' |>) /\
  ptable_pmp_upd p (num2pmpreg_t slot) None (array_abs proc_abs k.(ka_procs)) =
    Some (array_abs proc_abs procs') /\
  procs_wf procs'.
Proof.
  intros Hs. unfold Proc_pmp_clear_G. rewrite cfg_shift_A by done. run. unfold aset_A.
  rewrite decide_True by (rewrite Hpmps; done). cbn [mbind option_bind Option.bind].
  rewrite decide_True by (rewrite ?length_insert; by apply lookup_lt_Some in Hpr).
  eexists. split; [reflexivity|].
  assert (Hpmp : pmp_abs (pr.(types_proc_t_pmp) <| types_pmp_t_addr := <[slot := Int64.repr 0]> pr.(types_proc_t_pmp).(types_pmp_t_addr) |>
             <| types_pmp_t_cfg := Int64.and pr.(types_proc_t_pmp).(types_pmp_t_cfg) (Int64.not (byte_mask slot)) |>) =
    <[slot := pmpconf_zero]> (pmp_abs pr.(types_proc_t_pmp))).
  { apply pmp_abs_clear; rewrite ?Hpmps; unfold PMP_CNT in *; lia. }
  split.
  - apply ptable_pmp_upd_set; [done | done | apply Hpmps | exact Hpmp].
  - eapply procs_wf_set_pmp; [done | exact Hpmp | done].
Qed.

End Specs.

(** A process below [PROC_CNT] exists, with all its registers and PMP entries. *)
Lemma proc_exists k p : procs_wf k.(ka_procs) -> p < PROC_CNT ->
  exists pr, k.(ka_procs) !! p = Some pr.
Proof. intros Hw Hp. destruct (procs_wf_proc _ _ Hw Hp) as (pr & Hpr & _). by exists pr. Qed.
