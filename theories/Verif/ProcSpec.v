From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util config proc kernel.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Import Wp Arith WpTactics Bits Abs ProcAbs KernelAbs KernelInv.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Specifications of the process helpers

Each helper of the [Proc] module has one specification, stated on the
abstraction of the process table, [array_abs proc_abs kb.(types_kstate_procs)]
(the normal form of [kptable (kabs kb)]): the process [pid] (one-based) is [p]
(zero-based), below [PROC_CNT], and the process table satisfies [procs_wf]. No
concrete process record is needed.

- A read returns the abstract process [proc] found by [ptable_get], and how
  its result is computed from [proc], as the specification computes it.
- An update returns the state with a new process table [procs'], whose
  abstraction is the result of the primitive of the specification, and which
  keeps [procs_wf]. *)

(** ** Processes of a well-represented state *)

Lemma procs_wf_proc procs p :
  procs_wf procs -> p < PROC_CNT ->
  exists pr, procs !! p = Some pr /\
             length pr.(types_proc_t_regs) = REG_CNT /\
             length pr.(types_proc_t_pmp).(types_pmp_t_addr) = PMP_CNT.
Proof.
  intros [Hn Hw] Hp.
  destruct (lookup_lt_is_Some_2 procs p) as [pr Hpr]; [lia|].
  exists pr. destruct (Hw p pr Hpr) as (_ & Hr & Hm). done.
Qed.

Lemma kinv_proc kb p :
  kinv kb -> p < PROC_CNT ->
  exists pr, kb.(types_kstate_procs) !! p = Some pr /\
             length pr.(types_proc_t_regs) = REG_CNT /\
             length pr.(types_proc_t_pmp).(types_pmp_t_addr) = PMP_CNT.
Proof. intros Hinv. apply procs_wf_proc, repr_wf_procs_wf, Hinv. Qed.

(** ** The representation invariant under updates *)

(** The configuration of the syscall ABI is a valid PMP entry. *)
Lemma pmpconf_unpack_repr_wf raw : pmpconf_repr_wf (pmpconf_unpack raw).
Proof.
  right. cbn. apply Byte.same_bits_eq; intros k Hk. change Byte.zwordsize with 8%Z in Hk.
  rewrite !Byte.bits_or, !Byte.bits_and by (change Byte.zwordsize with 8%Z; lia).
  rewrite Byte.bits_or, Byte.bits_and by (change Byte.zwordsize with 8%Z; lia).
  destruct (Byte.testbit (Byte.repr 24) k), (Byte.testbit (Byte.repr 7) k),
           (Byte.testbit (int64_to_byte _) k); done.
Qed.

Lemma pmpconf_zero_repr_wf : pmpconf_repr_wf pmpconf_zero.
Proof. by left. Qed.

(** Setting a PMP entry of a process to a valid one preserves the invariant. *)
Lemma procs_wf_set_pmp procs p pr n c pmp' :
  procs !! p = Some pr ->
  pmp_abs pmp' = <[n := c]> (pmp_abs pr.(types_proc_t_pmp)) ->
  pmpconf_repr_wf c ->
  procs_wf procs ->
  procs_wf (<[p := pr <| types_proc_t_pmp := pmp' |>]> procs).
Proof.
  intros Hpr Hpmp Hc Hwf. apply (procs_wf_insert _ _ pr); [done | | | done | done | done].
  - barocq_simpl "records" goal. rewrite Hpmp.
    apply Forall_insert; [|done]. destruct Hwf as [_ Hwf]. by destruct (Hwf p pr Hpr) as ([? _] & _).
  - barocq_simpl "records" goal. rewrite <- !pmp_abs_length, Hpmp. apply length_insert.
Qed.

(** ** The abstraction of a process *)

Lemma ptable_get_abs (procs : list Types_proc_t) p pr :
  procs !! p = Some pr -> ptable_get p (array_abs proc_abs procs) = Some (proc_abs pr).
Proof. intros Hpr. unfold ptable_get. rewrite array_abs_lookup. by rewrite Hpr. Qed.

(** Used by [abs_step] on the abstract side. *)
Elpi Barocq.rewrite "prim" ptable_get_abs.

(** An update of a process, as the abstraction of the concrete update. *)
Lemma ptable_upd_abs (procs : list Types_proc_t) p pr (f : proc_t -> proc_t) pr' :
  procs !! p = Some pr -> f (proc_abs pr) = proc_abs pr' ->
  ptable_upd p f (array_abs proc_abs procs) = Some (array_abs proc_abs (<[p := pr']> procs)).
Proof.
  intros Hpr Hf. unfold ptable_upd. rewrite (ptable_get_abs _ _ _ Hpr), Hf.
  unfold ptable_set. by rewrite array_abs_insert.
Qed.

(** The results of the primitives updating a process, as explicit updates of
the table: for reasoning about several updates of the same process. *)
Lemma ptable_reg_upd_Some p n v T T' :
  ptable_reg_upd p n v T = Some T' ->
  exists proc, ptable_get p T = Some proc /\ n < length proc.(pregs) /\
               T' = ptable_set p (proc_reg_set n v proc) T.
Proof.
  unfold ptable_reg_upd. destruct (ptable_get p T) as [proc|]; [|done].
  case_decide; [|done]. intros [= <-]. by exists proc.
Qed.

Lemma ptable_busy_upd_Some p b T T' :
  ptable_busy_upd p b T = Some T' ->
  exists proc, ptable_get p T = Some proc /\ T' = ptable_set p (proc_busy_set b proc) T.
Proof.
  unfold ptable_busy_upd, ptable_upd. destruct (ptable_get p T) as [proc|]; [|done].
  intros [= <-]. by exists proc.
Qed.

Lemma ptable_get_set_eq p proc proc' T :
  ptable_get p T = Some proc' -> ptable_get p (ptable_set p proc T) = Some proc.
Proof.
  unfold ptable_get, ptable_set. intros H.
  apply list_lookup_insert_eq. by eapply lookup_lt_Some.
Qed.

Lemma ptable_set_set_eq p proc proc' T :
  ptable_set p proc (ptable_set p proc' T) = ptable_set p proc T.
Proof. unfold ptable_set. apply list_insert_insert_eq. Qed.

(** Updating a process in a way its abstraction does not see leaves the
abstraction of the state unchanged. *)
Lemma kabs_set_proc_same kb p pr pr' :
  kb.(types_kstate_procs) !! p = Some pr -> proc_abs pr' = proc_abs pr ->
  kabs (kb <| types_kstate_procs := <[p := pr']> kb.(types_kstate_procs) |>) = kabs kb.
Proof.
  intros Hpr Habs. rewrite kabs_set_types_kstate_procs, array_abs_insert, Habs.
  rewrite list_insert_id by (by rewrite array_abs_lookup, Hpr).
  rewrite <- kabs_kptable. by destruct (kabs kb).
Qed.

(** Where the concrete process [pr] is known ([Hpr : procs !! p = Some pr]),
replace the abstract process that a specification returned, and the lookup
in the goal, by [proc_abs pr]. *)
Ltac proc_known Hpr :=
  try rewrite (ptable_get_abs _ _ _ Hpr);
  repeat match goal with
  | H : ptable_get _ (array_abs proc_abs _) = Some ?y |- _ =>
    is_var y; rewrite (ptable_get_abs _ _ _ Hpr) in H; injection H as <-
  end.

(** Turn the index [pid - 1] into a variable [q] with [w2n q = p], and
substitute [p]: the concrete code then reads the table at [w2n q], where the
hypotheses about [p] are. *)
Ltac pid_index Hpid :=
  let Hq := fresh "Hq" in
  pose proof (id_abs_index _ _ Hpid) as Hq;
  set (q := Int64.sub _ (Int64.repr 1)) in Hq |- *; clearbody q; subst.

(** ** The state word

[Proc_get_state] and [Proc_set_state] access the state word of the process,
which the specification only sees through the flags of [proc_busy_get] and
[proc_suspend_get]. Their specifications are concrete. *)

Section State.

Context (kb : Types_kstate) (pid : int64) (p : nat) (pr : Types_proc_t).
Hypothesis Hpid : pid_abs pid = Some p.
Hypothesis Hpr : kb.(types_kstate_procs) !! p = Some pr.

Lemma Proc_get_state_spec :
  wp (Proc_get_state kb pid) (fun st => st = pr.(types_proc_t_state)).
Proof. unfold Proc_get_state. pid_index Hpid. wp_run. idx_norm. congruence. Qed.

Lemma Proc_set_state_spec st :
  wp (Proc_set_state kb pid st)
     (fun kb' => kb' = kb <| types_kstate_procs :=
        <[p := pr <| types_proc_t_state := st |>]> kb.(types_kstate_procs) |>).
Proof. unfold Proc_set_state. pid_index Hpid. wp_run. idx_norm. congruence. Qed.

(** A new state word keeps the invariant. *)
Lemma procs_wf_set_state st :
  procs_wf kb.(types_kstate_procs) ->
  procs_wf (<[p := pr <| types_proc_t_state := st |>]> kb.(types_kstate_procs)).
Proof. intros Hw. by apply (procs_wf_insert_same_pmp _ _ pr). Qed.

End State.

(** ** Specifications of the helpers *)

Section Specs.

Context (kb : Types_kstate) (pid : int64) (p : nat).
Hypothesis Hw : procs_wf kb.(types_kstate_procs).
Hypothesis Hpid : pid_abs pid = Some p.
Hypothesis Hp : p < PROC_CNT.

(** *** Registers *)

Lemma Proc_get_reg_spec r :
  wp (Proc_get_reg kb pid r) (fun v => exists proc,
    ptable_get p (array_abs proc_abs kb.(types_kstate_procs)) = Some proc /\
    length proc.(pregs) = REG_CNT /\
    v = proc_reg_get proc (reg_t2num (reg_abs r))).
Proof.
  destruct (procs_wf_proc _ _ Hw Hp) as (pr & Hpr & Hregs & _).
  unfold Proc_get_reg. pid_index Hpid.
  assert (Hrng : reg_t2num (reg_abs r) < length pr.(types_proc_t_regs))
    by (rewrite Hregs; destruct r; compute; lia).
  rewrite <- reg_abs_index in Hrng |- *. wp_run. idx_norm.
  exists (proc_abs pr). split_and!; [exact (ptable_get_abs _ _ _ Hpr) | by rewrite proc_abs_pregs |].
  unfold proc_reg_get. rewrite proc_abs_pregs. symmetry. by apply list_lookup_total_correct.
Qed.

Lemma Proc_set_reg_spec r v :
  wp (Proc_set_reg kb pid r v) (fun kb' => exists procs',
    kb' = kb <| types_kstate_procs := procs' |> /\
    ptable_reg_upd p (reg_t2num (reg_abs r)) v (array_abs proc_abs kb.(types_kstate_procs)) =
      Some (array_abs proc_abs procs') /\
    procs_wf procs').
Proof.
  destruct (procs_wf_proc _ _ Hw Hp) as (pr & Hpr & Hregs & _).
  unfold Proc_set_reg. pid_index Hpid.
  assert (Hrng : reg_t2num (reg_abs r) < length pr.(types_proc_t_regs))
    by (rewrite Hregs; destruct r; compute; lia).
  rewrite <- reg_abs_index in Hrng |- *. wp_run. idx_norm. simplify_eq.
  eexists. split_and!; [reflexivity | | apply (procs_wf_insert_same_pmp _ _ pr); [done | done | done | apply length_insert | done]].
  unfold ptable_reg_upd. rewrite (ptable_get_abs _ _ _ Hpr). cbn.
  rewrite decide_True by done. unfold ptable_set. rewrite array_abs_insert.
  by rewrite proc_abs_set_types_proc_t_regs.
Qed.

(** The register [reg], below the number of registers. *)
Lemma Proc_get_reg_idx_spec reg :
  w2n reg < REG_CNT ->
  wp (Proc_get_reg_idx kb pid reg) (fun v => exists proc,
    ptable_get p (array_abs proc_abs kb.(types_kstate_procs)) = Some proc /\
    length proc.(pregs) = REG_CNT /\
    v = proc_reg_get proc (w2n reg)).
Proof.
  intros Hreg. destruct (procs_wf_proc _ _ Hw Hp) as (pr & Hpr & Hregs & _).
  unfold Proc_get_reg_idx. pid_index Hpid. wp_run. idx_norm.
  exists (proc_abs pr). split_and!; [exact (ptable_get_abs _ _ _ Hpr) | by rewrite proc_abs_pregs |].
  unfold proc_reg_get. rewrite proc_abs_pregs. symmetry. by apply list_lookup_total_correct.
Qed.

Lemma Proc_set_reg_idx_spec reg v :
  w2n reg < REG_CNT ->
  wp (Proc_set_reg_idx kb pid reg v) (fun kb' => exists procs',
    kb' = kb <| types_kstate_procs := procs' |> /\
    ptable_reg_upd p (w2n reg) v (array_abs proc_abs kb.(types_kstate_procs)) =
      Some (array_abs proc_abs procs') /\
    procs_wf procs').
Proof.
  intros Hreg. destruct (procs_wf_proc _ _ Hw Hp) as (pr & Hpr & Hregs & _).
  unfold Proc_set_reg_idx. pid_index Hpid. wp_run. idx_norm. simplify_eq.
  eexists. split_and!; [reflexivity | | apply (procs_wf_insert_same_pmp _ _ pr); [done | done | done | apply length_insert | done]].
  unfold ptable_reg_upd. rewrite (ptable_get_abs _ _ _ Hpr). cbn.
  rewrite decide_True by lia. unfold ptable_set. rewrite array_abs_insert.
  by rewrite proc_abs_set_types_proc_t_regs.
Qed.

(** *** State flags *)

(** The specification reads the registers of the process after this test,
which is why their number is returned. *)
Lemma Proc_is_busy_spec :
  wp (Proc_is_busy kb pid) (fun b => exists proc,
    ptable_get p (array_abs proc_abs kb.(types_kstate_procs)) = Some proc /\
    length proc.(pregs) = REG_CNT /\
    proc_busy_get proc = b).
Proof.
  destruct (procs_wf_proc _ _ Hw Hp) as (pr & Hpr & Hregs & _).
  unfold Proc_is_busy. wp_apply (Proc_get_state_spec kb pid p pr Hpid Hpr). wp_run. subst.
  exists (proc_abs pr). split_and!; [exact (ptable_get_abs _ _ _ Hpr) | by rewrite proc_abs_pregs |].
  by rewrite proc_busy_get_word.
Qed.

Lemma Proc_is_suspended_spec :
  wp (Proc_is_suspended kb pid) (fun b => exists proc,
    ptable_get p (array_abs proc_abs kb.(types_kstate_procs)) = Some proc /\
    proc_suspend_get proc = b).
Proof.
  destruct (procs_wf_proc _ _ Hw Hp) as (pr & Hpr & _).
  unfold Proc_is_suspended. wp_apply (Proc_get_state_spec kb pid p pr Hpid Hpr). wp_run. subst.
  exists (proc_abs pr). split; [exact (ptable_get_abs _ _ _ Hpr)|].
  by rewrite proc_suspend_get_word.
Qed.

(** The result is the negation of the test of the specification. *)
Lemma Proc_can_acquire_spec :
  wp (Proc_can_acquire kb pid) (fun b => exists proc,
    ptable_get p (array_abs proc_abs kb.(types_kstate_procs)) = Some proc /\
    if b then (proc_busy_get proc || proc_suspend_get proc)%bool = false
    else (proc_busy_get proc || proc_suspend_get proc)%bool = true).
Proof.
  destruct (procs_wf_proc _ _ Hw Hp) as (pr & Hpr & _).
  unfold Proc_can_acquire. wp_apply (Proc_get_state_spec kb pid p pr Hpid Hpr). wp_run. subst.
  exists (proc_abs pr). split; [exact (ptable_get_abs _ _ _ Hpr)|].
  pose proof (proc_can_acquire_word (proc_abs pr)) as E. cbn [pstate proc_abs] in E.
  change Proc_proc_STATE_ACQUIRED with (Int64.repr 1). change Proc_proc_STATE_SUSPENDED with (Int64.repr 2).
  rewrite E. by destruct (_ || _)%bool.
Qed.

Lemma Proc_acquire_spec :
  wp (Proc_acquire kb pid) (fun kb' => exists procs',
    kb' = kb <| types_kstate_procs := procs' |> /\
    ptable_busy_upd p true (array_abs proc_abs kb.(types_kstate_procs)) =
      Some (array_abs proc_abs procs') /\
    procs_wf procs').
Proof.
  destruct (procs_wf_proc _ _ Hw Hp) as (pr & Hpr & _).
  unfold Proc_acquire. wp_apply (Proc_get_state_spec kb pid p pr Hpid Hpr). subst.
  eapply wp_mono; [apply (Proc_set_state_spec kb pid p pr Hpid Hpr)|]. intros kb' ->.
  eexists. split_and!; [reflexivity | | by apply procs_wf_set_state].
  apply (ptable_upd_abs _ _ pr); [done|].
  rewrite proc_busy_set_true_word, proc_abs_set_types_proc_t_state. done.
Qed.

Lemma Proc_suspend_set_spec b :
  wp (Proc_suspend_set kb pid b) (fun kb' => exists procs',
    kb' = kb <| types_kstate_procs := procs' |> /\
    ptable_suspend_upd p b (array_abs proc_abs kb.(types_kstate_procs)) =
      Some (array_abs proc_abs procs') /\
    procs_wf procs').
Proof.
  destruct (procs_wf_proc _ _ Hw Hp) as (pr & Hpr & _).
  unfold Proc_suspend_set. wp_apply (Proc_get_state_spec kb pid p pr Hpid Hpr). wp_run.
  all: subst; eapply wp_mono; [apply (Proc_set_state_spec kb pid p pr Hpid Hpr)|]; intros kb' ->.
  all: eexists; split_and!; [reflexivity | | by apply procs_wf_set_state].
  all: apply (ptable_upd_abs _ _ pr); [done|].
  all: rewrite proc_suspend_set_word, proc_abs_set_types_proc_t_state; done.
Qed.

(** *** PMP entries

The entry [slot] (zero-based), below the number of entries. *)

Lemma Proc_pmp_is_set_spec slot :
  w2n slot < PMP_CNT ->
  wp (Proc_pmp_is_set kb pid slot) (fun b => exists proc,
    ptable_get p (array_abs proc_abs kb.(types_kstate_procs)) = Some proc /\
    if b then is_Some (proc_pmp_get proc (num2pmpreg_t (w2n slot)))
    else proc_pmp_get proc (num2pmpreg_t (w2n slot)) = None).
Proof.
  intros Hs. destruct (procs_wf_proc _ _ Hw Hp) as (pr & Hpr & _ & Hlen).
  unfold Proc_pmp_is_set, Proc_pmp_cfg_shift. pid_index Hpid.
  rewrite shl_3 by (unfold PMP_CNT in *; lia). wp_run. idx_norm.
  rewrite cmpu_ne_eq, pmp_abs_is_set by (unfold PMP_CNT in *; lia).
  exists (proc_abs pr). split; [exact (ptable_get_abs _ _ _ Hpr)|].
  unfold proc_pmp_get. rewrite proc_abs_ppmp, pmpreg_t2num_num2pmpreg_t by done.
  destruct (pmp_abs _ !! w2n slot ≫= pmpconf_view) eqn:E; cbn; [by eexists | done].
Qed.

(** Setting an entry to [c], given by the configuration byte [conf] and the
address [addr]. *)
Lemma Proc_pmp_set_spec slot conf addr c :
  w2n slot < PMP_CNT ->
  int64_to_byte conf = c.(wpmp_conf) -> addr = c.(wpmp_addr) -> pmpconf_repr_wf c ->
  wp (Proc_pmp_set kb pid slot conf addr) (fun kb' => exists procs',
    kb' = kb <| types_kstate_procs := procs' |> /\
    ptable_pmp_upd p (num2pmpreg_t (w2n slot)) (Some c) (array_abs proc_abs kb.(types_kstate_procs)) =
      Some (array_abs proc_abs procs') /\
    procs_wf procs').
Proof.
  intros Hs Hb Ha Hc. destruct (procs_wf_proc _ _ Hw Hp) as (pr & Hpr & _ & Hlen).
  unfold Proc_pmp_set, Proc_pmp_cfg_shift. pid_index Hpid.
  rewrite shl_3 by (unfold PMP_CNT in *; lia). wp_run. idx_norm. simplify_eq.
  pose proof (pmpreg_t2num_num2pmpreg_t (w2n slot) Hs) as Hn.
  change (Int64.shl (Int64.repr 255) (Int64.repr (8 * Z.of_nat (w2n slot)))) with (byte_mask (w2n slot)).
  assert (Hpmp : forall a, a = wpmp_addr c -> pmp_abs (pr.(types_proc_t_pmp)
      <| types_pmp_t_addr := <[w2n slot := a]> pr.(types_proc_t_pmp).(types_pmp_t_addr) |>
      <| types_pmp_t_cfg := Int64.or (Int64.and pr.(types_proc_t_pmp).(types_pmp_t_cfg)
                                       (Int64.not (byte_mask (w2n slot))))
           (Int64.shl (Int64.and conf (Int64.repr 255)) (Int64.repr (8 * Z.of_nat (w2n slot)))) |>) =
    <[w2n slot := c]> (pmp_abs pr.(types_proc_t_pmp))).
  { intros a ->. rewrite pmp_abs_set by (unfold PMP_CNT in *; lia). rewrite Hb. by destruct c. }
  eexists. split; [reflexivity|]. split; [| eapply procs_wf_set_pmp; [done | apply Hpmp; reflexivity | done | done]].
  unfold ptable_pmp_upd. rewrite (ptable_get_abs _ _ _ Hpr). cbn.
  rewrite pmp_abs_length, Hn, decide_True by (unfold PMP_CNT in *; lia).
  unfold ptable_set. rewrite array_abs_insert. do 2 f_equal.
  rewrite proc_abs_set_types_proc_t_pmp. unfold proc_pmp_set. rewrite Hn. cbn. by rewrite Hpmp.
Qed.

Lemma Proc_pmp_clear_spec slot :
  w2n slot < PMP_CNT ->
  wp (Proc_pmp_clear kb pid slot) (fun kb' => exists procs',
    kb' = kb <| types_kstate_procs := procs' |> /\
    ptable_pmp_upd p (num2pmpreg_t (w2n slot)) None (array_abs proc_abs kb.(types_kstate_procs)) =
      Some (array_abs proc_abs procs') /\
    procs_wf procs').
Proof.
  intros Hs. destruct (procs_wf_proc _ _ Hw Hp) as (pr & Hpr & _ & Hlen).
  unfold Proc_pmp_clear, Proc_pmp_cfg_shift. pid_index Hpid.
  rewrite shl_3 by (unfold PMP_CNT in *; lia). wp_run. idx_norm. simplify_eq.
  pose proof (pmpreg_t2num_num2pmpreg_t (w2n slot) Hs) as Hn.
  change (Int64.shl (Int64.repr 255) (Int64.repr (8 * Z.of_nat (w2n slot)))) with (byte_mask (w2n slot)).
  assert (Hpmp : pmp_abs (pr.(types_proc_t_pmp)
      <| types_pmp_t_addr := <[w2n slot := Int64.repr 0]> pr.(types_proc_t_pmp).(types_pmp_t_addr) |>
      <| types_pmp_t_cfg := Int64.and pr.(types_proc_t_pmp).(types_pmp_t_cfg)
                              (Int64.not (byte_mask (w2n slot))) |>) =
    <[w2n slot := pmpconf_zero]> (pmp_abs pr.(types_proc_t_pmp))).
  { apply pmp_abs_clear; unfold PMP_CNT in *; lia. }
  eexists. split_and!; [reflexivity | | eapply procs_wf_set_pmp; [done | exact Hpmp | apply pmpconf_zero_repr_wf | done]].
  unfold ptable_pmp_upd. rewrite (ptable_get_abs _ _ _ Hpr). cbn.
  rewrite pmp_abs_length, Hn, decide_True by (unfold PMP_CNT in *; lia).
  unfold ptable_set. rewrite array_abs_insert. do 2 f_equal.
  rewrite proc_abs_set_types_proc_t_pmp. unfold proc_pmp_set. rewrite Hn. cbn. by rewrite Hpmp.
Qed.

(** *** Virtual registers (extension)

The trap state of a process has no counterpart in the specification: setting
a virtual register leaves the abstraction unchanged. *)

Lemma Proc_set_vreg_spec vreg v :
  wp (Proc_set_vreg kb pid vreg v) (fun kb' => kabs kb' = kabs kb /\ (repr_wf kb -> repr_wf kb')).
Proof.
  destruct (procs_wf_proc _ _ Hw Hp) as (pr & Hpr & _).
  unfold Proc_set_vreg. pid_index Hpid. wp_run.
  all: idx_norm; simplify_eq; split;
    [ apply (kabs_set_proc_same _ _ pr); [done | by rewrite proc_abs_set_types_proc_t_trap]
    | intros Hr; by apply (repr_wf_set_proc_same_pmp _ _ pr) ].
Qed.

Lemma Proc_get_vreg_spec vreg : wp (Proc_get_vreg kb pid vreg) (fun _ => True).
Proof.
  destruct (procs_wf_proc _ _ Hw Hp) as (pr & Hpr & _).
  unfold Proc_get_vreg. pid_index Hpid. wp_run. all: done.
Qed.

End Specs.

(** The specifications above are used by [wp_run] on calls of the helpers. *)
Elpi Barocq.spec "Proc_get_reg_spec".
Elpi Barocq.spec "Proc_set_reg_spec".
Elpi Barocq.spec "Proc_get_reg_idx_spec".
Elpi Barocq.spec "Proc_set_reg_idx_spec".
Elpi Barocq.spec "Proc_is_busy_spec".
Elpi Barocq.spec "Proc_is_suspended_spec".
Elpi Barocq.spec "Proc_can_acquire_spec".
Elpi Barocq.spec "Proc_acquire_spec".
Elpi Barocq.spec "Proc_suspend_set_spec".
Elpi Barocq.spec "Proc_pmp_is_set_spec".
Elpi Barocq.spec "Proc_pmp_set_spec".
Elpi Barocq.spec "Proc_pmp_clear_spec".
Elpi Barocq.spec "Proc_set_vreg_spec".
Elpi Barocq.spec "Proc_get_vreg_spec".
