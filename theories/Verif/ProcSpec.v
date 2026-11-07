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

Each helper of the [Proc] module gets a specification with an exact
postcondition: the result is the concrete state updated at the process. The
primitive of the specification it implements gets a commutation lemma: the
primitive applied to the abstraction of the process table is the abstraction
of the updated table. *)

(** ** Processes of an invariant state *)

Lemma kinv_proc kb p :
  kinv kb -> p < PROC_CNT ->
  exists pr, kb.(types_kstate_procs) !! p = Some pr /\
             length pr.(types_proc_t_regs) = REG_CNT /\
             length pr.(types_proc_t_pmp).(types_pmp_t_addr) = PMP_CNT.
Proof.
  intros [_ (Hlen & Hwf & _)] Hp. rewrite kabs_kptable in Hlen, Hwf.
  rewrite array_abs_length in Hlen.
  destruct (lookup_lt_is_Some_2 kb.(types_kstate_procs) p) as [pr Hpr]; [lia|].
  exists pr. split; [done|].
  assert (Hq : array_abs proc_abs kb.(types_kstate_procs) !! p = Some (proc_abs pr))
    by (rewrite array_abs_lookup, Hpr; done).
  destruct (Forall_lookup_1 _ _ _ _ Hwf Hq) as [Hr Hm]. cbn in Hr, Hm.
  rewrite pmp_abs_length in Hm. done.
Qed.

(** ** The representation invariant under updates *)

(** Updating a process preserves it if its PMP entries remain valid and its
identifier unchanged. *)
Lemma repr_wf_set_proc kb p pr pr' :
  kb.(types_kstate_procs) !! p = Some pr ->
  Forall pmpconf_repr_wf (pmp_abs pr'.(types_proc_t_pmp)) ->
  pr'.(types_proc_t_pid) = pr.(types_proc_t_pid) ->
  repr_wf kb ->
  repr_wf (kb <| types_kstate_procs := <[p := pr']> kb.(types_kstate_procs) |>).
Proof.
  intros Hpr Hpmp Hpid [Hprocs Ht Hm He Hmc Hme]. split; barocq_simpl "records" goal; try done.
  intros i q. rewrite list_lookup_insert. case_decide as Hi.
  - destruct Hi as [Hi _]. subst i. intros [= <-]. split; [done|].
    rewrite Hpid. by apply (Hprocs p pr).
  - apply Hprocs.
Qed.

(** The common case: the PMP entries are unchanged. *)
Lemma repr_wf_set_proc_same_pmp kb p pr pr' :
  kb.(types_kstate_procs) !! p = Some pr ->
  pr'.(types_proc_t_pmp) = pr.(types_proc_t_pmp) ->
  pr'.(types_proc_t_pid) = pr.(types_proc_t_pid) ->
  repr_wf kb ->
  repr_wf (kb <| types_kstate_procs := <[p := pr']> kb.(types_kstate_procs) |>).
Proof.
  intros Hpr Hpmp Hpid Hwf. apply (repr_wf_set_proc _ _ pr); [done | | done | done].
  rewrite Hpmp. by destruct (repr_wf_procs _ Hwf p pr Hpr).
Qed.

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
Lemma repr_wf_set_pmp kb p pr n c pmp' :
  kb.(types_kstate_procs) !! p = Some pr ->
  pmp_abs pmp' = <[n := c]> (pmp_abs pr.(types_proc_t_pmp)) ->
  pmpconf_repr_wf c ->
  repr_wf kb ->
  repr_wf (kb <| types_kstate_procs :=
             <[p := pr <| types_proc_t_pmp := pmp' |>]> kb.(types_kstate_procs) |>).
Proof.
  intros Hpr Hpmp Hc Hwf. apply (repr_wf_set_proc _ _ pr); [done | | done | done].
  barocq_simpl "records" goal. rewrite Hpmp.
  apply Forall_insert; [|done]. by destruct (repr_wf_procs _ Hwf p pr Hpr).
Qed.

(** ** Primitives of the specification on the abstraction *)

Section Primitives.

Context (procs : list Types_proc_t) (p : nat) (pr : Types_proc_t).
Hypothesis Hpr : procs !! p = Some pr.

Lemma ptable_get_abs : ptable_get p (array_abs proc_abs procs) = Some (proc_abs pr).
Proof.
  unfold ptable_get. (* [setoid_rewrite]: the lookup is typed at [ptable_t] *)
  setoid_rewrite array_abs_lookup. by rewrite Hpr.
Qed.

(** An update of the process, as the abstraction of the concrete update. *)
Lemma ptable_upd_abs (f : proc_t -> proc_t) pr' :
  f (proc_abs pr) = proc_abs pr' ->
  ptable_upd p f (array_abs proc_abs procs) = Some (array_abs proc_abs (<[p := pr']> procs)).
Proof.
  intros Hf. unfold ptable_upd. rewrite ptable_get_abs, Hf.
  unfold ptable_set. by setoid_rewrite array_abs_insert.
Qed.

Lemma ptable_reg_get_abs n v :
  pr.(types_proc_t_regs) !! n = Some v ->
  ptable_reg_get p n (array_abs proc_abs procs) = Some v.
Proof.
  intros Hv. unfold ptable_reg_get. rewrite ptable_get_abs. cbn.
  rewrite decide_True by (by apply lookup_lt_Some in Hv).
  unfold proc_reg_get. cbn. f_equal. by apply list_lookup_total_correct.
Qed.

Lemma ptable_reg_upd_abs n v :
  n < length pr.(types_proc_t_regs) ->
  ptable_reg_upd p n v (array_abs proc_abs procs) =
  Some (array_abs proc_abs (<[p := pr <| types_proc_t_regs := <[n := v]> pr.(types_proc_t_regs) |>]> procs)).
Proof.
  intros Hn. unfold ptable_reg_upd. rewrite ptable_get_abs. cbn.
  rewrite decide_True by done. unfold ptable_set. setoid_rewrite array_abs_insert.
  by rewrite proc_abs_set_types_proc_t_regs.
Qed.

Lemma ptable_busy_get_abs :
  ptable_busy_get p (array_abs proc_abs procs) = Some (proc_busy_get (proc_abs pr)).
Proof. unfold ptable_busy_get. by rewrite ptable_get_abs. Qed.

Lemma ptable_suspend_get_abs :
  ptable_suspend_get p (array_abs proc_abs procs) = Some (proc_suspend_get (proc_abs pr)).
Proof. unfold ptable_suspend_get. by rewrite ptable_get_abs. Qed.

(** Acquiring sets the busy flag. *)
Lemma ptable_busy_upd_true_abs :
  ptable_busy_upd p true (array_abs proc_abs procs) =
  Some (array_abs proc_abs (<[p := pr <| types_proc_t_state :=
    Int64.or pr.(types_proc_t_state) (Int64.repr 1) |>]> procs)).
Proof.
  apply ptable_upd_abs. rewrite proc_busy_set_true_word, proc_abs_set_types_proc_t_state. done.
Qed.

(** Releasing clears it. *)
Lemma ptable_busy_upd_false_abs :
  ptable_busy_upd p false (array_abs proc_abs procs) =
  Some (array_abs proc_abs (<[p := pr <| types_proc_t_state :=
    Int64.and pr.(types_proc_t_state) (Int64.not (Int64.repr 1)) |>]> procs)).
Proof.
  apply ptable_upd_abs. rewrite proc_busy_set_false_word, proc_abs_set_types_proc_t_state. done.
Qed.

Lemma ptable_suspend_upd_abs b :
  ptable_suspend_upd p b (array_abs proc_abs procs) =
  Some (array_abs proc_abs (<[p := pr <| types_proc_t_state :=
    let st := Int64.and pr.(types_proc_t_state) (Int64.not (Int64.repr 2)) in
    if b then Int64.or st (Int64.repr 2) else st |>]> procs)).
Proof.
  apply ptable_upd_abs. rewrite proc_suspend_set_word, proc_abs_set_types_proc_t_state. done.
Qed.

(** PMP entries. [n] is the entry, [pmpreg_t2num r]. *)

Lemma ptable_pmp_get_abs r :
  ptable_pmp_get p r (array_abs proc_abs procs) =
  pmp_abs pr.(types_proc_t_pmp) !! pmpreg_t2num r ≫= pmpconf_view.
Proof. unfold ptable_pmp_get. by rewrite ptable_get_abs. Qed.

(** Setting an entry, with the configuration byte [b] and address [a]. *)
Lemma ptable_pmp_upd_some_abs r c b a :
  int64_to_byte b = c.(wpmp_conf) -> a = c.(wpmp_addr) ->
  pmpreg_t2num r < length pr.(types_proc_t_pmp).(types_pmp_t_addr) ->
  length pr.(types_proc_t_pmp).(types_pmp_t_addr) <= 8 ->
  ptable_pmp_upd p r (Some c) (array_abs proc_abs procs) =
  Some (array_abs proc_abs (<[p := pr <| types_proc_t_pmp :=
    let pmp := pr.(types_proc_t_pmp) in
    pmp <| types_pmp_t_addr := <[pmpreg_t2num r := a]> pmp.(types_pmp_t_addr) |>
        <| types_pmp_t_cfg := Int64.or (Int64.and pmp.(types_pmp_t_cfg) (Int64.not (byte_mask (pmpreg_t2num r))))
             (Int64.shl (Int64.and b (Int64.repr 255)) (Int64.repr (8 * Z.of_nat (pmpreg_t2num r)))) |> |>]> procs)).
Proof.
  intros Hb Ha Hn Hlen. unfold ptable_pmp_upd. rewrite ptable_get_abs. cbn.
  rewrite pmp_abs_length, decide_True by done.
  unfold ptable_set. setoid_rewrite array_abs_insert. do 2 f_equal.
  rewrite proc_abs_set_types_proc_t_pmp. unfold proc_pmp_set. cbn. do 2 f_equal.
  rewrite pmp_abs_set by (pose proof (pmpreg_t2num_bound r); lia). rewrite Hb, Ha. by destruct c.
Qed.

(** Clearing an entry. *)
Lemma ptable_pmp_upd_none_abs r :
  pmpreg_t2num r < length pr.(types_proc_t_pmp).(types_pmp_t_addr) ->
  length pr.(types_proc_t_pmp).(types_pmp_t_addr) <= 8 ->
  ptable_pmp_upd p r None (array_abs proc_abs procs) =
  Some (array_abs proc_abs (<[p := pr <| types_proc_t_pmp :=
    let pmp := pr.(types_proc_t_pmp) in
    pmp <| types_pmp_t_addr := <[pmpreg_t2num r := Int64.repr 0]> pmp.(types_pmp_t_addr) |>
        <| types_pmp_t_cfg := Int64.and pmp.(types_pmp_t_cfg) (Int64.not (byte_mask (pmpreg_t2num r))) |> |>]> procs)).
Proof.
  intros Hn Hlen. unfold ptable_pmp_upd. rewrite ptable_get_abs. cbn.
  rewrite pmp_abs_length, decide_True by done.
  unfold ptable_set. setoid_rewrite array_abs_insert. do 2 f_equal.
  rewrite proc_abs_set_types_proc_t_pmp. unfold proc_pmp_set. cbn. do 2 f_equal.
  rewrite pmp_abs_clear by (pose proof (pmpreg_t2num_bound r); lia). done.
Qed.

End Primitives.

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

(** ** Specifications of the helpers

The process [pid] (one-based) is [p], at index [pid - 1] of the table. *)

(** Turn the index [pid - 1] into a variable [q] with [w2n q = p], and
substitute [p]: the concrete code then reads the table at [w2n q], where the
hypotheses about [p] are. *)
Ltac pid_index Hpid :=
  let Hq := fresh "Hq" in
  pose proof (id_abs_index _ _ Hpid) as Hq;
  set (q := Int64.sub _ (Int64.repr 1)) in Hq |- *; clearbody q; subst.

Section Specs.

Context (kb : Types_kstate) (pid : int64) (p : nat) (pr : Types_proc_t).
Hypothesis Hpid : pid_abs pid = Some p.
Hypothesis Hpr : kb.(types_kstate_procs) !! p = Some pr.

(** *** Registers *)

Lemma Proc_get_reg_spec r :
  reg_t2num (reg_abs r) < length pr.(types_proc_t_regs) ->
  wp (Proc_get_reg kb pid r)
     (fun v => pr.(types_proc_t_regs) !! reg_t2num (reg_abs r) = Some v).
Proof.
  intros Hr. unfold Proc_get_reg. pid_index Hpid.
  rewrite <- reg_abs_index in Hr |- *. wp_run. idx_norm. done.
Qed.

Lemma Proc_set_reg_spec r v :
  reg_t2num (reg_abs r) < length pr.(types_proc_t_regs) ->
  wp (Proc_set_reg kb pid r v)
     (fun kb' => kb' = kb <| types_kstate_procs := <[p := pr <| types_proc_t_regs :=
        <[reg_t2num (reg_abs r) := v]> pr.(types_proc_t_regs) |>]> kb.(types_kstate_procs) |>).
Proof.
  intros Hr. unfold Proc_set_reg. pid_index Hpid.
  rewrite <- reg_abs_index in Hr |- *. wp_run. idx_norm. done.
Qed.

Lemma Proc_get_reg_idx_spec reg :
  w2n reg < length pr.(types_proc_t_regs) ->
  wp (Proc_get_reg_idx kb pid reg) (fun v => pr.(types_proc_t_regs) !! w2n reg = Some v).
Proof. intros Hr. unfold Proc_get_reg_idx. pid_index Hpid. wp_run. idx_norm. done. Qed.

Lemma Proc_set_reg_idx_spec reg v :
  w2n reg < length pr.(types_proc_t_regs) ->
  wp (Proc_set_reg_idx kb pid reg v)
     (fun kb' => kb' = kb <| types_kstate_procs := <[p := pr <| types_proc_t_regs :=
        <[w2n reg := v]> pr.(types_proc_t_regs) |>]> kb.(types_kstate_procs) |>).
Proof. intros Hr. unfold Proc_set_reg_idx. pid_index Hpid. wp_run. idx_norm. done. Qed.

(** *** State flags *)

Lemma Proc_get_state_spec :
  wp (Proc_get_state kb pid) (fun st => st = pr.(types_proc_t_state)).
Proof. unfold Proc_get_state. pid_index Hpid. wp_run. idx_norm. congruence. Qed.

Lemma Proc_set_state_spec st :
  wp (Proc_set_state kb pid st)
     (fun kb' => kb' = kb <| types_kstate_procs :=
        <[p := pr <| types_proc_t_state := st |>]> kb.(types_kstate_procs) |>).
Proof. unfold Proc_set_state. pid_index Hpid. wp_run. idx_norm. congruence. Qed.

Lemma Proc_is_busy_spec :
  wp (Proc_is_busy kb pid) (fun b => b = proc_busy_get (proc_abs pr)).
Proof.
  unfold Proc_is_busy. wp_apply Proc_get_state_spec. wp_run. subst.
  by rewrite proc_busy_get_word.
Qed.

Lemma Proc_is_suspended_spec :
  wp (Proc_is_suspended kb pid) (fun b => b = proc_suspend_get (proc_abs pr)).
Proof.
  unfold Proc_is_suspended. wp_apply Proc_get_state_spec. wp_run. subst.
  by rewrite proc_suspend_get_word.
Qed.

Lemma Proc_can_acquire_spec :
  wp (Proc_can_acquire kb pid)
     (fun b => b = negb (proc_busy_get (proc_abs pr) || proc_suspend_get (proc_abs pr))).
Proof.
  unfold Proc_can_acquire. wp_apply Proc_get_state_spec. wp_run. subst.
  by rewrite <- proc_can_acquire_word.
Qed.

Lemma Proc_acquire_spec :
  wp (Proc_acquire kb pid)
     (fun kb' => kb' = kb <| types_kstate_procs := <[p := pr <| types_proc_t_state :=
        Int64.or pr.(types_proc_t_state) (Int64.repr 1) |>]> kb.(types_kstate_procs) |>).
Proof.
  unfold Proc_acquire. wp_apply Proc_get_state_spec. subst. apply Proc_set_state_spec.
Qed.

Lemma Proc_suspend_set_spec b :
  wp (Proc_suspend_set kb pid b)
     (fun kb' => kb' = kb <| types_kstate_procs := <[p := pr <| types_proc_t_state :=
        let st := Int64.and pr.(types_proc_t_state) (Int64.not (Int64.repr 2)) in
        if b then Int64.or st (Int64.repr 2) else st |>]> kb.(types_kstate_procs) |>).
Proof.
  unfold Proc_suspend_set. wp_apply Proc_get_state_spec. wp_run.
  all: subst; apply Proc_set_state_spec.
Qed.

(** *** PMP entries

The entry [slot] (zero-based) of the process, below the number of entries. *)

Lemma Proc_pmp_set_spec slot conf addr :
  w2n slot < length pr.(types_proc_t_pmp).(types_pmp_t_addr) ->
  length pr.(types_proc_t_pmp).(types_pmp_t_addr) <= 8 ->
  wp (Proc_pmp_set kb pid slot conf addr)
     (fun kb' => kb' = kb <| types_kstate_procs := <[p := pr <| types_proc_t_pmp :=
        let pmp := pr.(types_proc_t_pmp) in
        pmp <| types_pmp_t_addr := <[w2n slot := addr]> pmp.(types_pmp_t_addr) |>
            <| types_pmp_t_cfg := Int64.or (Int64.and pmp.(types_pmp_t_cfg) (Int64.not (byte_mask (w2n slot))))
                 (Int64.shl (Int64.and conf (Int64.repr 255)) (Int64.repr (8 * Z.of_nat (w2n slot)))) |> |>]>
        kb.(types_kstate_procs) |>).
Proof.
  intros Hs Hlen. unfold Proc_pmp_set, Proc_pmp_cfg_shift. pid_index Hpid.
  rewrite shl_3 by lia. wp_run. idx_norm. reflexivity.
Qed.

Lemma Proc_pmp_clear_spec slot :
  w2n slot < length pr.(types_proc_t_pmp).(types_pmp_t_addr) ->
  length pr.(types_proc_t_pmp).(types_pmp_t_addr) <= 8 ->
  wp (Proc_pmp_clear kb pid slot)
     (fun kb' => kb' = kb <| types_kstate_procs := <[p := pr <| types_proc_t_pmp :=
        let pmp := pr.(types_proc_t_pmp) in
        pmp <| types_pmp_t_addr := <[w2n slot := Int64.repr 0]> pmp.(types_pmp_t_addr) |>
            <| types_pmp_t_cfg := Int64.and pmp.(types_pmp_t_cfg) (Int64.not (byte_mask (w2n slot))) |> |>]>
        kb.(types_kstate_procs) |>).
Proof.
  intros Hs Hlen. unfold Proc_pmp_clear, Proc_pmp_cfg_shift. pid_index Hpid.
  rewrite shl_3 by lia. wp_run. idx_norm. reflexivity.
Qed.

Lemma Proc_pmp_is_set_spec slot :
  w2n slot < length pr.(types_proc_t_pmp).(types_pmp_t_addr) ->
  length pr.(types_proc_t_pmp).(types_pmp_t_addr) <= 8 ->
  wp (Proc_pmp_is_set kb pid slot)
     (fun b => b = bool_decide (is_Some (pmp_abs pr.(types_proc_t_pmp) !! w2n slot ≫= pmpconf_view))).
Proof.
  intros Hs Hlen. unfold Proc_pmp_is_set, Proc_pmp_cfg_shift. pid_index Hpid.
  rewrite shl_3 by lia. wp_run. idx_norm.
  rewrite <- pmp_abs_is_set by done. reflexivity.
Qed.

(** *** Virtual registers (extension)

The trap state of a process has no counterpart in the specification: setting
a virtual register leaves the abstraction unchanged. *)

Lemma Proc_set_vreg_spec vreg v :
  wp (Proc_set_vreg kb pid vreg v)
     (fun kb' => kabs kb' = kabs kb /\ (repr_wf kb -> repr_wf kb')).
Proof.
  unfold Proc_set_vreg. pid_index Hpid. wp_run.
  all: idx_norm; simplify_eq; split;
    [ apply (kabs_set_proc_same _ _ pr); [done | by rewrite proc_abs_set_types_proc_t_trap]
    | by apply (repr_wf_set_proc_same_pmp _ _ pr) ].
Qed.

Lemma Proc_get_vreg_spec vreg : wp (Proc_get_vreg kb pid vreg) (fun _ => True).
Proof. unfold Proc_get_vreg. pid_index Hpid. wp_run. all: done. Qed.

End Specs.


(** The specifications above are used by [wp_run] on calls of the helpers. *)
Elpi Barocq.spec "Proc_get_reg_spec".
Elpi Barocq.spec "Proc_set_reg_spec".
Elpi Barocq.spec "Proc_get_reg_idx_spec".
Elpi Barocq.spec "Proc_set_reg_idx_spec".
Elpi Barocq.spec "Proc_get_state_spec".
Elpi Barocq.spec "Proc_set_state_spec".
Elpi Barocq.spec "Proc_is_busy_spec".
Elpi Barocq.spec "Proc_is_suspended_spec".
Elpi Barocq.spec "Proc_can_acquire_spec".
Elpi Barocq.spec "Proc_acquire_spec".
Elpi Barocq.spec "Proc_suspend_set_spec".
Elpi Barocq.spec "Proc_pmp_set_spec".
Elpi Barocq.spec "Proc_pmp_clear_spec".
Elpi Barocq.spec "Proc_pmp_is_set_spec".
Elpi Barocq.spec "Proc_set_vreg_spec".
Elpi Barocq.spec "Proc_get_vreg_spec".

(** Smoke test: a helper specification and the commutation lemma of its
primitive give the abstract operation on [kabs]. *)
Goal forall kb pid p pr,
  pid_abs pid = Some p -> kb.(types_kstate_procs) !! p = Some pr ->
  wp (Proc_acquire kb pid) (fun kb' =>
    (fun t => kabs kb <| kptable := t |>) <$> ptable_busy_upd p true (kabs kb).(kptable) = Some (kabs kb')).
Proof.
  intros kb pid p pr Hpid Hpr.
  wp_apply (Proc_acquire_spec kb pid p pr Hpid Hpr). subst.
  rewrite kabs_kptable, (ptable_busy_upd_true_abs _ _ _ Hpr). cbn [fmap option_fmap option_map].
  f_equal; kabs_eq.
Qed.
