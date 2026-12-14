(** * Conversions between ExecSem and the Lem-generated semantics

    The Lem specification of the S3K executable semantics (s3k-verif,
    [lem/*.lem]) is exported to Coq as [S3K.Lem.Semantics]. This file proves
    conversion lemmas between many Lem-exported functions and the
    correponding functions in [S3K.ExecSem].

    The two have separate but structurally identical datatypes. The functions
    [*_L] convert ExecSem values to Lem.Semantics values and are bijections
    ([kernel_L_inj], [kernel_L_surj]). Every executable operation commutes
    with the conversions, e.g. [exec_syscall_handler_L]:

      s3k_exec.exec_syscall_handler (kernel_L ks) p =
        (λ '(k, po, b), (kernel_L k, po, b)) <$> exec_syscall_handler ks p

    Lem.Semantics names are qualified by their module ([s3k_exec.*]); unqualified
    names are ExecSem's. A HOL4 counterpart of this file is
    [src/lem/proofs/s3k_lem_equivScript.sml] in s3k-verif. *)

From stdpp Require Import prelude gmap.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util config cap proc sched kernel exec.
From S3K.Lem.Lib Require coqharness lem_bool lem_maybe lem_list.
From S3K.Lem.Semantics Require s3k_word_target s3k_config s3k_proc s3k_cap.
From S3K.Lem.Semantics Require s3k_sched s3k_kernel s3k_exec.

Import s3k_word_target.

(** ** Conversions from ExecSem to Lem.Semantics *)

Definition perm_L (p : perm_t) : s3k_proc.perm_t :=
  match p with
  | PERM_READ => s3k_proc.PERM_READ
  | PERM_WRITE => s3k_proc.PERM_WRITE
  | PERM_EXEC => s3k_proc.PERM_EXEC
  end.

Definition perms_L (s : gset perm_t) : s3k_proc.perm_set :=
  {| s3k_proc.perm_read := bool_decide (PERM_READ ∈ s);
     s3k_proc.perm_write := bool_decide (PERM_WRITE ∈ s);
     s3k_proc.perm_exec := bool_decide (PERM_EXEC ∈ s) |}.

Definition pmpreg_L (r : pmpreg_t) : s3k_proc.pmpreg_t :=
  match r with
  | PMP_REG0 => s3k_proc.PMPREG0 | PMP_REG1 => s3k_proc.PMPREG1
  | PMP_REG2 => s3k_proc.PMPREG2 | PMP_REG3 => s3k_proc.PMPREG3
  | PMP_REG4 => s3k_proc.PMPREG4 | PMP_REG5 => s3k_proc.PMPREG5
  | PMP_REG6 => s3k_proc.PMPREG6 | PMP_REG7 => s3k_proc.PMPREG7
  end.

Definition syscall_L (s : systemcall_enum) : s3k_exec.systemcall_enum :=
  match s with
  | SYSCALL_PID_GET => s3k_exec.SYSCALL_PID_GET
  | SYSCALL_YIELD => s3k_exec.SYSCALL_YIELD
  | SYSCALL_SYNC => s3k_exec.SYSCALL_SYNC
  | SYSCALL_MEM_INTROSPECT => s3k_exec.SYSCALL_MEM_INTROSPECT
  | SYSCALL_MEM_DERIVE => s3k_exec.SYSCALL_MEM_DERIVE
  | SYSCALL_MEM_REVOKE => s3k_exec.SYSCALL_MEM_REVOKE
  | SYSCALL_MEM_DELETE => s3k_exec.SYSCALL_MEM_DELETE
  | SYSCALL_MEM_GRANT => s3k_exec.SYSCALL_MEM_GRANT
  | SYSCALL_TSL_INTROSPECT => s3k_exec.SYSCALL_TSL_INTROSPECT
  | SYSCALL_TSL_DERIVE => s3k_exec.SYSCALL_TSL_DERIVE
  | SYSCALL_TSL_REVOKE => s3k_exec.SYSCALL_TSL_REVOKE
  | SYSCALL_TSL_DELETE => s3k_exec.SYSCALL_TSL_DELETE
  | SYSCALL_TSL_GRANT => s3k_exec.SYSCALL_TSL_GRANT
  | SYSCALL_MON_INTROSPECT => s3k_exec.SYSCALL_MON_INTROSPECT
  | SYSCALL_MON_DERIVE => s3k_exec.SYSCALL_MON_DERIVE
  | SYSCALL_MON_REVOKE => s3k_exec.SYSCALL_MON_REVOKE
  | SYSCALL_MON_DELETE => s3k_exec.SYSCALL_MON_DELETE
  | SYSCALL_MON_GRANT => s3k_exec.SYSCALL_MON_GRANT
  | SYSCALL_MEM_SET => s3k_exec.SYSCALL_MEM_SET
  | SYSCALL_MON_SUSPEND => s3k_exec.SYSCALL_MON_SUSPEND
  | SYSCALL_MON_YIELD => s3k_exec.SYSCALL_MON_YIELD
  | SYSCALL_MON_REG_GET => s3k_exec.SYSCALL_MON_REG_GET
  | SYSCALL_MON_REG_SET => s3k_exec.SYSCALL_MON_REG_SET
  | SYSCALL_MON_MEM_SET => s3k_exec.SYSCALL_MON_MEM_SET
  | SYSCALL_INVALID => s3k_exec.SYSCALL_INVALID
  end.

Definition pmpconf_L (c : pmpconf_t) : s3k_proc.pmpconf_t :=
  {| s3k_proc.wpmp_conf := c.(wpmp_conf); s3k_proc.wpmp_addr := c.(wpmp_addr) |}.

Definition args_L (a : args_t) : s3k_proc.args_t :=
  {| s3k_proc.args_a0 := a.(args_a0); s3k_proc.args_a1 := a.(args_a1);
     s3k_proc.args_a2 := a.(args_a2); s3k_proc.args_a3 := a.(args_a3);
     s3k_proc.args_a4 := a.(args_a4); s3k_proc.args_a7 := a.(args_a7) |}.

Definition proc_L (p : proc_t) : s3k_proc.proc_t :=
  {| s3k_proc.pregs := p.(pregs); s3k_proc.ppmp := pmpconf_L <$> p.(ppmp);
     s3k_proc.pstate := p.(pstate) |}.

Definition cap_L {A B} (f : A → B) (c : cap_t A) : s3k_cap.cap_t B :=
  {| s3k_cap.cowner := c.(cowner); s3k_cap.cfree := c.(cfree);
     s3k_cap.csize := c.(csize); s3k_cap.cdata := f c.(cdata) |}.

Definition ctbl_L {A B} (f : A → B) (t : list (option (cap_t A)))
    : list (option (s3k_cap.cap_t B)) :=
  fmap (M:=option) (cap_L f) <$> t.

Definition mon_L (m : mon_t) : s3k_cap.mon_t := {| s3k_cap.mpid := m.(mpid) |}.

Definition tsl_L (d : tsl_t) : s3k_cap.tsl_t :=
  {| s3k_cap.thart := d.(thart); s3k_cap.tbase := d.(tbase);
     s3k_cap.tsize := d.(tsize); s3k_cap.tfree := d.(tfree) |}.

Definition mem_L (d : mem_t) : s3k_cap.mem_t :=
  {| s3k_cap.mbase := d.(mbase); s3k_cap.msize := d.(msize);
     s3k_cap.mslot := pmpreg_L <$> d.(mslot); s3k_cap.mperm := perms_L d.(mperm) |}.

Definition hsched_L (h : hsched_t) : s3k_sched.hsched_t :=
  match h with HSched l => s3k_sched.HSched l end.

Definition kernel_L (ks : kernel_t) : s3k_kernel.kernel_t :=
  {| s3k_kernel.kptable := proc_L <$> ks.(kptable);
     s3k_kernel.ktsl_tbl := ctbl_L tsl_L ks.(ktsl_tbl);
     s3k_kernel.kmon_tbl := ctbl_L mon_L ks.(kmon_tbl);
     s3k_kernel.kmem_tbl := ctbl_L mem_L ks.(kmem_tbl);
     s3k_kernel.ksched := hsched_L <$> ks.(ksched) |}.

(** Results of operations that return a kernel state. *)
Definition kres_L {A} (r : kernel_t * A) : s3k_kernel.kernel_t * A :=
  (kernel_L r.1, r.2).

Definition sres_L {A B} (r : kernel_t * A * B) : s3k_kernel.kernel_t * A * B :=
  (kernel_L r.1.1, r.1.2, r.2).

(** ** Lem library functions *)

Lemma index_lookup {A} (l : list A) i : lem_list.index l i = l !! i.
Proof.
  revert i. induction l as [|x l IH]; intros [|i]; simpl; try done.
  rewrite <-IH. f_equal. lia.
Qed.

Lemma update_insert {A} (l : list A) i x : lem_list.update l i x = <[i := x]> l.
Proof.
  revert i. induction l as [|y l IH]; intros [|i]; simpl; try done.
  rewrite <-IH. do 2 f_equal. lia.
Qed.

Lemma nat_eqb_decide m n : Nat.eqb m n = bool_decide (m = n).
Proof. apply eq_iff_eq_true. rewrite Nat.eqb_eq, bool_decide_eq_true. done. Qed.

Lemma nat_ltb_decide m n : coqharness.nat_ltb m n = bool_decide (m < n).
Proof.
  apply eq_iff_eq_true. unfold coqharness.nat_ltb.
  rewrite Nat.ltb_lt, bool_decide_eq_true. done.
Qed.

Lemma nat_lteb_decide m n : coqharness.nat_lteb m n = bool_decide (m ≤ n).
Proof.
  apply eq_iff_eq_true. unfold coqharness.nat_lteb.
  rewrite Nat.leb_le, bool_decide_eq_true. done.
Qed.

Lemma nat_gteb_decide m n : coqharness.nat_gteb m n = bool_decide (n ≤ m).
Proof. by apply nat_lteb_decide. Qed.

Lemma maybe_eqb_decide (a b : option nat) :
  lem_maybe.maybeEqualBy Nat.eqb a b = bool_decide (a = b).
Proof.
  apply eq_iff_eq_true. rewrite bool_decide_eq_true.
  unfold lem_maybe.maybeEqualBy.
  destruct a, b; rewrite ?Nat.eqb_eq; split; intros H; congruence.
Qed.

Lemma w64_eq_decide (a b : int64) : w64_eq a b = bool_decide (a = b).
Proof.
  unfold w64_eq. pose proof (Int64.eq_spec a b).
  destruct (Int64.eq a b); case_bool_decide; naive_solver.
Qed.

Lemma w8_eq_decide (a b : byte) : w8_eq a b = bool_decide (a = b).
Proof.
  unfold w8_eq. pose proof (Byte.eq_spec a b).
  destruct (Byte.eq a b); case_bool_decide; naive_solver.
Qed.

Lemma bool_decide_andb P Q `{Decision P, Decision Q} :
  bool_decide P && bool_decide Q = bool_decide (P ∧ Q).
Proof. by rewrite bool_decide_and. Qed.

Lemma bool_decide_orb P Q `{Decision P, Decision Q} :
  bool_decide P || bool_decide Q = bool_decide (P ∨ Q).
Proof. by rewrite bool_decide_or. Qed.

Lemma bool_decide_negb P `{Decision P} : negb (bool_decide P) = bool_decide (¬ P).
Proof. by rewrite bool_decide_not. Qed.

Lemma if_bool_decide {A} P `{Decision P} (x y : A) :
  (if bool_decide P then x else y) = (if decide P then x else y).
Proof. by rewrite bool_decide_decide; destruct (decide P). Qed.

Lemma option_map_fmap {A B} (f : A → B) o : option_map f o = f <$> o.
Proof. done. Qed.

Lemma lem_bind_mbind {A B} (o : option A) (f : A → option B) :
  lem_maybe.bind o f = o ≫= f.
Proof. by destruct o. Qed.

(** Rewrites that bring Lem library functions into stdpp form. *)
#[global, warnings="-implicit-create-rewrite-hint-db"]
Hint Rewrite @index_lookup @update_insert nat_eqb_decide nat_ltb_decide
  nat_lteb_decide nat_gteb_decide maybe_eqb_decide w64_eq_decide w8_eq_decide
  @option_map_fmap @lem_bind_mbind : lem.

(** ** Words *)

Lemma w64_glue :
  w64_of_nat = nat_to_int64 ∧ w64_to_nat = int64_to_nat ∧
  w8_of_w64 = int64_to_byte ∧ w64_of_w8 = byte_to_int64.
Proof. done. Qed.

Lemma err_L :
  s3k_exec.err_invalid_syscall = err_invalid_syscall ∧
  s3k_exec.err_invalid_access = err_invalid_access ∧
  s3k_exec.err_invalid_argument = err_invalid_argument ∧
  s3k_exec.err_invalid_state = err_invalid_state.
Proof. done. Qed.

(** ** Field projections of converted values *)

Lemma kernel_L_fields ks :
  s3k_kernel.kptable (kernel_L ks) = proc_L <$> ks.(kptable) ∧
  s3k_kernel.ktsl_tbl (kernel_L ks) = ctbl_L tsl_L ks.(ktsl_tbl) ∧
  s3k_kernel.kmon_tbl (kernel_L ks) = ctbl_L mon_L ks.(kmon_tbl) ∧
  s3k_kernel.kmem_tbl (kernel_L ks) = ctbl_L mem_L ks.(kmem_tbl) ∧
  s3k_kernel.ksched (kernel_L ks) = hsched_L <$> ks.(ksched).
Proof. done. Qed.

(** ** Permission sets *)

Lemma perm_mem_L p s :
  s3k_proc.perm_mem (perm_L p) (perms_L s) = bool_decide (p ∈ s).
Proof. by destruct p. Qed.

Lemma perm_subset_L s t :
  s3k_proc.perm_subset (perms_L s) (perms_L t) = bool_decide (s ⊆ t).
Proof.
  apply eq_iff_eq_true. unfold s3k_proc.perm_subset, perms_L; simpl.
  rewrite !andb_true_iff, !orb_true_iff, !negb_true_iff, !bool_decide_eq_true,
    !bool_decide_eq_false, elem_of_subseteq.
  split.
  - intros (H1 & H2 & H3) [] ?; naive_solver.
  - intros H. split_and!;
      [destruct (decide (PERM_READ ∈ s)) | destruct (decide (PERM_WRITE ∈ s))
      | destruct (decide (PERM_EXEC ∈ s))]; naive_solver.
Qed.

Lemma perms_L_inj s t : perms_L s = perms_L t → s = t.
Proof.
  unfold perms_L. intros [= H1 H2 H3]. apply leibniz_equiv. intros [];
    [revert H1 | revert H2 | revert H3]; repeat case_bool_decide; naive_solver.
Qed.

(** Unfold the word glue and ExecSem's word conversions into CompCert
    [Integers] operations. *)
Ltac unfold_words :=
  unfold w64_of_nat, w64_to_nat, w8_of_nat, w8_of_w64, w64_of_w8, w64_add,
    w64_sub, w64_neg, w64_and, w64_or, w64_xor, w64_not, w64_shl, w64_lshr,
    w64_le_u, w8_and, w8_or, nat_to_int64, int64_to_nat, int64_to_byte,
    byte_to_int64 in *.

(** Both models name list types through aliases ([ptable_t], [pmp_t], ...),
    which appear as implicit arguments of [lookup] and [insert] and block
    syntactic rewriting; unfold them. *)
Ltac unfold_aliases :=
  unfold cap_table_t, mon_table_t, tsl_table_t, mem_table_t, regs_t, pmp_t,
    ptable_t, sched_t,
    s3k_proc.ptable_t, s3k_proc.pmp_t, s3k_proc.regs_t,
    s3k_sched.sched_t, s3k_cap.mon_table_t, s3k_cap.tsl_table_t,
    s3k_cap.mem_table_t, s3k_cap.cap_table_t in *.

(** ** Processes *)

Lemma reg_index_L :
  s3k_proc.reg_pc = reg_pc ∧ s3k_proc.reg_a0 = reg_a0 ∧ s3k_proc.reg_a1 = reg_a1 ∧
  s3k_proc.reg_a2 = reg_a2 ∧ s3k_proc.reg_a3 = reg_a3 ∧ s3k_proc.reg_a4 = reg_a4 ∧
  s3k_proc.reg_a7 = reg_a7 ∧ s3k_config.reg_cnt = REG_CNT ∧ s3k_config.pmp_cnt = PMP_CNT.
Proof. done. Qed.

Lemma pmpreg_to_num_L r : s3k_proc.pmpreg_to_num (pmpreg_L r) = pmpreg_t2num r.
Proof. by destruct r. Qed.

Lemma num_to_pmpreg_L n : n < 8 → s3k_proc.num_to_pmpreg n = pmpreg_L (num2pmpreg_t n).
Proof. intros. do 8 (destruct n as [|n]; [done|]). lia. Qed.

Lemma pmpconf_view_L c :
  s3k_proc.pmpconf_view (pmpconf_L c) = pmpconf_L <$> pmpconf_view c.
Proof.
  unfold s3k_proc.pmpconf_view, pmpconf_view. rewrite w8_eq_decide.
  rewrite if_bool_decide. simpl. by destruct (decide _).
Qed.

Lemma pmpconf_zero_L : s3k_proc.pmpconf_zero = pmpconf_L pmpconf_zero.
Proof. done. Qed.

Lemma ptable_get_L p (t : list proc_t) :
  s3k_proc.ptable_get p (proc_L <$> t) = proc_L <$> ptable_get p t.
Proof.
  unfold s3k_proc.ptable_get, ptable_get. by rewrite index_lookup, list_lookup_fmap.
Qed.

Lemma ptable_set_L p x (t : list proc_t) :
  s3k_proc.ptable_set p (proc_L x) (proc_L <$> t) = proc_L <$> ptable_set p x t.
Proof.
  unfold s3k_proc.ptable_set, ptable_set. rewrite update_insert.
  symmetry. by apply list_fmap_insert.
Qed.

Lemma ptable_upd_L p f f' (t : list proc_t) :
  (∀ x, f' (proc_L x) = proc_L (f x)) →
  s3k_proc.ptable_upd p f' (proc_L <$> t) = fmap (M:=list) proc_L <$> ptable_upd p f t.
Proof.
  intros Hf. unfold s3k_proc.ptable_upd, ptable_upd. rewrite ptable_get_L.
  destruct (ptable_get p t); simpl; [|done]. by rewrite Hf, ptable_set_L.
Qed.

Lemma proc_reg_get_L p reg :
  s3k_proc.proc_reg_get (proc_L p) reg = proc_reg_get p reg.
Proof.
  unfold s3k_proc.proc_reg_get, proc_reg_get. rewrite index_lookup. simpl.
  symmetry. etrans; [apply list_lookup_total_alt|]. by destruct (pregs p !! reg).
Qed.

Lemma proc_get_args_L p :
  s3k_proc.proc_get_args (proc_L p) = args_L <$> proc_get_args p.
Proof.
  unfold s3k_proc.proc_get_args, proc_get_args. rewrite nat_ltb_decide, if_bool_decide.
  simpl. destruct (decide _); [done|]. simpl. by rewrite !proc_reg_get_L.
Qed.

Lemma proc_pmp_get_L p r :
  s3k_proc.proc_pmp_get (proc_L p) (pmpreg_L r) = pmpconf_L <$> proc_pmp_get p r.
Proof.
  unfold s3k_proc.proc_pmp_get, proc_pmp_get. unfold_aliases.
  rewrite lem_bind_mbind, index_lookup, pmpreg_to_num_L. simpl.
  rewrite list_lookup_fmap.
  destruct (lookup (M:=list pmpconf_t) (pmpreg_t2num r) (ppmp p)); simpl; [|done].
  by apply pmpconf_view_L.
Qed.

Lemma proc_state_get_L p :
  s3k_proc.proc_busy_get (proc_L p) = proc_busy_get p ∧
  s3k_proc.proc_suspend_get (proc_L p) = proc_suspend_get p.
Proof.
  unfold s3k_proc.proc_busy_get, s3k_proc.proc_suspend_get, proc_busy_get,
    proc_suspend_get.
  rewrite !w64_eq_decide, !bool_decide_negb. simpl. unfold_words.
  split; by apply bool_decide_ext.
Qed.

Lemma proc_busy_set_L b p :
  s3k_proc.proc_busy_set b (proc_L p) = proc_L (proc_busy_set b p).
Proof. unfold s3k_proc.proc_busy_set, proc_busy_set, proc_L. by destruct b. Qed.

Lemma proc_suspend_set_L b p :
  s3k_proc.proc_suspend_set b (proc_L p) = proc_L (proc_suspend_set b p).
Proof. unfold s3k_proc.proc_suspend_set, proc_suspend_set, proc_L. by destruct b. Qed.

Lemma proc_reg_set_L reg v p :
  s3k_proc.proc_reg_set reg v (proc_L p) = proc_L (proc_reg_set reg v p).
Proof.
  unfold s3k_proc.proc_reg_set, proc_reg_set, proc_L. unfold_aliases.
  by rewrite update_insert.
Qed.

Lemma proc_pmp_set_L r c p :
  s3k_proc.proc_pmp_set (pmpreg_L r) (pmpconf_L <$> c) (proc_L p) =
  proc_L (proc_pmp_set r c p).
Proof.
  unfold s3k_proc.proc_pmp_set, proc_pmp_set, proc_L. unfold_aliases.
  rewrite update_insert, pmpreg_to_num_L. simpl. f_equal.
  rewrite list_fmap_insert. by destruct c.
Qed.

Lemma ptable_get_ops_L p r reg (t : list proc_t) :
  s3k_proc.ptable_busy_get p (proc_L <$> t) = ptable_busy_get p t ∧
  s3k_proc.ptable_suspend_get p (proc_L <$> t) = ptable_suspend_get p t ∧
  s3k_proc.ptable_pmp_get p (pmpreg_L r) (proc_L <$> t) =
    pmpconf_L <$> ptable_pmp_get p r t ∧
  s3k_proc.ptable_reg_get p reg (proc_L <$> t) = ptable_reg_get p reg t.
Proof.
  unfold s3k_proc.ptable_busy_get, s3k_proc.ptable_suspend_get,
    s3k_proc.ptable_pmp_get, s3k_proc.ptable_reg_get, ptable_busy_get,
    ptable_suspend_get, ptable_pmp_get, ptable_reg_get.
  rewrite !ptable_get_L. destruct (ptable_get p t) as [x|]; simpl; [|done].
  rewrite (proj1 (proc_state_get_L x)), (proj2 (proc_state_get_L x)),
    proc_pmp_get_L, nat_ltb_decide, if_bool_decide. simpl.
  rewrite proc_reg_get_L. done.
Qed.

Lemma ptable_upd_ops_L p b reg v r c (t : list proc_t) :
  s3k_proc.ptable_busy_upd p b (proc_L <$> t) = fmap (M:=list) proc_L <$> ptable_busy_upd p b t ∧
  s3k_proc.ptable_suspend_upd p b (proc_L <$> t) =
    fmap (M:=list) proc_L <$> ptable_suspend_upd p b t ∧
  s3k_proc.ptable_reg_upd p reg v (proc_L <$> t) =
    fmap (M:=list) proc_L <$> ptable_reg_upd p reg v t ∧
  s3k_proc.ptable_pmp_upd p (pmpreg_L r) (pmpconf_L <$> c) (proc_L <$> t) =
    fmap (M:=list) proc_L <$> ptable_pmp_upd p r c t.
Proof.
  split_and!.
  - apply ptable_upd_L. intros. by apply proc_busy_set_L.
  - apply ptable_upd_L. intros. by apply proc_suspend_set_L.
  - unfold s3k_proc.ptable_reg_upd, ptable_reg_upd. rewrite ptable_get_L.
    destruct (ptable_get p t) as [x|]; simpl; [|done].
    rewrite nat_ltb_decide, if_bool_decide. simpl. destruct (decide _); [|done].
    simpl. by rewrite proc_reg_set_L, ptable_set_L.
  - unfold s3k_proc.ptable_pmp_upd, ptable_pmp_upd. rewrite ptable_get_L.
    destruct (ptable_get p t) as [x|]; simpl; [|done].
    rewrite nat_ltb_decide, if_bool_decide, pmpreg_to_num_L. simpl.
    rewrite length_fmap. destruct (decide _); [|done].
    simpl. by rewrite proc_pmp_set_L, ptable_set_L.
Qed.

Lemma ptable_pmp_try_clear_L po ro (t : list proc_t) :
  s3k_proc.ptable_pmp_try_clear po (pmpreg_L <$> ro) (proc_L <$> t) =
  fmap (M:=list) proc_L <$> ptable_pmp_try_clear po ro t.
Proof.
  unfold s3k_proc.ptable_pmp_try_clear, ptable_pmp_try_clear.
  destruct po, ro; simpl; try done.
  by apply (ptable_upd_ops_L _ false 0 Int64.zero _ None).
Qed.

Lemma rwx_decode_L w : s3k_proc.rwx_decode w = perms_L (rwx_decode w).
Proof.
  unfold s3k_proc.rwx_decode, rwx_decode, perms_L. unfold_words.
  rewrite !w8_eq_decide. unfold w8_eq.
  repeat case_bool_decide; repeat case_match; simplify_eq/=; try done;
    f_equal; apply bool_decide_ext; set_solver.
Qed.

Lemma rwx_encode_L s : s3k_proc.rwx_encode (perms_L s) = rwx_encode s.
Proof.
  unfold s3k_proc.rwx_encode, rwx_encode. unfold_words. simpl.
  by repeat (case_bool_decide || case_decide).
Qed.

Lemma pmpconf_unpack_L raw : s3k_proc.pmpconf_unpack raw = pmpconf_L (pmpconf_unpack raw).
Proof. done. Qed.

Lemma pmp_decode_L c :
  s3k_proc.pmp_decode (pmpconf_L c) =
  (λ '(perm, base, size), (perms_L perm, base, size)) (pmp_decode c).
Proof.
  unfold s3k_proc.pmp_decode, pmp_decode. simpl. rewrite rwx_decode_L. done.
Qed.

Lemma word2pmpreg_L w : s3k_proc.word2pmpreg w = pmpreg_L <$> word2pmpreg w.
Proof.
  unfold s3k_proc.word2pmpreg, word2pmpreg. rewrite nat_ltb_decide, if_bool_decide.
  simpl. destruct (decide _) as [H|]; simpl; [|done].
  f_equal. apply num_to_pmpreg_L. exact H.
Qed.

Lemma word2pmpreg_opt_L w :
  s3k_proc.word2pmpreg_opt w = fmap (M:=option) pmpreg_L <$> word2pmpreg_opt w.
Proof.
  unfold s3k_proc.word2pmpreg_opt, word2pmpreg_opt.
  rewrite w64_eq_decide, if_bool_decide. destruct (decide _); [done|].
  rewrite option_map_fmap. unfold_words. simpl.
  replace (Int64.sub w (Int64.repr (Z.of_nat 1))) with (Int64.sub w Int64.one) by done.
  rewrite word2pmpreg_L. by destruct (word2pmpreg _).
Qed.

(** ** Capability tables *)

Lemma cap_get_L {A B} (f : A → B) (t : list (option (cap_t A))) i :
  s3k_cap.cap_get (ctbl_L f t) i = fmap (M:=option) (cap_L f) <$> cap_get t i.
Proof.
  unfold s3k_cap.cap_get, cap_get, ctbl_L. unfold_aliases.
  by rewrite index_lookup, list_lookup_fmap.
Qed.

Lemma cap_owner_get_L {A B} (f : A → B) (t : list (option (cap_t A))) p i :
  s3k_cap.cap_owner_get (ctbl_L f t) p i = cap_L f <$> cap_owner_get t p i.
Proof.
  unfold s3k_cap.cap_owner_get, cap_owner_get. rewrite cap_get_L.
  destruct (cap_get t i) as [[c|]|]; simpl; try done.
  rewrite maybe_eqb_decide, if_bool_decide. by destruct (decide _).
Qed.

Lemma ctable_size_L {A B} (f : A → B) (t : list (option (cap_t A))) :
  s3k_cap.ctable_size (ctbl_L f t) = ctable_size t.
Proof. unfold s3k_cap.ctable_size, ctable_size, ctbl_L. by apply length_fmap. Qed.

Lemma mon_get_L t i : s3k_cap.mon_get (ctbl_L mon_L t) i = mon_get t i.
Proof.
  unfold s3k_cap.mon_get, mon_get. rewrite cap_get_L.
  by destruct (cap_get t i) as [[c|]|].
Qed.

Lemma mem_mslot_L t i : s3k_cap.mem_mslot (ctbl_L mem_L t) i = pmpreg_L <$> mem_mslot t i.
Proof.
  unfold s3k_cap.mem_mslot, mem_mslot. rewrite cap_get_L.
  by destruct (cap_get t i) as [[c|]|].
Qed.

(** ** Schedules *)

Lemma sched_get_L (s : list hsched_t) h i :
  s3k_sched.sched_get (hsched_L <$> s) h i = sched_get s h i.
Proof.
  unfold s3k_sched.sched_get, sched_get. unfold_aliases.
  rewrite index_lookup, list_lookup_fmap.
  destruct (s !! h) as [[l]|]; simpl; [|done].
  unfold s3k_sched.hsched_get, hsched_get. by rewrite index_lookup.
Qed.

Lemma sched_set_L (s : list hsched_t) h i po len :
  s3k_sched.sched_set (hsched_L <$> s) (h, i, po, len) =
  hsched_L <$> sched_set s (h, i, po, len).
Proof.
  unfold s3k_sched.sched_set, sched_set. unfold_aliases.
  rewrite index_lookup, list_lookup_fmap.
  destruct (s !! h) as [[l]|]; simpl; [|done].
  rewrite update_insert, list_fmap_insert. simpl.
  unfold s3k_sched.hsched_set, hsched_set. by rewrite update_insert.
Qed.

(** ** Proof automation for the executable operations *)

Lemma kernel_L_kptable ks t :
  {| s3k_kernel.kptable := proc_L <$> t;
     s3k_kernel.ktsl_tbl := ctbl_L tsl_L ks.(ktsl_tbl);
     s3k_kernel.kmon_tbl := ctbl_L mon_L ks.(kmon_tbl);
     s3k_kernel.kmem_tbl := ctbl_L mem_L ks.(kmem_tbl);
     s3k_kernel.ksched := hsched_L <$> ks.(ksched) |} =
  kernel_L (ks <| kptable := t |>).
Proof. done. Qed.

(** Rewrites from Lem.Semantics operations on converted values to ExecSem ones. *)
#[global, warnings="-implicit-create-rewrite-hint-db"]
Hint Rewrite ptable_get_L ptable_set_L proc_reg_get_L proc_get_args_L
  proc_pmp_get_L pmpconf_view_L proc_busy_set_L proc_suspend_set_L proc_reg_set_L
  ptable_pmp_try_clear_L rwx_decode_L rwx_encode_L pmpconf_unpack_L pmp_decode_L
  word2pmpreg_L word2pmpreg_opt_L @cap_get_L @cap_owner_get_L @ctable_size_L
  mon_get_L mem_mslot_L sched_get_L sched_set_L pmpreg_to_num_L : lemL.



Lemma ptable_busy_get_L p t :
  s3k_proc.ptable_busy_get p (proc_L <$> t) = ptable_busy_get p t.
Proof. by destruct (ptable_get_ops_L p PMP_REG0 0 t) as (?&?&?&?). Qed.
Lemma ptable_suspend_get_L p t :
  s3k_proc.ptable_suspend_get p (proc_L <$> t) = ptable_suspend_get p t.
Proof. by destruct (ptable_get_ops_L p PMP_REG0 0 t) as (?&?&?&?). Qed.
Lemma ptable_busy_upd_L p b t :
  s3k_proc.ptable_busy_upd p b (proc_L <$> t) = fmap (M:=list) proc_L <$> ptable_busy_upd p b t.
Proof. by destruct (ptable_upd_ops_L p b 0 Int64.zero PMP_REG0 None t) as (?&?&?&?). Qed.
Lemma ptable_suspend_upd_L p b t :
  s3k_proc.ptable_suspend_upd p b (proc_L <$> t) =
  fmap (M:=list) proc_L <$> ptable_suspend_upd p b t.
Proof. by destruct (ptable_upd_ops_L p b 0 Int64.zero PMP_REG0 None t) as (?&?&?&?). Qed.
Lemma ptable_reg_upd_L p reg v t :
  s3k_proc.ptable_reg_upd p reg v (proc_L <$> t) =
  fmap (M:=list) proc_L <$> ptable_reg_upd p reg v t.
Proof. by destruct (ptable_upd_ops_L p false reg v PMP_REG0 None t) as (?&?&?&?). Qed.
Lemma ptable_pmp_upd_L p r c t :
  s3k_proc.ptable_pmp_upd p (pmpreg_L r) (pmpconf_L <$> c) (proc_L <$> t) =
  fmap (M:=list) proc_L <$> ptable_pmp_upd p r c t.
Proof. by destruct (ptable_upd_ops_L p false 0 Int64.zero r c t) as (?&?&?&?). Qed.
Lemma ptable_pmp_upd_None_L p r t :
  s3k_proc.ptable_pmp_upd p (pmpreg_L r) None (proc_L <$> t) =
  fmap (M:=list) proc_L <$> ptable_pmp_upd p r None t.
Proof. by apply (ptable_pmp_upd_L p r None). Qed.
Lemma ptable_pmp_upd_Some_L p r c t :
  s3k_proc.ptable_pmp_upd p (pmpreg_L r) (Some (pmpconf_L c)) (proc_L <$> t) =
  fmap (M:=list) proc_L <$> ptable_pmp_upd p r (Some c) t.
Proof. by apply (ptable_pmp_upd_L p r (Some c)). Qed.

#[global] Hint Rewrite ptable_busy_get_L ptable_suspend_get_L ptable_busy_upd_L
  ptable_suspend_upd_L ptable_reg_upd_L ptable_pmp_upd_None_L ptable_pmp_upd_Some_L
  : lemL.

Lemma proc_busy_get_L p : s3k_proc.proc_busy_get (proc_L p) = proc_busy_get p.
Proof. by apply proc_state_get_L. Qed.
Lemma proc_suspend_get_L p : s3k_proc.proc_suspend_get (proc_L p) = proc_suspend_get p.
Proof. by apply proc_state_get_L. Qed.
Lemma perm_subset_rw s t :
  s3k_proc.perm_subset (perms_L s) (perms_L t) = bool_decide (s ⊆ t).
Proof. by apply perm_subset_L. Qed.
Lemma perm_mem_rw s :
  (s3k_proc.perm_mem s3k_proc.PERM_READ (perms_L s) = bool_decide (PERM_READ ∈ s)) ∧
  (s3k_proc.perm_mem s3k_proc.PERM_WRITE (perms_L s) = bool_decide (PERM_WRITE ∈ s)) ∧
  (s3k_proc.perm_mem s3k_proc.PERM_EXEC (perms_L s) = bool_decide (PERM_EXEC ∈ s)).
Proof. done. Qed.
Lemma perm_mem_read_L s :
  s3k_proc.perm_mem s3k_proc.PERM_READ (perms_L s) = bool_decide (PERM_READ ∈ s).
Proof. done. Qed.
Lemma perm_mem_write_L s :
  s3k_proc.perm_mem s3k_proc.PERM_WRITE (perms_L s) = bool_decide (PERM_WRITE ∈ s).
Proof. done. Qed.
Lemma perm_mem_exec_L s :
  s3k_proc.perm_mem s3k_proc.PERM_EXEC (perms_L s) = bool_decide (PERM_EXEC ∈ s).
Proof. done. Qed.

#[global] Hint Rewrite proc_busy_get_L proc_suspend_get_L perm_subset_rw
  perm_mem_read_L perm_mem_write_L perm_mem_exec_L : lemL.

Lemma w64_zero_L : w64_of_nat 0 = Int64.zero.
Proof. done. Qed.
Lemma w8_zero_L : w8_of_nat 0 = Byte.zero.
Proof. done. Qed.
Lemma length_fmap_L {A B} (f : A → B) (l : list A) : List.length (f <$> l) = List.length l.
Proof. by apply length_fmap. Qed.

Lemma w64_to_nat_L w : w64_to_nat w = int64_to_nat w.
Proof. done. Qed.
Lemma w8_of_w64_L w : w8_of_w64 w = int64_to_byte w.
Proof. done. Qed.
Lemma w64_of_w8_L w : w64_of_w8 w = byte_to_int64 w.
Proof. done. Qed.

#[global] Hint Rewrite w64_zero_L w8_zero_L @length_fmap_L : lemL.

(** The word glue and ExecSem's conversions are the same functions. *)
Ltac glue_names :=
  change w64_to_nat with int64_to_nat in *; change w64_of_nat with nat_to_int64 in *;
  change w8_of_w64 with int64_to_byte in *; change w64_of_w8 with byte_to_int64 in *;
  change s3k_config.reg_cnt with REG_CNT in *; unfold w64_le_u in *.

Lemma bool_decide_impl P Q `{Decision P, Decision Q} :
  negb (bool_decide P) || bool_decide Q = bool_decide (P → Q).
Proof. repeat case_bool_decide; naive_solver. Qed.

(** Operations handled by the lemmas above are kept folded. *)
#[global] Arguments pmp_decode : simpl never.
#[global] Arguments rwx_decode : simpl never.
#[global] Arguments rwx_encode : simpl never.
#[global] Arguments pmpconf_unpack : simpl never.
#[global] Arguments s3k_proc.pmp_decode : simpl never.
#[global] Arguments s3k_proc.rwx_decode : simpl never.
#[global] Arguments s3k_proc.rwx_encode : simpl never.
#[global] Arguments s3k_proc.pmpconf_unpack : simpl never.
#[global] Arguments perms_L : simpl never.

(** Normalize the goal: library functions to stdpp form, Lem.Semantics operations
    on converted arguments to converted ExecSem results, and boolean tests
    to [decide]. *)
(** [simpl] reduces a match on these even under [simpl never]; make them
    opaque to tactics once their lemmas are proved. *)
#[global] Opaque pmp_decode rwx_decode rwx_encode pmpconf_unpack s3k_proc.pmp_decode
  s3k_proc.rwx_decode s3k_proc.rwx_encode s3k_proc.pmpconf_unpack perms_L
  word2pmpreg word2pmpreg_opt s3k_proc.word2pmpreg s3k_proc.word2pmpreg_opt.

Ltac lcbn :=
  cbn -[pmp_decode rwx_decode rwx_encode pmpconf_unpack s3k_proc.pmp_decode
        s3k_proc.rwx_decode s3k_proc.rwx_encode s3k_proc.pmpconf_unpack perms_L
        word2pmpreg word2pmpreg_opt s3k_proc.word2pmpreg s3k_proc.word2pmpreg_opt].

Ltac lnorm :=
  repeat (progress (simpl; unfold_aliases; glue_names;
    rewrite ?kernel_L_kptable;
    autorewrite with lem lemL;
    rewrite ?bool_decide_impl, ?bool_decide_andb, ?bool_decide_orb,
      ?bool_decide_negb, ?if_bool_decide)).

(** Case-split on the next ExecSem scrutinee (on the right-hand side), or
    otherwise on the next Lem.Semantics test. *)
Ltac lsplit :=
  match goal with
  | |- _ = ?R =>
      match R with
      | context [match ?X with _ => _ end] => let E := fresh "E" in destruct X eqn:E
      | context [if decide ?P then _ else _] => destruct (decide P)
      end
  | |- context [if decide ?P then _ else _] => destruct (decide P)
  | |- context [if ?b then _ else _] => let E := fresh "E" in destruct b eqn:E
  | |- context [match ?X with _ => _ end] => let E := fresh "E" in destruct X eqn:E
  end.

(** Close a goal relating two kernel states built from converted parts. *)
Ltac lfinish :=
  try done;
  unfold kres_L, sres_L, kernel_L, ctbl_L, cap_set, s3k_cap.cap_set, ptable_set,
    s3k_proc.ptable_set in *;
  unfold_aliases; simpl; rewrite ?update_insert, ?list_fmap_insert; simpl;
  try done; try (exfalso; naive_solver lia);
  unfold_words; rewrite ?Nat.add_1_r; try reflexivity;
  repeat f_equal; try done; try lia.

Ltac lsolve := lnorm; repeat (lsplit; lnorm); lfinish.
