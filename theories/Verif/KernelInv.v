From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util config cap proc kernel.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Import Wp Abs CapAbs ProcAbs KernelAbs.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Invariant of the kernel state

As [wkernel_wf] of HOL4, the invariant has two parts: the well-formedness
[kernel_wf] of the abstract state, from the specification, and [repr_wf],
facts about the concrete representation that the abstraction forgets. The
preservation of [kernel_wf] by the operations of the specification does not
depend on the implementation. *)

(** ** Representation

As [wkernel_repr_wf] of HOL4, with in addition what follows from representing
an empty capability slot by its free extent ([cap_repr_wf]), and the
identifiers stored in the processes, which the glue code reads. *)

(** A PMP entry is empty, or in NAPOT mode with permissions only
([wpmpconf_wf]). *)
Definition pmpconf_repr_wf (conf : pmpconf_t) : Prop :=
  conf = pmpconf_zero \/
  conf.(wpmp_conf) = Byte.repr 24 |₈ (conf.(wpmp_conf) &₈ Byte.repr 7).

(** Process [i] (zero-based): its PMP entries ([wproc_wf]), and its identifier
(one-based), which the glue code passes to the kernel as [active_pid]. *)
Definition proc_repr_wf (i : nat) (p : Types_proc_t) : Prop :=
  Forall pmpconf_repr_wf (pmp_abs p.(types_proc_t_pmp)) /\
  pid_abs p.(types_proc_t_pid) = Some i.

(** A non-empty monitor capability controls a process ([wmon_cap_wf]); the
abstraction cannot tell the identifiers [0] and [1] apart. *)
Definition mon_cap_repr_wf (b : Types_mon_t) : Prop :=
  b.(types_mon_t_cfree) <> Int64.zero -> b.(types_mon_t_pid) <> Int64.zero.

(** A memory capability is within the address space, its slot is a PMP entry,
and its permissions are the three permission bits ([wmem_cap_wf]); the
abstraction maps larger slots to none and ignores the other bits. *)
Definition mem_cap_repr_wf (b : Types_mem_t) : Prop :=
  w2n b.(types_mem_t_base) + w2n b.(types_mem_t_size) <= MEM_ADDR_LIMIT /\
  Z.to_nat (Int.unsigned b.(types_mem_t_slot)) <= PMP_CNT /\
  Int.and b.(types_mem_t_rwx) (Int.repr 7) = b.(types_mem_t_rwx).

Record repr_wf (kb : Types_kstate) : Prop := {
  repr_wf_procs : forall i p, kb.(types_kstate_procs) !! i = Some p -> proc_repr_wf i p;
  repr_wf_tsl : cap_repr_wf kb.(types_kstate_tsl_table);
  repr_wf_mon : cap_repr_wf kb.(types_kstate_mon_table);
  repr_wf_mem : cap_repr_wf kb.(types_kstate_mem_table);
  repr_wf_mon_cap : Forall mon_cap_repr_wf kb.(types_kstate_mon_table);
  repr_wf_mem_cap : Forall mem_cap_repr_wf kb.(types_kstate_mem_table);
  repr_wf_nprocs : length kb.(types_kstate_procs) = PROC_CNT;
  repr_wf_regs : forall i p, kb.(types_kstate_procs) !! i = Some p ->
                 length p.(types_proc_t_regs) = REG_CNT;
}.

(** ** The representation invariant under updates *)

(** [repr_wf] reads only the process and capability tables. *)
Lemma repr_wf_ext kb kb' :
  kb'.(types_kstate_procs) = kb.(types_kstate_procs) ->
  kb'.(types_kstate_tsl_table) = kb.(types_kstate_tsl_table) ->
  kb'.(types_kstate_mon_table) = kb.(types_kstate_mon_table) ->
  kb'.(types_kstate_mem_table) = kb.(types_kstate_mem_table) ->
  repr_wf kb -> repr_wf kb'.
Proof. intros Hp Ht Hm He []. split; rewrite ?Hp, ?Ht, ?Hm, ?He; done. Qed.

(** The outputs of the Barocq functions and the schedule are not read. *)
Lemma repr_wf_set_errcode kb e : repr_wf kb -> repr_wf (kb <| types_kstate_errcode := e |>).
Proof. apply repr_wf_ext; done. Qed.
Lemma repr_wf_set_active_pid kb p : repr_wf kb -> repr_wf (kb <| types_kstate_active_pid := p |>).
Proof. apply repr_wf_ext; done. Qed.
Lemma repr_wf_set_reload kb b : repr_wf kb -> repr_wf (kb <| types_kstate_reload := b |>).
Proof. apply repr_wf_ext; done. Qed.
Lemma repr_wf_set_sched_timeout kb t : repr_wf kb -> repr_wf (kb <| types_kstate_sched_timeout := t |>).
Proof. apply repr_wf_ext; done. Qed.
Lemma repr_wf_set_sched kb s : repr_wf kb -> repr_wf (kb <| types_kstate_sched := s |>).
Proof. apply repr_wf_ext; done. Qed.

(** A new capability table keeps the invariant if its slots do. *)
Lemma repr_wf_set_mon_table kb t :
  cap_repr_wf t -> Forall mon_cap_repr_wf t ->
  repr_wf kb -> repr_wf (kb <| types_kstate_mon_table := t |>).
Proof. intros Ht Hc []. by split. Qed.

Lemma repr_wf_set_tsl_table kb t :
  cap_repr_wf t -> repr_wf kb -> repr_wf (kb <| types_kstate_tsl_table := t |>).
Proof. intros Ht []. by split. Qed.

Lemma repr_wf_set_mem_table kb t :
  cap_repr_wf t -> Forall mem_cap_repr_wf t ->
  repr_wf kb -> repr_wf (kb <| types_kstate_mem_table := t |>).
Proof. intros Ht Hc []. by split. Qed.

(** Updating a process preserves it if its PMP entries remain valid, its
identifier unchanged, and it keeps its registers. *)
Lemma repr_wf_set_proc kb p pr pr' :
  kb.(types_kstate_procs) !! p = Some pr ->
  Forall pmpconf_repr_wf (pmp_abs pr'.(types_proc_t_pmp)) ->
  pr'.(types_proc_t_pid) = pr.(types_proc_t_pid) ->
  length pr'.(types_proc_t_regs) = length pr.(types_proc_t_regs) ->
  repr_wf kb ->
  repr_wf (kb <| types_kstate_procs := <[p := pr']> kb.(types_kstate_procs) |>).
Proof.
  intros Hpr Hpmp Hpid Hlen [Hprocs Ht Hm He Hmc Hme Hn Hr]. split; barocq_simpl "records" goal; try done.
  - intros i q. rewrite list_lookup_insert. case_decide as Hi.
    + destruct Hi as [Hi _]. subst i. intros [= <-]. split; [done|].
      rewrite Hpid. by apply (Hprocs p pr).
    + apply Hprocs.
  - by rewrite length_insert.
  - intros i q. rewrite list_lookup_insert. case_decide as Hi.
    + destruct Hi as [Hi _]. subst i. intros [= <-]. rewrite Hlen. by apply (Hr p pr).
    + apply Hr.
Qed.

(** The common case: the PMP entries are unchanged. *)
Lemma repr_wf_set_proc_same_pmp kb p pr pr' :
  kb.(types_kstate_procs) !! p = Some pr ->
  pr'.(types_proc_t_pmp) = pr.(types_proc_t_pmp) ->
  pr'.(types_proc_t_pid) = pr.(types_proc_t_pid) ->
  length pr'.(types_proc_t_regs) = length pr.(types_proc_t_regs) ->
  repr_wf kb ->
  repr_wf (kb <| types_kstate_procs := <[p := pr']> kb.(types_kstate_procs) |>).
Proof.
  intros Hpr Hpmp Hpid Hlen Hwf. apply (repr_wf_set_proc _ _ pr); [done | | done | done | done].
  rewrite Hpmp. by destruct (repr_wf_procs _ Hwf p pr Hpr).
Qed.

(** What the invariant says about a non-empty monitor capability. *)
Lemma repr_wf_mon_pid kb i v :
  repr_wf kb -> kb.(types_kstate_mon_table) !! i = Some v ->
  v.(types_mon_t_cfree) <> Int64.zero -> v.(types_mon_t_pid) <> Int64.zero.
Proof. intros Hwf Hv. exact (Forall_lookup_1 _ _ _ _ (repr_wf_mon_cap _ Hwf) Hv). Qed.

(** ** Invariant *)

Definition kinv (kb : Types_kstate) : Prop := repr_wf kb /\ kernel_wf (kabs kb).

(** The facts about the capability tables that the refinement proofs use. *)

Lemma kinv_mon_wf kb : kinv kb -> mon_wf kb.(types_kstate_mon_table).
Proof.
  intros [Hrepr (_ & _ & _ & _ & [Hwf _] & _)].
  rewrite kabs_kmon_tbl, MON_TBL_SZ_def in Hwf.
  apply cap_wf_of_ctable_wf; [done | apply Hrepr].
Qed.

Lemma kinv_tsl_wf kb : kinv kb -> tsl_wf kb.(types_kstate_tsl_table).
Proof.
  intros [Hrepr (_ & _ & _ & [Hwf _] & _ & _)].
  rewrite kabs_ktsl_tbl, TSL_TBL_SZ_def in Hwf.
  apply cap_wf_of_ctable_wf; [done | apply Hrepr].
Qed.

Lemma kinv_mem_wf kb : kinv kb -> mem_wf kb.(types_kstate_mem_table).
Proof.
  intros [Hrepr (_ & _ & [Hwf _] & _ & _ & _)].
  rewrite kabs_kmem_tbl, MEM_TBL_SZ_def in Hwf.
  apply cap_wf_of_ctable_wf; [done | apply Hrepr].
Qed.
