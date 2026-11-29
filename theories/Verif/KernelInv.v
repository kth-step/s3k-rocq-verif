From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util config cap proc sched kernel.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Wp Abs Gen.
From S3K.Verif Require Import CapAbs ProcAbs KernelAbs.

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
  repr_wf_pmp : forall i p, kb.(types_kstate_procs) !! i = Some p ->
                length p.(types_proc_t_pmp).(types_pmp_t_addr) = PMP_CNT;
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

(** Updating a process preserves it if its PMP entries remain valid and as
many, its identifier unchanged, and it keeps its registers. *)
Lemma repr_wf_set_proc kb p pr pr' :
  kb.(types_kstate_procs) !! p = Some pr ->
  Forall pmpconf_repr_wf (pmp_abs pr'.(types_proc_t_pmp)) ->
  length pr'.(types_proc_t_pmp).(types_pmp_t_addr) = length pr.(types_proc_t_pmp).(types_pmp_t_addr) ->
  pr'.(types_proc_t_pid) = pr.(types_proc_t_pid) ->
  length pr'.(types_proc_t_regs) = length pr.(types_proc_t_regs) ->
  repr_wf kb ->
  repr_wf (kb <| types_kstate_procs := <[p := pr']> kb.(types_kstate_procs) |>).
Proof.
  intros Hpr Hpmp Hplen Hpid Hlen [Hprocs Ht Hm He Hmc Hme Hn Hr Hrp].
  split; barocq_simpl "records" goal; try done.
  - intros i q. rewrite list_lookup_insert. case_decide as Hi.
    + destruct Hi as [Hi _]. subst i. intros [= <-]. split; [done|].
      rewrite Hpid. by apply (Hprocs p pr).
    + apply Hprocs.
  - by rewrite length_insert.
  - intros i q. rewrite list_lookup_insert. case_decide as Hi.
    + destruct Hi as [Hi _]. subst i. intros [= <-]. rewrite Hlen. by apply (Hr p pr).
    + apply Hr.
  - intros i q. rewrite list_lookup_insert. case_decide as Hi.
    + destruct Hi as [Hi _]. subst i. intros [= <-]. rewrite Hplen. by apply (Hrp p pr).
    + apply Hrp.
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
  intros Hpr Hpmp Hpid Hlen Hwf. apply (repr_wf_set_proc _ _ pr); [done | | by rewrite Hpmp | done | done | done].
  rewrite Hpmp. by destruct (repr_wf_procs _ Hwf p pr Hpr).
Qed.

(** ** The process table

The part of [repr_wf] about the process table alone: what the helpers of the
[Proc] module need, and preserve. *)
Definition procs_wf (procs : list Types_proc_t) : Prop :=
  length procs = PROC_CNT /\
  forall i p, procs !! i = Some p ->
    proc_repr_wf i p /\ length p.(types_proc_t_regs) = REG_CNT /\
    length p.(types_proc_t_pmp).(types_pmp_t_addr) = PMP_CNT.

(** What a run learns about a process when it is looked up ([Barocq.lookup]
below): its invariant and the lengths of its registers and PMP entries, and
the length of the table. *)
Lemma proc_lookup_wf procs p pr :
  procs !! p = Some pr -> procs_wf procs ->
  proc_repr_wf p pr /\ length pr.(types_proc_t_regs) = REG_CNT /\
  length pr.(types_proc_t_pmp).(types_pmp_t_addr) = PMP_CNT /\ length procs = PROC_CNT.
Proof. intros Hpr [Hn Hw]. destruct (Hw _ _ Hpr) as (? & ? & ?). done. Qed.

Lemma repr_wf_procs_wf kb : repr_wf kb -> procs_wf kb.(types_kstate_procs).
Proof.
  intros Hr. split; [apply Hr|]. intros i p Hp.
  split_and!; [exact (repr_wf_procs _ Hr _ _ Hp) | exact (repr_wf_regs _ Hr _ _ Hp) | exact (repr_wf_pmp _ Hr _ _ Hp)].
Qed.

Lemma repr_wf_set_procs kb procs :
  procs_wf procs -> repr_wf kb -> repr_wf (kb <| types_kstate_procs := procs |>).
Proof.
  intros [Hn Hp] [_ Ht Hm He Hmc Hme _ _ _]. split; barocq_simpl "records" goal; try done.
  all: intros i q Hq; apply (Hp i q Hq).
Qed.

(** An update of a process that keeps it well-represented. *)
Lemma procs_wf_insert procs p pr pr' :
  procs !! p = Some pr ->
  Forall pmpconf_repr_wf (pmp_abs pr'.(types_proc_t_pmp)) ->
  length pr'.(types_proc_t_pmp).(types_pmp_t_addr) = length pr.(types_proc_t_pmp).(types_pmp_t_addr) ->
  pr'.(types_proc_t_pid) = pr.(types_proc_t_pid) ->
  length pr'.(types_proc_t_regs) = length pr.(types_proc_t_regs) ->
  procs_wf procs -> procs_wf (<[p := pr']> procs).
Proof.
  intros Hpr Hpmp Hplen Hpid Hlen [Hn Hw]. split; [by rewrite length_insert|].
  intros i q. rewrite list_lookup_insert. case_decide as Hi.
  - destruct Hi as [Hi _]. subst i. intros [= <-].
    destruct (Hw p pr Hpr) as ([_ Hid] & Hr & Hm). split_and!; [split; [done | by rewrite Hpid] | lia | lia].
  - apply Hw.
Qed.

Lemma procs_wf_insert_same_pmp procs p pr pr' :
  procs !! p = Some pr ->
  pr'.(types_proc_t_pmp) = pr.(types_proc_t_pmp) ->
  pr'.(types_proc_t_pid) = pr.(types_proc_t_pid) ->
  length pr'.(types_proc_t_regs) = length pr.(types_proc_t_regs) ->
  procs_wf procs -> procs_wf (<[p := pr']> procs).
Proof.
  intros Hpr Hpmp Hpid Hlen Hw. apply (procs_wf_insert _ _ pr); try done; rewrite ?Hpmp; try done.
  destruct Hw as [_ Hw]. by destruct (Hw p pr Hpr) as ([? _] & _).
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

(** ** PMP entries under updates *)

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

(** ** The monitor table

The process controlled by a capability: under the invariant, the process
stored in a non-empty monitor capability (one-based) is the abstract one
([mpid], zero-based), and it exists. *)
Lemma mon_target kb i v c :
  kinv kb -> kb.(types_kstate_mon_table) !! i = Some v -> mon_abs v = Some c ->
  pid_abs v.(types_mon_t_pid) = Some c.(cdata).(mpid) /\ c.(cdata).(mpid) < PROC_CNT.
Proof.
  intros Hinv Hv Hc. destruct (cap_abs_Some _ _ Hc) as [Hne ->]. cbn [cdata mpid cr_data mon_repr].
  pose proof (repr_wf_mon_pid _ _ _ (proj1 Hinv) Hv Hne) as Hpid.
  split.
  - unfold id_abs. rewrite Int64.eq_false by done. done.
  - destruct Hinv as [_ (_ & _ & _ & _ & (_ & Hrange & _) & _)].
    apply (Hrange i).
    rewrite kabs_kmon_tbl. unfold mon_range. rewrite cap_get_abs, Hv. cbn.
    rewrite cap_abs_nonempty by done. by apply elem_of_singleton.
Qed.

(** The invariant of the monitor table: a non-empty monitor capability
controls a process, its identifier (one-based) is that of a process. *)
Notation mon_slot_wf :=
  (fun b : Types_mon_t =>
    pid_abs b.(types_mon_t_pid) = Some (w2n b.(types_mon_t_pid) - 1) /\
    w2n b.(types_mon_t_pid) - 1 < PROC_CNT) (only parsing).

Notation mon_inv := (@ctable_inv Types_mon_t mon_t mon_repr Config_mon_table_size mon_slot_wf).

Lemma kinv_mon_inv kb : kinv kb -> mon_inv kb.(types_kstate_mon_table).
Proof.
  intros Hinv. split; [exact (kinv_mon_wf _ Hinv) | exact (repr_wf_mon _ (proj1 Hinv)) |].
  intros i b Hb Hne. destruct (mon_target _ _ _ _ Hinv Hb (cap_abs_nonempty b Hne)) as (H1 & H2).
  split; done.
Qed.

(** ** The time slice table

Time slices of an invariant state: a non-empty time slice capability is on a
hart of the platform, and its slots are within the schedule. *)
Lemma tsl_slot kb i v :
  kinv kb -> kb.(types_kstate_tsl_table) !! i = Some v -> types_tsl_t_cfree v <> Int64.zero ->
  0 < w2n v.(types_tsl_t_size) /\ w2n v.(types_tsl_t_free) <= w2n v.(types_tsl_t_size) /\
  w2n v.(types_tsl_t_base) + w2n v.(types_tsl_t_size) <= w2n Config_max_time_slot /\
  w2n v.(types_tsl_t_hart) < w2n Platform_num_harts.
Proof.
  intros [_ (_ & _ & _ & (_ & Hc & _) & _ & _)] Hv Hne.
  rewrite <- TSLOT_CNT_def, <- HART_CNT_def.
  rewrite kabs_ktsl_tbl in Hc. specialize (Hc i).
  rewrite cap_get_abs, Hv in Hc. cbn in Hc. rewrite cap_abs_nonempty in Hc by done.
  exact (Hc _ eq_refl).
Qed.

(** The invariant of the time slice table. *)
Notation tsl_slot_wf :=
  (fun b : Types_tsl_t =>
    0 < w2n b.(types_tsl_t_size) /\ w2n b.(types_tsl_t_free) <= w2n b.(types_tsl_t_size) /\
    w2n b.(types_tsl_t_base) + w2n b.(types_tsl_t_size) <= w2n Config_max_time_slot /\
    w2n b.(types_tsl_t_hart) < w2n Platform_num_harts) (only parsing).

Notation tsl_inv := (@ctable_inv Types_tsl_t tsl_t tsl_repr Config_tsl_table_size tsl_slot_wf).

Lemma kinv_tsl_inv kb : kinv kb -> tsl_inv kb.(types_kstate_tsl_table).
Proof.
  intros Hinv. split; [exact (kinv_tsl_wf _ Hinv) | exact (repr_wf_tsl _ (proj1 Hinv)) |].
  intros i b Hb Hne. exact (tsl_slot _ _ _ Hinv Hb Hne).
Qed.

(** ** The memory table *)

(** The facts [Mem_clear_slot] needs about the slot of every capability of a
table [t]: it is a PMP entry or none, and if the capability is owned and has
an entry, its owner is a process ([mem_table_wf]). *)
Definition mem_slots_wf (t : list Types_mem_t) : Prop :=
  forall i v, t !! i = Some v ->
    Z.to_nat (Int.unsigned v.(types_mem_t_slot)) <= PMP_CNT /\
    forall p r, pid_abs v.(types_mem_t_owner) = Some p -> pmp_slot_abs v.(types_mem_t_slot) = Some r ->
      p < PROC_CNT.

Lemma kinv_mem_slots_wf kb : kinv kb -> mem_slots_wf kb.(types_kstate_mem_table).
Proof.
  intros [Hrepr (_ & Hpt & (_ & _ & _ & Hslot & _) & _)] i v Hv.
  destruct (Forall_lookup_1 _ _ _ _ (repr_wf_mem_cap _ Hrepr) Hv) as (_ & Hs & _).
  split; [done|]. intros p r Hp Hr.
  destruct (decide (types_mem_t_cfree v = Int64.zero)) as [Hz|Hnz].
  { (* an empty slot has no owner *)
    rewrite (Forall_lookup_1 _ _ _ _ (repr_wf_mem _ Hrepr) Hv Hz) in Hp. done. }
  destruct (Hslot i p r) as [conf Hconf].
  { cbn [kabs kernel.kmem_tbl]. unfold cap_owner, mem_mslot.
    rewrite cap_get_abs, Hv. cbn. rewrite (@cap_abs_nonempty _ _ mem_repr v Hnz). cbn.
    split; [by eexists | done]. }
  cbn [kabs kernel.kptable] in Hconf. unfold ptable_pmp_get, ptable_get in Hconf.
  destruct (array_abs proc_abs (types_kstate_procs kb) !! p) eqn:Hq; [|done].
  apply lookup_lt_Some in Hq. rewrite array_abs_length, (repr_wf_nprocs _ Hrepr) in Hq. exact Hq.
Qed.

(** The invariant of the memory table: A memory capability is within the address space, its slot is a PMP entry or
none, its permissions are three bits, and if it is owned and has an entry, its
owner is a process. *)
Notation mem_slot_wf :=
  (fun b : Types_mem_t =>
    w2n b.(types_mem_t_base) + w2n b.(types_mem_t_size) <= MEM_ADDR_LIMIT /\
    Z.to_nat (Int.unsigned b.(types_mem_t_slot)) <= PMP_CNT /\
    Int.and b.(types_mem_t_rwx) (Int.repr 7) = b.(types_mem_t_rwx) /\
    (forall p r, pid_abs b.(types_mem_t_owner) = Some p -> pmp_slot_abs b.(types_mem_t_slot) = Some r ->
       p < PROC_CNT)) (only parsing).

Notation mem_inv := (@ctable_inv Types_mem_t mem_t mem_repr Config_mem_table_size mem_slot_wf).

Lemma kinv_mem_inv kb : kinv kb -> mem_inv kb.(types_kstate_mem_table).
Proof.
  intros Hinv. split; [exact (kinv_mem_wf _ Hinv) | exact (repr_wf_mem _ (proj1 Hinv)) |].
  intros i b Hb _.
  destruct (Forall_lookup_1 _ _ _ _ (repr_wf_mem_cap _ (proj1 Hinv)) Hb) as (H1 & H2 & H3).
  split_and!; [done | done | done |]. exact (proj2 (kinv_mem_slots_wf _ Hinv i b Hb)).
Qed.

(** The owner of an authorized capability is a process with all its PMP
entries ([ctable_wf], [ptable_wf]). *)
Lemma kinv_mem_owner_proc kb o i c :
  kinv kb -> cap_owner_get (mem_table_abs kb.(types_kstate_mem_table)) o i = Some c ->
  exists pr, kb.(types_kstate_procs) !! o = Some pr /\
             length pr.(types_proc_t_pmp).(types_pmp_t_addr) = PMP_CNT.
Proof.
  intros [_ (Hlen & Hpt & ((_ & Hown & _) & _) & _)] Hc.
  cbn [kabs kernel.kptable kernel.kmem_tbl] in Hlen, Hpt, Hown.
  assert (Ho : o < PROC_CNT).
  { unfold cap_owner_get in Hc. destruct (cap_get _ i) as [[ci|]|] eqn:Hg; try done.
    case_decide as Hco; [|done]. injection Hc as <-. by apply (Hown i o ci). }
  rewrite array_abs_length in Hlen.
  destruct (lookup_lt_is_Some_2 (types_kstate_procs kb) o) as [pr Hpr]; [lia|].
  exists pr. split; [done|].
  assert (Hl : array_abs proc_abs (types_kstate_procs kb) !! o = Some (proc_abs pr))
    by (rewrite array_abs_lookup, Hpr; done).
  destruct (Forall_lookup_1 _ _ _ _ Hpt Hl) as [_ Hl'].
  by rewrite proc_abs_ppmp, pmp_abs_length in Hl'.
Qed.

(** ** The schedule *)

(** The schedule of an invariant state has an entry for every hart and slot. *)
Lemma kinv_hsched kb h :
  kinv kb -> h < HART_CNT ->
  exists hs, kb.(types_kstate_sched) !! h = Some hs /\ length hs = TSLOT_CNT.
Proof.
  intros [_ (_ & _ & _ & _ & _ & Hlen & Hwf)] Hh. rewrite kabs_ksched in Hlen, Hwf.
  unfold sched_abs in Hlen. rewrite array_abs_length in Hlen.
  destruct (lookup_lt_is_Some_2 kb.(types_kstate_sched) h) as [hs Hhs]; [lia|].
  exists hs. split; [done|].
  assert (Hq : sched_abs kb.(types_kstate_sched) !! h = Some (hsched_abs hs))
    by (unfold sched_abs; rewrite array_abs_lookup; by rewrite Hhs).
  destruct (Hwf _ _ Hq) as [Hsz _]. unfold hsched_abs, hsched_size in Hsz.
  by rewrite array_abs_length in Hsz.
Qed.

(** The shape of a schedule: one row per hart, one entry per slot. *)
Definition sched_shape (s : list (list Types_frame_t)) : Prop :=
  length s = w2n Platform_num_harts /\
  Forall (fun hs => length hs = w2n Config_max_time_slot) s.

(** What a run learns about a row of the schedule when it is looked up: its
length, and the length of the schedule. *)
Lemma sched_lookup_shape s h hs :
  s !! h = Some hs -> sched_shape s ->
  length hs = w2n Config_max_time_slot /\ length s = w2n Platform_num_harts.
Proof. intros Hhs [Hn Hrows]. split; [exact (Forall_lookup_1 _ _ _ _ Hrows Hhs) | done]. Qed.

Lemma kinv_sched_shape kb : kinv kb -> sched_shape kb.(types_kstate_sched).
Proof.
  intros Hinv. pose proof Hinv as [_ (_ & _ & _ & _ & _ & Hlen & _)].
  rewrite kabs_ksched in Hlen. unfold sched_abs in Hlen. rewrite array_abs_length in Hlen.
  split; [by rewrite Hlen, HART_CNT_def|].
  apply Forall_lookup_2. intros h hs Hhs.
  destruct (kinv_hsched kb h Hinv) as (hs' & Hhs' & Hl).
  { apply lookup_lt_Some in Hhs. lia. }
  rewrite Hhs in Hhs'. injection Hhs' as <-. by rewrite Hl, TSLOT_CNT_def.
Qed.

(** A process in the schedule exists: an entry of non-zero length is justified
by a time slice capability, whose owner is a process. *)
Lemma kinv_sched_proc kb h hs i f p :
  kinv kb -> kb.(types_kstate_sched) !! h = Some hs -> hs !! i = Some f ->
  pid_abs f.(types_frame_t_pid) = Some p -> p < PROC_CNT.
Proof.
  intros [_ (_ & _ & _ & [Hc _] & _ & _ & Hwf)] Hhs Hf Hp.
  rewrite kabs_ksched, kabs_ktsl_tbl in Hwf. rewrite kabs_ktsl_tbl in Hc.
  assert (Hq : sched_abs kb.(types_kstate_sched) !! h = Some (hsched_abs hs))
    by (unfold sched_abs; rewrite array_abs_lookup; by rewrite Hhs).
  destruct (Hwf _ _ Hq) as (_ & _ & Hzero & Hnz).
  assert (Hg : hsched_get (hsched_abs hs) i = Some (Some p, w2n f.(types_frame_t_length))).
  { unfold hsched_get, hsched_abs. rewrite array_abs_lookup. rewrite Hf. cbn.
    unfold frame_abs. by rewrite Hp. }
  destruct (decide (w2n f.(types_frame_t_length) = 0)) as [E|E].
  - specialize (Hzero _ _ _ (conj Hg E)). done.
  - destruct (Hnz _ _ _ (conj Hg E)) as (j & ci & Hci & Hown & _).
    destruct Hc as (_ & Hrange & _). exact (Hrange j p ci (conj Hci Hown)).
Qed.

(** The facts of the elements of the process table and of the schedule, with
their lookups ([Barocq.lookup]): the invariant of a process and the lengths of
its registers and PMP entries, the length of a row. *)
Elpi Barocq.lookup "proc_lookup_wf".
Elpi Barocq.lookup "sched_lookup_shape".
