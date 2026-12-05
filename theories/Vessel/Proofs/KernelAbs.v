From stdpp Require Import prelude propset.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util config cap proc sched kernel.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Abs.
From S3K.Vessel.Lib Require Import WordRel.
From S3K.Verif Require Import CapAbs MonAbs TslAbs MemAbs ProcAbs SchedAbs KernelAbs KernelInv.
From S3K.Vessel.Proofs Require Import Abs Data.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * The decoded state and the specification

[dabs] abstracts the decoded state to the specification as [kabs] does the
Barocq state, field by field: [kabs kb = dabs (ks_dec kb)] ([kabs_dabs]). The
invariant [kinv] is [repr_A] and [kernel_wf] of the decoded state
([kinv_dec]). The functional step is stated on decoded states only. *)

Lemma w2n_zero_iff w : w2n w = 0 <-> w = Int64.zero.
Proof. split; [intros H; apply w2n_inj; by rewrite H | intros ->; done]. Qed.

Lemma w2n32_zero_iff x : w2n32 x = 0 <-> x = Int.zero.
Proof. split; [intros H; apply w2n32_inj; by rewrite H | intros ->; done]. Qed.

(** ** Identifiers

One-based, zero for none, as in Barocq. *)
Definition id_of (n : nat) : option nat := if decide (n = 0) then None else Some (n - 1).

Lemma id_abs_dec w : id_abs w = id_of (w2n w).
Proof.
  unfold id_abs, id_of. destruct (Int64.eq w Int64.zero) eqn:E.
  - apply Int64.same_if_eq in E. subst. done.
  - rewrite decide_False; [done|]. intros H%w2n_zero_iff. subst. by rewrite Int64.eq_true in E.
Qed.

(** ** Capabilities, generically

A decoded capability kind: its header and its data. A slot with no free extent
is empty. *)
Class DCap (D A : Type) := {
  dc_owner : D -> nat;
  dc_free : D -> nat;
  dc_size : D -> nat;
  dc_data : D -> A;
  dc_zero : D;
}.

Section DCap.

Context {D A : Type} `{!DCap D A}.

Definition dcap_abs (d : D) : option (cap_t A) :=
  if decide (dc_free d = 0) then None
  else Some {| cowner := id_of (dc_owner d); cfree := dc_free d; csize := dc_size d; cdata := dc_data d |}.

Definition dtable_abs (t : list D) : cap_table_t A := dcap_abs <$> t.

(** What the abstraction forgets: an empty slot is the zero slot. *)
Definition dtable_repr (t : list D) : Prop := Forall (fun d => dc_free d = 0 -> d = dc_zero) t.

Lemma dcap_abs_empty d : dc_free d = 0 -> dcap_abs d = None.
Proof. unfold dcap_abs. intros H. by rewrite decide_True. Qed.

Lemma dcap_abs_nonempty d :
  dc_free d <> 0 ->
  dcap_abs d = Some {| cowner := id_of (dc_owner d); cfree := dc_free d; csize := dc_size d; cdata := dc_data d |}.
Proof. unfold dcap_abs. intros H. by rewrite decide_False. Qed.

Lemma dtable_get t i : cap_get (dtable_abs t) i = dcap_abs <$> t !! i.
Proof. unfold cap_get, dtable_abs. apply list_lookup_fmap. Qed.

Lemma dtable_size t : ctable_size (dtable_abs t) = length t.
Proof. unfold ctable_size, dtable_abs. apply length_fmap. Qed.

Lemma dtable_insert t i d : dtable_abs (<[ i := d ]> t) = <[ i := dcap_abs d ]> (dtable_abs t).
Proof. apply list_fmap_insert. Qed.

(** The facts of a well-formed table that the operations use, as [cap_wf] in
[CapAbs], on numbers. *)
Record dtable_wf (sz : nat) (t : list D) : Prop := {
  dwf_len : length t = sz;
  dwf_empty : forall i d, t !! i = Some d -> dc_free d = 0 -> dc_owner d = 0;
  dwf_owner : forall i d p, t !! i = Some d -> id_of (dc_owner d) = Some p -> p < PROC_CNT;
  dwf_free_le : forall i d, t !! i = Some d -> dc_free d <= dc_size d;
  dwf_range : forall i d, t !! i = Some d -> i + dc_size d <= length t;
  dwf_child : forall i d dj, t !! i = Some d -> dc_free d <> 0 -> dc_free d < dc_size d ->
    t !! (i + dc_free d) = Some dj -> dc_free dj <> 0 /\ dc_free d + dc_free dj <= dc_size d;
}.

Hypothesis dc_zero_owner : dc_owner dc_zero = 0.
Hypothesis dc_zero_size : dc_size dc_zero = 0.

Lemma dtable_wf_of sz t : ctable_wf (dtable_abs t) sz -> dtable_repr t -> dtable_wf sz t.
Proof.
  intros (Hfree & Hown & Hsize & Hidx & Hcov & Hsub & Hdisj) Hrepr.
  assert (Hget : forall i d, t !! i = Some d -> dc_free d <> 0 ->
    cap_get (dtable_abs t) i = Some (Some {| cowner := id_of (dc_owner d);
      cfree := dc_free d; csize := dc_size d; cdata := dc_data d |})).
  { intros i d Hd Hnz. rewrite dtable_get, Hd. cbn. by rewrite dcap_abs_nonempty. }
  assert (Hrange : forall i d j, t !! i = Some d -> dc_free d <> 0 ->
    j ∈ cap_range (dtable_abs t) i <-> i <= j /\ j < i + dc_size d).
  { intros i d j Hd Hnz. unfold cap_range. rewrite (Hget _ _ Hd Hnz). by rewrite elem_of_PropSet. }
  assert (Hfr : forall k dk x, t !! k = Some dk -> dc_free dk <> 0 ->
    x ∈ cap_frange (dtable_abs t) k <-> k <= x /\ x < k + dc_free dk).
  { intros k dk x Hk Hnk. unfold cap_frange. rewrite (Hget _ _ Hk Hnk). by rewrite elem_of_PropSet. }
  rewrite dtable_size in Hsize, Hidx.
  split.
  - done.
  - intros i d Hd Hz. rewrite (Forall_lookup_1 _ _ _ _ Hrepr Hd Hz). apply dc_zero_owner.
  - intros i d p Hd Hp. destruct (decide (dc_free d = 0)) as [Hz|Hnz].
    + rewrite (Forall_lookup_1 _ _ _ _ Hrepr Hd Hz), dc_zero_owner in Hp. done.
    + by apply (Hown i p _ (conj (Hget _ _ Hd Hnz) Hp)).
  - intros i d Hd. destruct (decide (dc_free d = 0)) as [Hz|Hnz]; [lia|].
    specialize (Hfree _ _ (Hget _ _ Hd Hnz)). cbn in Hfree. lia.
  - intros i d Hd. destruct (decide (dc_free d = 0)) as [Hz|Hnz].
    + rewrite (Forall_lookup_1 _ _ _ _ Hrepr Hd Hz), dc_zero_size.
      apply lookup_lt_Some in Hd. lia.
    + specialize (Hfree _ _ (Hget _ _ Hd Hnz)). cbn in Hfree.
      specialize (Hidx i (i + dc_size d - 1)). rewrite (Hrange _ _ _ Hd Hnz) in Hidx. lia.
  - intros i d dj Hd Hnz Hlt Hdj.
    pose proof (Hfree _ _ (Hget _ _ Hd Hnz)) as Hfd. cbn in Hfd.
    assert (Hnzj : dc_free dj <> 0).
    { (* the index after the free extent of [i] is in the free extent of some
         [k], which is that index itself *)
      intros Hz.
      assert (Hj_empty : cap_get (dtable_abs t) (i + dc_free d) = Some None).
      { rewrite dtable_get, Hdj. cbn. by rewrite dcap_abs_empty. }
      assert (Hj : i + dc_free d ∈ cap_range (dtable_abs t) i) by (rewrite (Hrange _ _ _ Hd Hnz); lia).
      destruct (Hcov _ _ Hj) as [k Hk].
      destruct (t !! k) as [dk|] eqn:Hdk.
      2: { unfold cap_frange in Hk. rewrite dtable_get, Hdk in Hk. cbn in Hk. set_solver. }
      destruct (decide (dc_free dk = 0)) as [Hzk|Hnk].
      { unfold cap_frange in Hk. rewrite dtable_get, Hdk in Hk. cbn in Hk.
        rewrite dcap_abs_empty in Hk by done. set_solver. }
      pose proof (Hk' := Hk). rewrite (Hfr _ _ _ Hdk Hnk) in Hk'.
      destruct (decide (k = i + dc_free d)) as [->|Hkj].
      { rewrite (Hget _ _ Hdk Hnk) in Hj_empty. done. }
      destruct (decide (k < i)).
      { assert (Hi : i ∈ cap_frange (dtable_abs t) k) by (rewrite (Hfr _ _ _ Hdk Hnk); lia).
        assert (k <> i) as Hne by lia. pose proof (Hdisj k i (conj Hne Hi)) as E. rewrite (Hget _ _ Hd Hnz) in E. done. }
      destruct (decide (k = i)) as [->|Hki].
      { rewrite Hd in Hdk. injection Hdk as <-. lia. }
      assert (Hki' : k ∈ cap_frange (dtable_abs t) i) by (rewrite (Hfr _ _ _ Hd Hnz); lia).
      assert (i <> k) as Hne by lia. pose proof (Hdisj i k (conj Hne Hki')) as E. rewrite (Hget _ _ Hdk Hnk) in E. done. }
    split; [done|].
    pose proof (Hfree _ _ (Hget _ _ Hdj Hnzj)) as Hfj. cbn in Hfj.
    assert (Hj : i + dc_free d ∈ cap_range (dtable_abs t) i) by (rewrite (Hrange _ _ _ Hd Hnz); lia).
    specialize (Hsub _ _ Hj (i + dc_free d + dc_size dj - 1)).
    rewrite (Hrange _ _ _ Hdj Hnzj), (Hrange _ _ _ Hd Hnz) in Hsub. lia.
Qed.

End DCap.

(** ** The three kinds *)

#[export] Instance mon_dcap : DCap mon_A mon_t := {|
  dc_owner := ma_owner; dc_free := ma_cfree; dc_size := ma_csize;
  dc_data a := {| mpid := ma_pid a - 1 |};
  dc_zero := mk_mon_A 0 0 0 0;
|}.

#[export] Instance tsl_dcap : DCap tsl_A tsl_t := {|
  dc_owner := ta_owner; dc_free := ta_cfree; dc_size := ta_csize;
  dc_data a := {| thart := ta_hart a; tbase := ta_base a; tsize := ta_size a; tfree := ta_free a |};
  dc_zero := mk_tsl_A 0 0 0 0 0 0 0;
|}.

(** The PMP slot, one-based; zero, or larger than [PMP_CNT], means none. *)
Definition slot_of (n : nat) : option pmpreg_t :=
  if decide (n = 0 \/ PMP_CNT < n) then None else Some (num2pmpreg_t (n - 1)).

#[export] Instance mem_dcap : DCap mem_A mem_t := {|
  dc_owner := ea_owner; dc_free := ea_cfree; dc_size := ea_csize;
  dc_data a := {| mbase := ea_base a; msize := ea_size a; mslot := slot_of (ea_slot a);
                  mperm := perm_abs (ea_rwx a) |};
  dc_zero := mk_mem_A 0 0 0 0 Int.zero 0 0;
|}.

(** ** The schedule *)

Definition frame_abs_A (f : frame_A) : option nat * nat := (id_of (fa_pid f), fa_length f).
Definition hsched_abs_A (l : list frame_A) : hsched_t := HSched (frame_abs_A <$> l).
Definition sched_abs_A (s : list (list frame_A)) : sched_t := hsched_abs_A <$> s.

(** ** The state *)

Definition dabs (k : kstate_A) : kernel_t := {|
  kptable := array_abs proc_abs k.(ka_procs);
  ktsl_tbl := dtable_abs k.(ka_tsl);
  kmon_tbl := dtable_abs k.(ka_mon);
  kmem_tbl := dtable_abs k.(ka_mem);
  ksched := sched_abs_A k.(ka_sched);
|}.

Lemma cap_abs_dec {B A D} `{!CapRepr B A} `{!DCap D A} (dec : B -> D) b :
  dc_owner (dec b) = w2n (cr_owner b) -> dc_free (dec b) = w2n (cr_free b) ->
  dc_size (dec b) = w2n (cr_size b) -> dc_data (dec b) = cr_data b ->
  cap_abs b = dcap_abs (dec b).
Proof.
  intros Ho Hf Hs Hd. unfold cap_abs, dcap_abs. rewrite Ho, Hf, Hs, Hd, <- id_abs_dec.
  destruct (Int64.eq (cr_free b) Int64.zero) eqn:E.
  - apply Int64.same_if_eq in E. rewrite E. done.
  - rewrite decide_False; [done|]. intros H%w2n_zero_iff. rewrite H, Int64.eq_true in E. done.
Qed.

Lemma kabs_dabs kb : kabs kb = dabs (ks_dec kb).
Proof.
  unfold kabs, dabs, ks_dec. cbn. f_equal.
  - unfold tsl_table_abs, cap_table_abs, array_abs, dtable_abs. rewrite <- list_fmap_compose.
    apply list_fmap_ext. intros _ b _. by apply cap_abs_dec.
  - unfold cap_table_abs, array_abs, dtable_abs. rewrite <- list_fmap_compose.
    apply list_fmap_ext. intros _ b _. by apply cap_abs_dec.
  - unfold cap_table_abs, array_abs, dtable_abs. rewrite <- list_fmap_compose.
    apply list_fmap_ext. intros _ b _. by apply cap_abs_dec.
  - unfold sched_abs, sched_abs_A, array_abs. rewrite <- list_fmap_compose.
    apply list_fmap_ext. intros _ l _. unfold hsched_abs, hsched_abs_A, array_abs. cbn.
    rewrite <- list_fmap_compose. f_equal. apply list_fmap_ext. intros _ f _.
    unfold frame_abs, frame_abs_A. cbn. by rewrite id_abs_dec.
Qed.

(** ** The representation invariant *)

(** A non-empty monitor capability controls a process; a memory capability is
in the address space, its slot is a PMP entry and its permissions are three
bits. *)
Definition mon_repr_A (a : mon_A) : Prop := ma_cfree a <> 0 -> ma_pid a <> 0.

Definition mem_repr_A (a : mem_A) : Prop :=
  ea_base a + ea_size a <= MEM_ADDR_LIMIT /\ ea_slot a <= PMP_CNT /\
  Int.and (ea_rwx a) (Int.repr 7) = ea_rwx a.

Record repr_A (k : kstate_A) : Prop := {
  ra_tsl : dtable_repr k.(ka_tsl);
  ra_mon : dtable_repr k.(ka_mon);
  ra_mem : dtable_repr k.(ka_mem);
  ra_mon_cap : Forall mon_repr_A k.(ka_mon);
  ra_mem_cap : Forall mem_repr_A k.(ka_mem);
  ra_procs : procs_wf k.(ka_procs);
}.

Definition kinv_A (k : kstate_A) : Prop := repr_A k /\ kernel_wf (dabs k).

Lemma dtable_repr_dec {B A D} `{!CapRepr B A} `{!DCap D A} (dec : B -> D) t :
  (forall b, dc_free (dec b) = w2n (cr_free b)) ->
  (forall b, dec b = dc_zero <-> b = cr_zero) ->
  cap_repr_wf t <-> dtable_repr (dec <$> t).
Proof.
  intros Hf Hz. unfold cap_repr_wf, dtable_repr. rewrite Forall_fmap. apply Forall_iff.
  intros b. cbn. rewrite Hf, w2n_zero_iff, Hz. done.
Qed.

Lemma repr_wf_dec kb : repr_wf kb <-> repr_A (ks_dec kb).
Proof.
  assert (Hmon : forall b, mon_dec b = mk_mon_A 0 0 0 0 <-> b = cr_zero).
  { intros [o f s p]. unfold mon_dec. cbn. split; [|by intros [= -> -> -> ->]].
    intros [= Ho Hf Hs Hp]. apply w2n_zero_iff in Ho, Hf, Hs, Hp. by subst. }
  assert (Htsl : forall b, tsl_dec b = mk_tsl_A 0 0 0 0 0 0 0 <-> b = cr_zero).
  { intros [o f s h ba si fr]. unfold tsl_dec. cbn. split; [|by intros [= -> -> -> -> -> -> ->]].
    intros [= Ho Hf Hs Hh Hb Hsi Hfr]. apply w2n_zero_iff in Ho, Hf, Hs, Hh, Hb, Hsi, Hfr. by subst. }
  assert (Hmem : forall b, mem_dec b = mk_mem_A 0 0 0 0 Int.zero 0 0 <-> b = cr_zero).
  { intros [o f s sl r ba si]. unfold mem_dec. cbn. split; [|by intros [= -> -> -> -> -> -> ->]].
    intros [= Ho Hf Hs Hsl Hr Hb Hsi]. apply w2n_zero_iff in Ho, Hf, Hs, Hb, Hsi.
    apply w2n32_zero_iff in Hsl. by subst. }
  split.
  - intros [Ht Hm He Hmc Hme Hn Hr Hp]. split; cbn.
    + by apply (dtable_repr_dec tsl_dec).
    + by apply (dtable_repr_dec mon_dec).
    + by apply (dtable_repr_dec mem_dec).
    + apply Forall_fmap. eapply Forall_impl; [exact Hmc|]. intros b Hb Hf Hp0. apply Hb.
      * intros E. apply Hf. cbn. by rewrite E.
      * by apply w2n_zero_iff.
    + apply Forall_fmap. eapply Forall_impl; [exact Hme|]. intros b (H1 & H2 & H3). done.
    + split; [done|]. intros i p Hp0. split; [by apply (Hr i)|by apply (Hp i)].
  - intros [Ht Hm He Hmc Hme [Hn Hpr]]. cbn in *. split.
    + by apply (dtable_repr_dec tsl_dec).
    + by apply (dtable_repr_dec mon_dec).
    + by apply (dtable_repr_dec mem_dec).
    + rewrite Forall_fmap in Hmc. eapply Forall_impl; [exact Hmc|]. intros b Hb Hf Hp0. apply Hb.
      * cbn. intros E%w2n_zero_iff. by apply Hf.
      * cbn. by rewrite Hp0.
    + rewrite Forall_fmap in Hme. eapply Forall_impl; [exact Hme|]. intros b (H1 & H2 & H3). done.
    + done.
    + intros i p Hp0. by apply (Hpr i).
    + intros i p Hp0. by apply (Hpr i).
Qed.

Lemma kinv_dec kb : kinv kb <-> kinv_A (ks_dec kb).
Proof. unfold kinv, kinv_A. by rewrite repr_wf_dec, kabs_dabs. Qed.
