From stdpp Require Import prelude gmap.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util config cap proc exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Import Wp Arith WpTactics Bits Abs CapAbs CapTactics CapSpec
  ProcAbs MemAbs KernelAbs KernelInv ProcSpec.

Import IntopNotations.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Specifications of the memory helpers *)

Lemma kstate_set_procs_eta kb : kb <| types_kstate_procs := kb.(types_kstate_procs) |> = kb.
Proof. by destruct kb. Qed.

(** [Mem_clear_slot] clears the PMP entry of a memory capability with owner
[owner] and slot [slot], if both are present ([ptable_pmp_try_clear]). The
owner, if any, is a process, and the slot is a PMP entry or none. *)
Lemma Mem_clear_slot_spec kb owner slot :
  procs_wf kb.(types_kstate_procs) ->
  Z.to_nat (Int.unsigned slot) <= PMP_CNT ->
  (forall p r, pid_abs owner = Some p -> pmp_slot_abs slot = Some r -> p < PROC_CNT) ->
  wp (Mem_clear_slot kb owner slot) (fun kb' => exists procs',
    kb' = kb <| types_kstate_procs := procs' |> /\
    ptable_pmp_try_clear (pid_abs owner) (pmp_slot_abs slot) (array_abs proc_abs kb.(types_kstate_procs)) =
      Some (array_abs proc_abs procs') /\
    procs_wf procs').
Proof.
  intros Hw Hslot Hown. unfold Mem_clear_slot, Types_invalid_pid.
  unfold Int64.cmpu, Int.cmpu. rewrite eq_dec_bool.
  destruct (decide (owner = Int64.repr 0)) as [->|Hno].
  - (* no owner *)
    rewrite bool_decide_eq_true_2 by done. cbn. apply wp_ret.
    exists kb.(types_kstate_procs). by rewrite kstate_set_procs_eta.
  - rewrite bool_decide_eq_false_2 by done. cbn.
    destruct (Int.eq slot (Int.repr 0)) eqn:Hs.
    + (* no slot *)
      apply Int.same_if_eq in Hs. subst slot. cbn. apply wp_ret.
      exists kb.(types_kstate_procs). rewrite kstate_set_procs_eta.
      destruct (pid_abs owner); done.
    + (* the PMP entry of the slot *)
      cbn. assert (Hs' : slot <> Int.zero) by (intros ->; done).
      destruct (pid_abs owner) as [p|] eqn:Hp; [|by apply id_abs_None in Hp].
      destruct (pmp_slot_abs slot) as [r|] eqn:Hr.
      2: { exfalso. unfold pmp_slot_abs in Hr. case_decide as Hn; [|done].
           destruct Hn as [Hn|Hn]; [|lia]. apply Hs'.
           pose proof (Int.unsigned_range slot).
           rewrite <- (Int.repr_unsigned slot). change Int.zero with (Int.repr 0). f_equal. lia. }
      destruct (pmp_slot_abs_index _ _ Hr) as [_ Hidx].
      pose proof (pmpreg_t2num_bound r).
      eapply wp_mono.
      { apply (Proc_pmp_clear_spec kb owner p Hw Hp (Hown p r eq_refl eq_refl)).
        rewrite Hidx. unfold PMP_CNT. lia. }
      intros kb' (procs' & -> & Hclear & Hw'). rewrite Hidx, num2pmpreg_t_pmpreg_t2num in Hclear.
      exists procs'. done.
Qed.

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

(** The abstract capability of a non-empty slot [v], given by its fields. A
notation, so that tactics see the record. *)
Notation mem_cap_of v := {| cowner := pid_abs v.(types_mem_t_owner); cfree := w2n v.(types_mem_t_cfree);
                                csize := w2n v.(types_mem_t_csize);
                                cdata := {| mbase := w2n v.(types_mem_t_base); msize := w2n v.(types_mem_t_size);
                                            mslot := pmp_slot_abs v.(types_mem_t_slot);
                                            mperm := perm_abs v.(types_mem_t_rwx) |} |} (only parsing).

(** ** The invariant of the memory table

A memory capability is within the address space, its slot is a PMP entry or
none, its permissions are three bits, and if it is owned and has an entry, its
owner is a process. *)
Definition mem_slot_wf (b : Types_mem_t) : Prop :=
  w2n b.(types_mem_t_base) + w2n b.(types_mem_t_size) <= MEM_ADDR_LIMIT /\
  Z.to_nat (Int.unsigned b.(types_mem_t_slot)) <= PMP_CNT /\
  Int.and b.(types_mem_t_rwx) (Int.repr 7) = b.(types_mem_t_rwx) /\
  (forall p r, pid_abs b.(types_mem_t_owner) = Some p -> pmp_slot_abs b.(types_mem_t_slot) = Some r ->
     p < PROC_CNT).

Notation mem_inv := (@ctable_inv Types_mem_t mem_t mem_repr Config_mem_table_size mem_slot_wf).

Lemma kinv_mem_inv kb : kinv kb -> mem_inv kb.(types_kstate_mem_table).
Proof.
  intros Hinv. split; [exact (kinv_mem_wf _ Hinv) | exact (repr_wf_mem _ (proj1 Hinv)) |].
  intros i b Hb _.
  destruct (Forall_lookup_1 _ _ _ _ (repr_wf_mem_cap _ (proj1 Hinv)) Hb) as (H1 & H2 & H3).
  split_and!; [done | done | done |]. exact (proj2 (kinv_mem_slots_wf _ Hinv i b Hb)).
Qed.

(** [Mem_valid_access] decides abstract authorization. When it succeeds, it
returns what is known of the slot: its abstraction, its owner, its bounds, and
the facts of [mem_slot_wf]. *)
Lemma Mem_valid_access_spec ks ob o i :
  mem_inv ks.(types_kstate_mem_table) ->
  pid_abs ob = Some o ->
  wp (Mem_valid_access ks ob i) (fun b =>
    if b then
      exists v, ks.(types_kstate_mem_table) !! w2n i = Some v /\
        mem_abs v = Some (mem_cap_of v) /\
        cap_owner_get (mem_table_abs ks.(types_kstate_mem_table)) o (w2n i) =
          Some (mem_cap_of v) /\
        pid_abs v.(types_mem_t_owner) = Some o /\
        v.(types_mem_t_cfree) <> Int64.zero /\
        w2n i + w2n v.(types_mem_t_csize) <= length ks.(types_kstate_mem_table) /\
        w2n v.(types_mem_t_cfree) <= w2n v.(types_mem_t_csize) /\
        length ks.(types_kstate_mem_table) = w2n Config_mem_table_size /\
        w2n v.(types_mem_t_base) + w2n v.(types_mem_t_size) <= MEM_ADDR_LIMIT /\
        Z.to_nat (Int.unsigned v.(types_mem_t_slot)) <= PMP_CNT /\
        Int.and v.(types_mem_t_rwx) (Int.repr 7) = v.(types_mem_t_rwx) /\
        (forall p r, pid_abs v.(types_mem_t_owner) = Some p -> pmp_slot_abs v.(types_mem_t_slot) = Some r ->
           p < PROC_CNT)
    else cap_owner_get (mem_table_abs ks.(types_kstate_mem_table)) o (w2n i) = None).
Proof.
  intros Hinv Hob. unfold Mem_valid_access.
  eapply wp_mono; [apply (@cap_read_spec _ _ mem_repr _ _ _ ob o i Hinv Hob)|].
  intros [|] H; [|exact H]. destruct H as (v & H). exists v. exact H.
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

(** [Mem_clear_slot] on the owner and slot of a capability [v] of a table with
[mem_slots_wf], e.g. the memory table of a state with [kinv]. The owner word
passed may be another word for the same process (the caller). *)
Lemma Mem_clear_slot_cap_spec kb t i v owner :
  procs_wf kb.(types_kstate_procs) ->
  mem_slots_wf t ->
  t !! i = Some v ->
  pid_abs owner = pid_abs v.(types_mem_t_owner) ->
  wp (Mem_clear_slot kb owner v.(types_mem_t_slot)) (fun kb' => exists procs',
    kb' = kb <| types_kstate_procs := procs' |> /\
    ptable_pmp_try_clear (pid_abs v.(types_mem_t_owner)) (pmp_slot_abs v.(types_mem_t_slot))
      (array_abs proc_abs kb.(types_kstate_procs)) = Some (array_abs proc_abs procs') /\
    procs_wf procs').
Proof.
  intros Hw Ht Hv Ho. destruct (Ht i v Hv) as [Hs Hp]. rewrite <- Ho.
  apply Mem_clear_slot_spec; [done | done |]. intros p r Hp' Hr. apply (Hp p r); [congruence | done].
Qed.

(** ** Checks of derive and PMP set

The implementation compares words, and guards against the wrap-around of the
end of a range ([cend >= base], [base <= top]); the specification compares
numbers. They agree because the range of a capability ends below
[MEM_ADDR_LIMIT] ([mem_cap_repr_wf]): a range whose end wraps does not fit in
it. *)

(** Arithmetic on the values of words, with the end of the range of the
capability [b] below [MEM_ADDR_LIMIT] ([Hlim]) and the possible wrap-around of
the sums [a + c] in the goal, an equivalence. *)
Ltac mem_range_arith Hlim :=
  let Hl := fresh "Hl" in
  assert (Hl : (Z.of_nat MEM_ADDR_LIMIT = 72057594037927936)%Z)
    by (unfold MEM_ADDR_LIMIT; rewrite Nat2Z.inj_pow; done);
  unfold w2n in *;
  apply Nat2Z.inj_le in Hlim; rewrite Nat2Z.inj_add, !Z2Nat.id, Hl in Hlim by apply Int64.unsigned_range;
  clear Hl;
  repeat match goal with
  | |- context[Int64.unsigned (Int64.add ?a ?c)] =>
    let H := fresh "Hadd" in
    destruct (unsigned_add_cases a c) as [[? H]|[? H]]; rewrite H; clear H
  end;
  repeat match goal with
  | |- context[Int64.unsigned ?w] =>
    lazymatch goal with
    | _ : (0 <= Int64.unsigned w < _)%Z |- _ => fail
    | _ => pose proof (Int64.unsigned_range w)
    end
  end;
  change Int64.max_unsigned with 18446744073709551615%Z in *;
  change Int64.modulus with 18446744073709551616%Z in *;
  split; intros; intuition lia.

(** The check of [Mem_derive], as the condition of [exec_mem_derive]. *)
Lemma Mem_derivable_abs b csz base size perm :
  w2n b.(types_mem_t_base) + w2n b.(types_mem_t_size) <= MEM_ADDR_LIMIT ->
  Int64.and perm (Int64.repr 7) = perm ->
  Int.and b.(types_mem_t_rwx) (Int.repr 7) = b.(types_mem_t_rwx) ->
  Mem_derivable b csz base size perm =
  bool_decide (0 < w2n csz /\ w2n csz < w2n b.(types_mem_t_cfree) /\ 0 < w2n size /\
               w2n b.(types_mem_t_base) <= w2n base /\
               w2n base + w2n size < w2n b.(types_mem_t_base) + w2n b.(types_mem_t_size) /\
               rwx_decode (int64_to_byte perm) ⊆ perm_abs b.(types_mem_t_rwx)).
Proof.
  intros Hlim Hp Hq. unfold Mem_derivable. rewrite perm_subset_abs by done.
  rewrite !cmpu_ge_nat, !cmpu_ne_eq, !eq_zero_nat, !ltu_nat.
  rewrite <- !bool_decide_not, <- !bool_decide_and. apply bool_decide_ext.
  generalize (rwx_decode (int64_to_byte perm) ⊆ perm_abs b.(types_mem_t_rwx)). intros P.
  clear Hp Hq. mem_range_arith Hlim.
Qed.

(** The permissions of a PMP configuration are its three low bits. *)
Lemma rwx_decode_and_7 (c : byte) : rwx_decode (c &₈ Byte.repr 7) = rwx_decode c.
Proof. unfold rwx_decode. rewrite !Byte.and_assoc. reflexivity. Qed.

Lemma pmpconf_unpack_nonzero raw : (pmpconf_unpack raw).(wpmp_conf) <> Byte.zero.
Proof.
  cbn. intros E. apply (f_equal (fun c => Byte.testbit c 3)) in E.
  rewrite Byte.bits_or, Byte.bits_zero in E by (change Byte.zwordsize with 8%Z; lia).
  done.
Qed.

(** How the specification decodes a configuration, as the implementation does. *)
Lemma pmp_decode_unpack raw :
  pmp_decode (pmpconf_unpack raw) =
  (rwx_decode (pmpconf_unpack raw).(wpmp_conf),
   w2n (Mem_napot_decode_base (Mem_pmpconf_addr raw)),
   w2n (Mem_napot_decode_size (Mem_pmpconf_addr raw))).
Proof. done. Qed.

(** The check of [Mem_pmp_set], as the condition of [exec_mem_pmp_set] on the
decoded configuration. *)
Lemma Mem_valid_pmpconf_abs b raw :
  w2n b.(types_mem_t_base) + w2n b.(types_mem_t_size) <= MEM_ADDR_LIMIT ->
  Int.and b.(types_mem_t_rwx) (Int.repr 7) = b.(types_mem_t_rwx) ->
  let c := pmpconf_unpack raw in
  let pperm := rwx_decode c.(wpmp_conf) in
  let pbase := w2n (Mem_napot_decode_base (Mem_pmpconf_addr raw)) in
  let psize := w2n (Mem_napot_decode_size (Mem_pmpconf_addr raw)) in
  Mem_valid_pmpconf b raw =
  bool_decide (c.(wpmp_conf) <> Byte.zero /\
               w2n b.(types_mem_t_base) <= pbase /\
               pbase + psize <= w2n b.(types_mem_t_base) + w2n b.(types_mem_t_size) /\
               pperm ⊆ perm_abs b.(types_mem_t_rwx) /\
               (PERM_WRITE ∈ pperm -> PERM_READ ∈ pperm) /\ (PERM_EXEC ∈ pperm -> PERM_READ ∈ pperm)).
Proof.
  intros Hlim Hq c pperm pbase psize. unfold Mem_valid_pmpconf.
  (* the permissions: the three low bits of the configuration byte *)
  assert (Hp : Int64.and (Int64.and (Mem_pmpconf_byte raw) (Int64.repr 7)) (Int64.repr 7) =
               Int64.and (Mem_pmpconf_byte raw) (Int64.repr 7))
    by (rewrite Int64.and_assoc; reflexivity).
  assert (Hperm : rwx_decode (int64_to_byte (Int64.and (Mem_pmpconf_byte raw) (Int64.repr 7))) = pperm).
  { rewrite int64_to_byte_and, int64_to_byte_repr, pmpconf_byte_abs by lia.
    apply rwx_decode_and_7. }
  rewrite perm_subset_abs, perm_valid_abs, Hperm by done.
  rewrite !cmpu_le_nat. rewrite <- !bool_decide_and. apply bool_decide_ext.
  pose proof (pmpconf_unpack_nonzero raw).
  generalize (pperm ⊆ perm_abs b.(types_mem_t_rwx)) (PERM_WRITE ∈ pperm -> PERM_READ ∈ pperm)
             (PERM_EXEC ∈ pperm -> PERM_READ ∈ pperm). intros P1 P2 P3.
  subst pbase psize. clear Hq Hp Hperm.
  mem_range_arith Hlim.
Qed.

(** ** Introspection *)

Lemma Mem_introspect_check_spec ks ob o i j :
  mem_wf ks.(types_kstate_mem_table) ->
  pid_abs ob = Some o ->
  wp (Mem_introspect_check ks ob i j) (fun e =>
    let t := ks.(types_kstate_mem_table) in
    match cap_owner_get (mem_table_abs t) o (w2n i) with
    | None => e = err_invalid_access
    | Some ci =>
        if decide (w2n i <= w2n j /\ w2n j < w2n i + ci.(csize))
        then e = err_success 0 /\ w2n j < length t
        else e = err_invalid_access
    end).
Proof.
  intros Hwf Hob. unfold Mem_introspect_check.
  apply (@cap_introspect_check_spec _ _ mem_repr Config_mem_table_size); [done|].
  unfold Mem_valid_access. by apply (@cap_valid_access_spec _ _ mem_repr).
Qed.

(** The packed entry [j], as [exec_mem_introspect] packs its abstraction (zero
for an empty slot): the header and the permissions, the base and the size. *)
Lemma Mem_introspect_raw_spec ks j v :
  ks.(types_kstate_mem_table) !! w2n j = Some v ->
  cap_repr_wf ks.(types_kstate_mem_table) -> mem_cap_repr_wf v ->
  wp (Mem_introspect_raw ks j) (fun raw =>
    raw = match mem_abs v with
          | None => Int64.zero
          | Some cj =>
              cap_header_pack (match cj.(cowner) with None => Int64.zero | Some w => nat_to_int64 (S w) end)
                (nat_to_int64 cj.(cfree)) (nat_to_int64 cj.(csize)) |₆₄
              (byte_to_int64 (rwx_encode cj.(cdata).(mperm)) <<₆₄ Int64.repr 48)
          end).
Proof.
  intros Hv Hrepr (_ & _ & Hrwx). unfold Mem_introspect_raw. wp_run. idx_norm. simplify_eq.
  destruct (decide (types_mem_t_cfree v = Int64.zero)) as [Hz|Hnz].
  - rewrite cap_abs_empty by done. rewrite (Forall_lookup_1 _ _ _ _ Hrepr Hv Hz). reflexivity.
  - pose proof (cap_abs_nonempty v Hnz) as Hc. rewrite Hc. cbn.
    f_equal; [exact (cap_header_abs v _ Hc)|]. by rewrite perm_encode_abs.
Qed.

Lemma Mem_introspect_base_spec ks j v :
  ks.(types_kstate_mem_table) !! w2n j = Some v ->
  cap_repr_wf ks.(types_kstate_mem_table) ->
  wp (Mem_introspect_base ks j) (fun w =>
    w = match mem_abs v with None => Int64.zero | Some cj => nat_to_int64 cj.(cdata).(mbase) end).
Proof.
  intros Hv Hrepr. unfold Mem_introspect_base. wp_run. idx_norm. simplify_eq.
  destruct (decide (types_mem_t_cfree v = Int64.zero)) as [Hz|Hnz].
  - rewrite cap_abs_empty by done. rewrite (Forall_lookup_1 _ _ _ _ Hrepr Hv Hz). reflexivity.
  - rewrite cap_abs_nonempty by done. cbn. by rewrite nat_to_int64_w2n.
Qed.

Lemma Mem_introspect_size_spec ks j v :
  ks.(types_kstate_mem_table) !! w2n j = Some v ->
  cap_repr_wf ks.(types_kstate_mem_table) ->
  wp (Mem_introspect_size ks j) (fun w =>
    w = match mem_abs v with None => Int64.zero | Some cj => nat_to_int64 cj.(cdata).(msize) end).
Proof.
  intros Hv Hrepr. unfold Mem_introspect_size. wp_run. idx_norm. simplify_eq.
  destruct (decide (types_mem_t_cfree v = Int64.zero)) as [Hz|Hnz].
  - rewrite cap_abs_empty by done. rewrite (Forall_lookup_1 _ _ _ _ Hrepr Hv Hz). reflexivity.
  - rewrite cap_abs_nonempty by done. cbn. by rewrite nat_to_int64_w2n.
Qed.

(** The specifications above are used by [wp_run] on calls of the helpers. *)
Elpi Barocq.spec "Mem_valid_access_spec".
Elpi Barocq.spec "Mem_clear_slot_cap_spec".
Elpi Barocq.spec "Mem_introspect_check_spec".
Elpi Barocq.spec "Mem_introspect_raw_spec".
Elpi Barocq.spec "Mem_introspect_base_spec".
Elpi Barocq.spec "Mem_introspect_size_spec".
