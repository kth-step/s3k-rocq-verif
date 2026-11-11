From stdpp Require Import prelude.
From compcert Require Import Integers.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util config cap kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Import Wp Arith WpTactics Abs CapAbs CapTactics CapSpec KernelAbs KernelInv.

Import IntopNotations.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Specifications of the time slice helpers *)

(** ** Time slices of an invariant state

A non-empty time slice capability is on a hart of the platform, and its slots
are within the schedule. *)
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

(** Record these facts for every non-empty time slice looked up. *)
Ltac tsl_slot_facts Hinv :=
  repeat match goal with
  | Hv : types_kstate_tsl_table _ !! _ = Some ?v, Hne : ?f ?v <> Int64.zero |- _ =>
    lazymatch goal with
    | _ : w2n (types_tsl_t_hart v) < _ |- _ => fail
    | _ => destruct (tsl_slot _ _ _ Hinv Hv Hne) as (? & ? & ? & ?)
    end
  end.

(** The abstract capability of a non-empty slot [v], given by its fields. A
notation, so that tactics see the record. *)
Notation tsl_cap_of v := {| cowner := pid_abs v.(types_tsl_t_owner); cfree := w2n v.(types_tsl_t_cfree);
                                csize := w2n v.(types_tsl_t_csize);
                                cdata := {| thart := w2n v.(types_tsl_t_hart); tbase := w2n v.(types_tsl_t_base);
                                            tsize := w2n v.(types_tsl_t_size);
                                            tfree := w2n v.(types_tsl_t_free) |} |} (only parsing).

(** ** The invariant of the time slice table *)
Definition tsl_slot_wf (b : Types_tsl_t) : Prop :=
  0 < w2n b.(types_tsl_t_size) /\ w2n b.(types_tsl_t_free) <= w2n b.(types_tsl_t_size) /\
  w2n b.(types_tsl_t_base) + w2n b.(types_tsl_t_size) <= w2n Config_max_time_slot /\
  w2n b.(types_tsl_t_hart) < w2n Platform_num_harts.

Notation tsl_inv := (@ctable_inv Types_tsl_t tsl_t tsl_repr Config_tsl_table_size tsl_slot_wf).

Lemma kinv_tsl_inv kb : kinv kb -> tsl_inv kb.(types_kstate_tsl_table).
Proof.
  intros Hinv. split; [exact (kinv_tsl_wf _ Hinv) | exact (repr_wf_tsl _ (proj1 Hinv)) |].
  intros i b Hb Hne. exact (tsl_slot _ _ _ Hinv Hb Hne).
Qed.

(** [Tsl_valid_access] decides abstract authorization. When it succeeds, it
returns what is known of the slot: its abstraction, its owner, its bounds, and
its hart and slots. *)
Lemma Tsl_valid_access_spec ks ob o i :
  tsl_inv ks.(types_kstate_tsl_table) ->
  pid_abs ob = Some o ->
  wp (Tsl_valid_access ks ob i) (fun b =>
    if b then
      exists v, ks.(types_kstate_tsl_table) !! w2n i = Some v /\
        tsl_abs v = Some (tsl_cap_of v) /\
        cap_owner_get (tsl_table_abs ks.(types_kstate_tsl_table)) o (w2n i) =
          Some (tsl_cap_of v) /\
        pid_abs v.(types_tsl_t_owner) = Some o /\
        v.(types_tsl_t_cfree) <> Int64.zero /\
        w2n i + w2n v.(types_tsl_t_csize) <= length ks.(types_kstate_tsl_table) /\
        w2n v.(types_tsl_t_cfree) <= w2n v.(types_tsl_t_csize) /\
        length ks.(types_kstate_tsl_table) = w2n Config_tsl_table_size /\
        0 < w2n v.(types_tsl_t_size) /\ w2n v.(types_tsl_t_free) <= w2n v.(types_tsl_t_size) /\
        w2n v.(types_tsl_t_base) + w2n v.(types_tsl_t_size) <= w2n Config_max_time_slot /\
        w2n v.(types_tsl_t_hart) < w2n Platform_num_harts
    else cap_owner_get (tsl_table_abs ks.(types_kstate_tsl_table)) o (w2n i) = None).
Proof.
  intros Hinv Hob. unfold Tsl_valid_access.
  eapply wp_mono; [apply (@cap_read_spec _ _ tsl_repr _ _ _ ob o i Hinv Hob)|].
  intros [|] H; [|exact H]. destruct H as (v & H). exists v. exact H.
Qed.

(** The check of [Tsl_derive], as the condition of [exec_tsl_derive]. *)
Lemma Tsl_not_derivable_abs b csz sz :
  Tsl_not_derivable b csz sz =
  bool_decide (w2n csz = 0 \/ w2n b.(types_tsl_t_cfree) <= w2n csz \/ w2n sz = 0 \/
               w2n b.(types_tsl_t_free) < w2n sz).
Proof.
  unfold Tsl_not_derivable. rewrite cmpu_le_nat, cmpu_gt_nat, !eq_zero_nat.
  rewrite <- !bool_decide_or. apply bool_decide_ext. lia.
Qed.

(** Side conditions read the check as its condition. *)
#[export] Hint Rewrite Tsl_not_derivable_abs : wp_norm.

(** ** Introspection *)

Lemma Tsl_introspect_check_spec ks ob o i j :
  tsl_wf ks.(types_kstate_tsl_table) ->
  pid_abs ob = Some o ->
  wp (Tsl_introspect_check ks ob i j) (fun e =>
    let t := ks.(types_kstate_tsl_table) in
    match cap_owner_get (tsl_table_abs t) o (w2n i) with
    | None => e = err_invalid_access
    | Some ci =>
        if decide (w2n i <= w2n j /\ w2n j < w2n i + ci.(csize))
        then e = err_success 0 /\ w2n j < length t
        else e = err_invalid_access
    end).
Proof.
  intros Hwf Hob. unfold Tsl_introspect_check.
  apply (@cap_introspect_check_spec _ _ tsl_repr Config_tsl_table_size); [done|].
  unfold Tsl_valid_access. by apply (@cap_valid_access_spec _ _ tsl_repr).
Qed.

(** The packed entry [j], as [exec_tsl_introspect] packs its abstraction (zero
for an empty slot): the header and the hart, and the slots. *)
Lemma Tsl_introspect_raw0_spec ks j v :
  ks.(types_kstate_tsl_table) !! w2n j = Some v ->
  cap_repr_wf ks.(types_kstate_tsl_table) ->
  wp (Tsl_introspect_raw0 ks j) (fun raw =>
    raw = match tsl_abs v with
          | None => Int64.zero
          | Some cj =>
              cap_header_pack (match cj.(cowner) with None => Int64.zero | Some w => nat_to_int64 (S w) end)
                (nat_to_int64 cj.(cfree)) (nat_to_int64 cj.(csize)) |₆₄
              (nat_to_int64 cj.(cdata).(thart) <<₆₄ Int64.repr 48)
          end).
Proof.
  intros Hv Hrepr. unfold Tsl_introspect_raw0. wp_run. idx_norm. simplify_eq.
  destruct (decide (types_tsl_t_cfree v = Int64.zero)) as [Hz|Hnz].
  - rewrite cap_abs_empty by done. rewrite (Forall_lookup_1 _ _ _ _ Hrepr Hv Hz). reflexivity.
  - pose proof (cap_abs_nonempty v Hnz) as Hc. rewrite Hc. cbn.
    f_equal; [exact (cap_header_abs v _ Hc)|]. by rewrite nat_to_int64_w2n.
Qed.

Lemma Tsl_introspect_raw1_spec ks j v :
  ks.(types_kstate_tsl_table) !! w2n j = Some v ->
  cap_repr_wf ks.(types_kstate_tsl_table) ->
  wp (Tsl_introspect_raw1 ks j) (fun raw =>
    raw = match tsl_abs v with
          | None => Int64.zero
          | Some cj =>
              nat_to_int64 cj.(cdata).(tbase) |₆₄ (nat_to_int64 cj.(cdata).(tfree) <<₆₄ Int64.repr 16) |₆₄
              (nat_to_int64 cj.(cdata).(tsize) <<₆₄ Int64.repr 32)
          end).
Proof.
  intros Hv Hrepr. unfold Tsl_introspect_raw1. wp_run. idx_norm. simplify_eq.
  destruct (decide (types_tsl_t_cfree v = Int64.zero)) as [Hz|Hnz].
  - rewrite cap_abs_empty by done. rewrite (Forall_lookup_1 _ _ _ _ Hrepr Hv Hz). reflexivity.
  - rewrite cap_abs_nonempty by done. cbn. by rewrite !nat_to_int64_w2n.
Qed.

(** The specifications above are used by [wp_run] on calls of the helpers. *)
Elpi Barocq.spec "Tsl_valid_access_spec".
Elpi Barocq.spec "Tsl_introspect_check_spec".
Elpi Barocq.spec "Tsl_introspect_raw0_spec".
Elpi Barocq.spec "Tsl_introspect_raw1_spec".
