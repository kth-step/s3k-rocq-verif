From stdpp Require Import prelude.
From compcert Require Import Integers.
From BarocqComp Require Import Intop.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util config cap proc sched kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word WordZify Wp WpTactics Abs AbsTactics.
From S3K.Verif Require Import Common CapAbs CapInv CapTactics MemAbs KernelAbs KernelInv.

Local Open Scope nat_scope.

(** * Tactics for the kernel state *)

(** ** Side conditions

The S3K configuration of the bounds of [wp_run] and [wp_apply] ([wp_bound]). *)

(** The length of the process table, from its invariant: the bound of the
first read of a process, before any process is looked up. *)
Ltac proc_table_facts :=
  repeat match goal with
  | Hw : procs_wf ?t |- _ =>
    lazymatch goal with
    | _ : length t = PROC_CNT |- _ => fail
    | _ => pose proof (proj1 Hw)
    end
  end.

(** The length of the schedule, from its shape: the bound of the first read of
a row. *)
Ltac sched_table_facts :=
  repeat match goal with
  | Hs : sched_shape ?s |- _ =>
    lazymatch goal with
    | _ : length s = w2n Platform_num_harts |- _ => fail
    | _ => pose proof (proj1 Hs)
    end
  end.

Ltac wp_bound_hook ::=
  cap_table_facts; proc_table_facts; sched_table_facts; cbn; record_simpl;
  change int64_to_nat with w2n.

(** Address preconditions that are not bounds. *)
Ltac wp_pre_hook ::=
  lazymatch goal with
  | |- id_abs _ = Some _ => eapply id_abs_nonzero; wp_bound
  end.

(* Simplify the generic capability projection for hypothesis entering contex *)
Ltac wp_hyp_hook H ::=
  simpl cr_owner in H; simpl cr_free in H; simpl cr_size in H; simpl cr_data in H.

(** ** The abstraction of final states *)

Ltac abs_decide_hook ::= wp_bound.

(** Fields of updated records, then the values of abstractions of words. *)
Tactic Notation "field_norm" := record_simpl; barocq_simpl "values".

Tactic Notation "field_norm" "in" "*" := record_simpl in *; barocq_simpl "values" in *.

(** Error codes: equal by computation, or a success code carrying a natural
number equal to the value of the concrete word. *)
Ltac err_eq :=
  rewrite ?I64_of_u64_id; cbn; field_norm;
  first [ reflexivity
        | unfold err_success, nat_to_int64; apply repr_of_unsigned; wp_bound ].

Ltac kabs_norm :=
  repeat progress (cbn; field_norm;
                   barocq_simpl "abs"; barocq_esimpl "cond";
                   autorewrite with wp_norm;
                   wp_post_rw).

Ltac kabs_eq := apply kernel_t_ext; kabs_norm; reflexivity.

(** ** Process records *)

(** Where the concrete process [pr] is known ([Hpr : procs !! p = Some pr]),
replace the abstract process that a specification returned, and the lookup
in the goal, by [proc_abs pr]. *)
Ltac proc_known Hpr :=
  try rewrite (ptable_get_abs _ _ _ Hpr);
  repeat match goal with
  | H : ptable_get _ (array_abs proc_abs _) = Some ?y |- _ =>
    is_var y; rewrite (ptable_get_abs _ _ _ Hpr) in H; injection H as <-
  end.

(** ** The representation invariant in final states

The final state is the initial one updated at some fields. Updates of fields
that [repr_wf] does not read are dropped; an updated capability table must
keep its slots valid: each slot inserted is the zero record if empty, and
satisfies the kind-specific part of the invariant. *)

(** An inserted slot is the zero record if it is empty: either it is one
(all fields set to zero), or it is not empty (its free extent is non-zero). *)
Ltac repr_slot_zero :=
  let Hz := fresh "Hz" in
  intros Hz; cap_bounds; cbn in *; field_norm in *;
  first [ repeat match goal with |- context[?v <| _ := _ |>] => is_var v; destruct v end;
          reflexivity
        | exfalso; match type of Hz with
                   | ?e = Int64.zero => assert (e <> Int64.zero) by word_lia; contradiction
                   end ].

(** A non-empty monitor capability inserted controls a process: the one of the
capability it was made from. *)
Ltac repr_mon_slot :=
  let Hnz := fresh "Hnz" in
  unfold mon_cap_repr_wf; intros Hnz; cap_bounds; cbn in *; field_norm in *;
  first [ exfalso; apply Hnz; reflexivity
        | eapply repr_wf_mon_pid; eassumption ].

(** The slots of the initial table are valid. *)
Ltac repr_initial_table :=
  match goal with
  | H : repr_wf ?k |- _ =>
    first [ exact (repr_wf_mon _ H) | exact (repr_wf_tsl _ H) | exact (repr_wf_mem _ H)
          | exact (repr_wf_mon_cap _ H) | exact (repr_wf_mem_cap _ H) ]
  end.

(** A memory capability inserted has the fields of one looked up (whose
invariant its read returned), or new ones that the side condition solver
bounds; a slot set to none is zero. *)
Ltac repr_mem_slot :=
  unfold mem_cap_repr_wf; cbn; field_norm;
  split_and!;
  first [ assumption
        | lazymatch goal with
          | |- Z.to_nat (Int.unsigned (Int.repr 0)) <= _ => rewrite slot_unsigned_repr_0; lia
          | |- Z.to_nat (Int.unsigned (U32.of_u64 _)) <= _ => apply slot_of_u64_bound; assumption
          | |- Int.and (U32.of_u64 _) _ = _ => apply int_and_7_of_u64; assumption
          end
        | wp_bound ].

Ltac repr_table slot :=
  try unfold cap_repr_wf;
  repeat (apply Forall_insert; [| slot]);
  repr_initial_table.

Ltac repr_finish :=
  repeat first [ apply repr_wf_set_errcode | apply repr_wf_set_active_pid
               | apply repr_wf_set_reload | apply repr_wf_set_sched_timeout
               | apply repr_wf_set_sched
               | apply repr_wf_set_procs; [assumption |]
               | apply repr_wf_set_mon_table; [repr_table repr_slot_zero | repr_table repr_mon_slot |]
               | apply repr_wf_set_tsl_table; [repr_table repr_slot_zero |]
               | apply repr_wf_set_mem_table; [repr_table repr_slot_zero | repr_table repr_mem_slot |]
               | eapply repr_wf_set_proc_same_pmp;
                 [ eassumption
                 | record_simpl; reflexivity
                 | record_simpl; first [reflexivity | unfold_defs; apply length_insert]
                 | ] ];
  (* the initial state, or one that a specification says keeps the invariant,
     from a state reached the same way *)
  first [ assumption
        | match goal with H : repr_wf _ -> repr_wf _ |- _ => apply H; clear H; repr_finish end ].

(** ** Final states

[ks_settle] reduces the abstract side of the leaves of [ks_run] to the
abstract result. *)
Ltac ks_settle :=
  cbn; field_norm in *; idx_norm;
  barocq_simpl "abs";
  wp_post_rw; cbn; barocq_simpl "abs"; cbn;
  repeat progress (barocq_esimpl "cond"; wp_post_rw; abs_decide; cbn);
  rewrite <- ?Nat.add_sub_assoc by wp_bound.

Local Lemma some_pair_eq {A B} (a a' : A) (b b' : B) : a = a' -> b = b' -> Some (a, b) = Some (a', b').
Proof. by intros -> ->. Qed.

Ltac ks_finish :=
  ks_settle;
  lazymatch goal with
  | |- Some _ = Some _ /\ repr_wf _  =>
    split; [apply some_pair_eq; [kabs_eq | err_eq] | repr_finish ]
  end.

(** ** Stepping both sides *)
Ltac ks_sync :=
  cbn;
  wp_post_rw;
  repeat match goal with
  | Hw : procs_wf ?t |- context[length (array_abs proc_abs ?t)] => rewrite array_abs_length, (proj1 Hw)
  | H : ?P |- context[decide ?P] => rewrite (decide_True (P:=P)) by exact H
  end;
  cbn [negb]; cbv iota.

Ltac ks_run :=
  wp_run_with ltac:(fun _ => barocq_simpl "abs") ltac:(fun _ => ks_sync).

(** ** Facts from the invariant *)
Ltac kinv_facts Hinv :=
  pose proof (proj1 Hinv) as ?Hrepr;
  pose proof (repr_wf_procs_wf _ (proj1 Hinv)) as ?Hprocs.
