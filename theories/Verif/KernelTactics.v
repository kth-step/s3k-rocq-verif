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
  change int64_to_nat with (w2n (W:=int64)).

(* Simplify the generic capability projection for hypothesis entering contex *)
Ltac wp_hyp_hook H ::=
  simpl cr_owner in H; simpl cr_free in H; simpl cr_size in H; simpl cr_data in H.

(** ** The abstraction of final states *)

Ltac abs_decide_hook ::= wp_bound.

(** Fields of updated records, then the values of abstractions of words. *)
Tactic Notation "field_norm" := record_simpl; autorewrite with values.

Tactic Notation "field_norm" "in" "*" := record_simpl in *; autorewrite with values in *.

(** Error codes: equal by computation, or a success code carrying a natural
number equal to the value of the concrete word. *)
Ltac err_eq :=
  rewrite ?I64_of_u64_id; cbn; field_norm;
  first [ reflexivity
        | unfold err_success, nat_to_int64; apply repr_of_unsigned; wp_bound ].

Ltac kabs_norm :=
  repeat progress (cbn; field_norm;
                   abs_simpl;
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

Ltac repr_slot_zero :=
  let Hz := fresh "Hz" in
  intros Hz; cbn in Hz |- *; field_norm in *;
  first [ reflexivity | exfalso; word_lia ].

Ltac repr_mon_slot :=
  unfold mon_cap_repr_wf; cbn; first [ done | eauto using repr_wf_mon_pid ].

Ltac repr_mem_slot :=
  unfold mem_cap_repr_wf; cbn; field_norm;
  split_and!; first [ assumption | apply int_and_7_of_u64; assumption | wp_bound ].

Create HintDb repr_wf.

(* The initial state and its tables. *)
Hint Resolve repr_wf_mon repr_wf_tsl repr_wf_mem repr_wf_mon_cap repr_wf_mem_cap : repr_wf.

(* Updates of the state. *)
Hint Resolve repr_wf_set_errcode repr_wf_set_active_pid repr_wf_set_reload
  repr_wf_set_sched_timeout repr_wf_set_sched repr_wf_set_procs repr_wf_set_mon_table
  repr_wf_set_tsl_table repr_wf_set_mem_table repr_wf_set_proc_same_pmp : repr_wf.

(* Slots inserted in a capability table. *)
Hint Extern 1 (cap_repr_wf (<[_ := _]> _)) =>
  apply cap_repr_wf_insert; [| solve [repr_slot_zero]] : repr_wf.
Hint Extern 1 (Forall mon_cap_repr_wf (<[_ := _]> _)) =>
  apply Forall_insert; [| solve [repr_mon_slot]] : repr_wf.
Hint Extern 1 (Forall mem_cap_repr_wf (<[_ := _]> _)) =>
  apply Forall_insert; [| solve [repr_mem_slot]] : repr_wf.

(* Side conditions of [repr_wf_set_proc_same_pmp]. *)
Hint Extern 1 (types_proc_t_pmp _ = types_proc_t_pmp _) =>
  record_simpl; reflexivity : repr_wf.
Hint Extern 1 (length (types_proc_t_regs _) = length (types_proc_t_regs _)) =>
  record_simpl; first [reflexivity | unfold_defs; apply length_insert] : repr_wf.

Ltac repr_finish := solve [eauto 20 with repr_wf nocore].

(** ** Final states

[ks_settle] reduces the abstract side of the leaves of [ks_run] to the
abstract result. *)
Ltac ks_settle :=
  cbn; field_norm in *; idx_norm;
  abs_simpl;
  wp_post_rw; cbn; abs_simpl; cbn;
  repeat progress (autorewrite with abs wp_norm; wp_post_rw; abs_decide; cbn);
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
  wp_run_with ltac:(fun _ => abs_simpl) ltac:(fun _ => ks_sync).

(** ** Facts from the invariant *)
Ltac kinv_facts Hinv :=
  pose proof (proj1 Hinv) as ?Hrepr;
  pose proof (repr_wf_procs_wf _ (proj1 Hinv)) as ?Hprocs.
