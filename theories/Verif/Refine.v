From stdpp Require Import prelude.
From compcert Require Import Integers.
From BarocqComp Require Import Intop.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util config cap kernel.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Import Wp WpTactics Abs CapAbs CapTactics MemAbs KernelAbs KernelInv.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Refinement of an operation

[refines m a]: the concrete computation [m] succeeds, the abstract operation
[a] succeeds as well, with the abstraction of the concrete result (state and
error code), the representation invariant is preserved, and the control fields
of the initial state [kb], which the abstraction forgets, are unchanged. Most
operations of the specification return a kernel state and an error code, the
partial ones in [option]. *)

Definition ctl_same (kb kb' : Types_kstate) : Prop :=
  kb'.(types_kstate_active_pid) = kb.(types_kstate_active_pid) /\
  kb'.(types_kstate_reload) = kb.(types_kstate_reload).

Definition refines (kb : Types_kstate) (m : option Types_kstate)
  (a : option (kernel_t * int64)) : Prop :=
  wp m (fun kb' => a = Some (kabs kb', kb'.(types_kstate_errcode)) /\ repr_wf kb' /\ ctl_same kb kb').

Lemma some_pair_eq {A B} (a a' : A) (b b' : B) : a = a' -> b = b' -> Some (a, b) = Some (a', b').
Proof. by intros -> ->. Qed.

(** ** The representation invariant in final states

The final state is the initial one updated at some fields. Updates of fields
that [repr_wf] does not read are dropped; an updated capability table must
keep its slots valid: each slot inserted is the zero record if empty, and
satisfies the kind-specific part of the invariant. *)

(** An inserted slot is the zero record if it is empty: either it is one
(all fields set to zero), or it is not empty (its free extent is non-zero). *)
Ltac repr_slot_zero :=
  let Hz := fresh "Hz" in
  intros Hz; cap_bounds; cap_fields;
  first [ repeat match goal with |- context[?v <| _ := _ |>] => is_var v; destruct v end;
          reflexivity
        | exfalso; match type of Hz with
                   | ?e = Int64.zero => assert (e <> Int64.zero) by word_nonzero; contradiction
                   end ].

(** A non-empty monitor capability inserted controls a process: the one of the
capability it was made from. *)
Ltac repr_mon_slot :=
  let Hnz := fresh "Hnz" in
  unfold mon_cap_repr_wf; intros Hnz; cap_bounds; cap_fields;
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
invariant is recorded), or new ones that the side condition solver bounds; a
slot set to none is zero. *)
Lemma slot_unsigned_repr_0 : Z.to_nat (Int.unsigned (Int.repr 0)) = 0.
Proof. done. Qed.

(** Record the invariant [mem_cap_repr_wf] of every memory capability looked
up in a state with [repr_wf], once. *)
Ltac mem_cap_facts :=
  repeat match goal with
  | Hr : repr_wf ?k, Hv : types_kstate_mem_table ?k !! _ = Some ?v |- _ =>
    lazymatch goal with
    | _ : Z.to_nat (Int.unsigned v.(types_mem_t_slot)) <= PMP_CNT |- _ => fail
    | _ => destruct (Forall_lookup_1 _ _ _ _ (repr_wf_mem_cap _ Hr) Hv) as (? & ? & ?)
    end
  end.

(* The lemmas are applied only to goals of their syntactic shape: [apply]
   on another bound, e.g. [_ <= MEM_ADDR_LIMIT], would unify [PMP_CNT] with
   [MEM_ADDR_LIMIT = 2 ^ 56] and compute the unary [nat], which never ends. *)
Ltac repr_mem_slot :=
  unfold mem_cap_repr_wf; cap_fields_goal;
  mem_cap_facts;
  split_and!;
  first [ assumption
        | lazymatch goal with
          | |- Z.to_nat (Int.unsigned (Int.repr 0)) <= _ => rewrite slot_unsigned_repr_0; lia
          | |- Z.to_nat (Int.unsigned (U32.of_u64 _)) <= _ => apply slot_of_u64_bound; assumption
          | |- Int.and (U32.of_u64 _) _ = _ => apply int_and_7_of_u64; assumption
          end
        | wp_side ].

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
                 | barocq_simpl "records" goal; reflexivity
                 | barocq_simpl "records" goal; reflexivity
                 | barocq_simpl "records" goal; first [reflexivity | apply length_insert]
                 | ] ];
  (* the initial state, or one that a specification says keeps the invariant,
     from a state reached the same way *)
  first [ assumption
        | match goal with H : repr_wf _ -> repr_wf _ |- _ => apply H; clear H; repr_finish end ].

(** ** Final states

The abstract result is [Some] state and error code, which equal the
abstraction of the concrete ones ([kabs_eq], [err_eq]), the invariant is
preserved ([repr_finish]), and the final state is the initial one updated at
other fields than the control fields. *)
Ltac ctl_finish := split; reflexivity.

Ltac ks_finish :=
  lazymatch goal with
  | |- Some _ = Some _ /\ repr_wf _ /\ ctl_same _ _ =>
    split; [apply some_pair_eq; [kabs_eq | err_eq] | split; [repr_finish | ctl_finish]]
  end.

(** ** Stepping both sides

[refine_run] puts the abstract side of the goal in the normal form of the
abstraction ("abs"), in which the specifications of the helpers are stated,
once: it only mentions the abstraction of the initial state. It then runs the
concrete side with [wp_run_sync], which after each step rewrites the abstract
side with the results the step established ([abs_rw]), and takes the tests
decided by a hypothesis or by the size of a process table ([procs_wf]). *)
Ltac abs_sync_step :=
  abs_fields;
  abs_rw;
  repeat match goal with
  | Hw : procs_wf ?t |- context[length (array_abs proc_abs ?t)] => rewrite array_abs_length, (proj1 Hw)
  | H : ?P |- context[decide ?P] => rewrite (decide_True (P:=P)) by exact H
  end;
  cbn [negb]; cbv iota.

Ltac wp_sync_hook ::= abs_sync_step.

Ltac refine_run := barocq_simpl "abs" goal; wp_run_sync.

(** ** Facts from the invariant

[kinv_facts Hinv] records what the operation proofs use of [kinv kb]: the
invariant of each capability table, the representation invariant, and its part
about the process table. *)
Ltac kinv_facts Hinv :=
  pose proof (kinv_mon_wf _ Hinv) as ?Hmon_wf;
  pose proof (kinv_tsl_wf _ Hinv) as ?Htsl_wf;
  pose proof (kinv_mem_wf _ Hinv) as ?Hmem_wf;
  pose proof (proj1 Hinv) as ?Hrepr;
  pose proof (repr_wf_procs_wf _ (proj1 Hinv)) as ?Hprocs.
