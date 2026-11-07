From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util cap kernel.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Import Wp WpTactics Abs CapAbs CapTactics KernelAbs KernelInv.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Refinement of an operation

[refines m a]: the concrete computation [m] succeeds, the abstract operation
[a] succeeds as well, with the abstraction of the concrete result (state and
error code), and the representation invariant is preserved. Most operations
of the specification return a kernel state and an error code, the partial
ones in [option]. *)

Definition refines (m : option Types_kstate) (a : option (kernel_t * int64)) : Prop :=
  wp m (fun kb' => a = Some (kabs kb', kb'.(types_kstate_errcode)) /\ repr_wf kb').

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

Ltac repr_table slot :=
  try unfold cap_repr_wf;
  repeat (apply Forall_insert; [| slot]);
  repr_initial_table.

Ltac repr_finish :=
  repeat first [ apply repr_wf_set_errcode | apply repr_wf_set_active_pid
               | apply repr_wf_set_reload | apply repr_wf_set_sched_timeout
               | apply repr_wf_set_sched
               | apply repr_wf_set_mon_table; [repr_table repr_slot_zero | repr_table repr_mon_slot |]
               | apply repr_wf_set_tsl_table; [repr_table repr_slot_zero |]
               | eapply repr_wf_set_proc_same_pmp;
                 [ eassumption
                 | barocq_simpl "records" goal; reflexivity
                 | barocq_simpl "records" goal; reflexivity | ] ];
  assumption.

(** ** Final states

The abstract result is [Some] state and error code, which equal the
abstraction of the concrete ones ([kabs_eq], [err_eq]), and the invariant is
preserved ([repr_finish]). *)
Ltac ks_finish :=
  lazymatch goal with
  | |- Some _ = Some _ /\ repr_wf _ =>
    split; [apply some_pair_eq; [kabs_eq | err_eq] | repr_finish]
  end.

(** ** Facts from the invariant

[kinv_facts Hinv] records what the operation proofs use of [kinv kb]: the
invariant of each capability table and the representation invariant. *)
Ltac kinv_facts Hinv :=
  pose proof (kinv_mon_wf _ Hinv) as ?Hmon_wf;
  pose proof (kinv_tsl_wf _ Hinv) as ?Htsl_wf;
  pose proof (kinv_mem_wf _ Hinv) as ?Hmem_wf;
  pose proof (proj1 Hinv) as ?Hrepr.
