From stdpp Require Import prelude.
From compcert Require Import Integers.
From BarocqComp Require Import Intop.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util config cap proc sched kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word WordZify Wp WpTactics Abs AbsTactics.
From S3K.Verif Require Import AbsTactics CapAbs CapTactics MemAbs KernelAbs KernelInv.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Tactics for the kernel state

The S3K configuration of the side conditions of [wp_run]; equality of abstract
states and error codes; finishing the specification of an operation
([cap_op_spec], in [CapSpec]): the abstract result, the representation
invariant and the control fields of the final state; and [ks_run], which steps
both sides of a refinement together. *)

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

(** Bounds mention header projections and the specification's [int64_to_nat]
(read as [w2n]), which [word_lia] would read as atoms, and need the lengths of
the tables ([cap_table_facts], [proc_table_facts], [sched_table_facts]); the facts of their elements
come with their lookups ([Barocq.lookup]). The values of
constants and configuration parameters are Zify instances ([S3KGen], [Config]).
Set once, here: extend it by recording lemmas in [barocq.db] (e.g. with
[Barocq.rewrite]), not by redefining it, so that independent abstraction files
compose. *)
Ltac wp_bound_hook ::=
  cap_table_facts; proc_table_facts; sched_table_facts; cr_unfold_goal; barocq_simpl "records" goal;
  change int64_to_nat with w2n.

(** Preconditions that are not bounds: a process identifier given by a word
not known to be zero, e.g. the owner of a capability passed on to a helper of
[Proc] ([id_abs_nonzero]), the process being the word minus one. *)
Ltac wp_pre_hook ::=
  lazymatch goal with
  | |- id_abs _ = Some _ => eapply id_abs_nonzero; wp_bound
  end.

(** Facts entering the context: their header projections and [int64_to_nat].
Not the configuration parameters: specifications state their preconditions with
them, which side conditions only read as the implementation's constants. *)
Ltac wp_hyp_hook H ::=
  simpl cr_owner in H; simpl cr_free in H; simpl cr_size in H; simpl cr_data in H;
  change int64_to_nat with w2n in H.

(** ** The abstraction of final states *)

(** Error codes: equal by computation, or a success code carrying a natural
number equal to the value of the concrete word. *)
Ltac err_eq :=
  rewrite ?I64_of_u64_id; cr_unfold_goal; field_norm_goal;
  first [ reflexivity
        | unfold err_success, nat_to_int64; apply repr_of_unsigned; wp_bound ].

Ltac kabs_norm :=
  repeat progress (cr_unfold_goal; field_norm_goal;
                   barocq_simpl "abs" goal; barocq_simpl "cond" erewrite;
                   autorewrite with wp_norm;
                   abs_ids; abs_results).

Ltac kabs_eq := apply kernel_t_ext; kabs_norm; reflexivity.

(** Smoke tests: a process, a schedule entry, and two fields updated in
different orders on the two sides, with an output field ([errcode]) that is
not abstracted. *)
Goal forall kb i p st,
  kabs kb <| kptable := ptable_set i (proc_abs p <| pstate := st |>) (kptable (kabs kb)) |> =
  kabs (kb <| types_kstate_procs := <[i := p <| types_proc_t_state := st |>]> kb.(types_kstate_procs) |>).
Proof. intros. kabs_eq. Qed.

Goal forall kb h hs i f pid len,
  kb.(types_kstate_sched) !! h = Some hs ->
  kabs kb <| ksched := sched_set (ksched (kabs kb)) (h, i, id_abs pid, w2n len) |> =
  kabs (kb <| types_kstate_sched :=
    <[h := <[i := f <| types_frame_t_pid := pid |> <| types_frame_t_length := len |>]> hs]>
      kb.(types_kstate_sched) |>).
Proof. intros. kabs_eq. Qed.

Goal forall kb i p st h hs j f pid len,
  kb.(types_kstate_sched) !! h = Some hs ->
  kabs kb <| kptable := ptable_set i (proc_abs p <| pstate := st |>) (kptable (kabs kb)) |>
          <| ksched := sched_set (ksched (kabs kb)) (h, j, id_abs pid, w2n len) |> =
  kabs (kb <| types_kstate_sched :=
    <[h := <[j := f <| types_frame_t_pid := pid |> <| types_frame_t_length := len |>]> hs]>
      kb.(types_kstate_sched) |>
           <| types_kstate_procs := <[i := p <| types_proc_t_state := st |>]> kb.(types_kstate_procs) |>
           <| types_kstate_errcode := Int64.zero |>).
Proof. intros. kabs_eq. Qed.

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
  intros Hz; cap_bounds; cr_unfold; field_norm;
  first [ repeat match goal with |- context[?v <| _ := _ |>] => is_var v; destruct v end;
          reflexivity
        | exfalso; match type of Hz with
                   | ?e = Int64.zero => assert (e <> Int64.zero) by word_lia; contradiction
                   end ].

(** A non-empty monitor capability inserted controls a process: the one of the
capability it was made from. *)
Ltac repr_mon_slot :=
  let Hnz := fresh "Hnz" in
  unfold mon_cap_repr_wf; intros Hnz; cap_bounds; cr_unfold; field_norm;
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
(* The lemmas are applied only to goals of their syntactic shape: [apply]
   on another bound, e.g. [_ <= MEM_ADDR_LIMIT], would unify [PMP_CNT] with
   [MEM_ADDR_LIMIT = 2 ^ 56] and compute the unary [nat], which never ends. *)
Ltac repr_mem_slot :=
  unfold mem_cap_repr_wf; cr_unfold_goal; field_norm_goal;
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
                 | barocq_simpl "records" goal; reflexivity
                 | barocq_simpl "records" goal; first [reflexivity | unfold_defs; apply length_insert]
                 | ] ];
  (* the initial state, or one that a specification says keeps the invariant,
     from a state reached the same way *)
  first [ assumption
        | match goal with H : repr_wf _ -> repr_wf _ |- _ => apply H; clear H; repr_finish end ].

(** ** Final states

[ks_settle] reduces the abstract side of the leaves of [ks_run] to the
abstract result. It puts it in the normal form of the abstraction ("abs",
[cap_get] and the size of abstracted tables), rewrites it with what the run
established ([abs_rw]), and then, until the goal no longer changes, decodes
the abstractions that the specification branches on where the context decides
them ("cond", e.g. the PMP slots and empty slots; [abs_id_cases] for
identifiers), rewrites with the results of the run, and takes the decisions
([abs_decide]). A child carved from the end of a free extent has its base as
[a + (b - c)], the form of the specification. *)
Ltac ks_settle :=
  cr_unfold; field_norm; idx_norm;
  barocq_simpl "abs" goal; rewrite ?cap_get_abs, ?cap_table_abs_size;
  abs_rw; rewrite ?fmap_Some_eq; cbn [fst snd cowner cfree csize cdata];
  barocq_simpl "abs" goal; cap_fields;
  repeat progress (barocq_simpl "cond" erewrite; abs_id_cases; abs_rw; abs_decide; cap_fields);
  rewrite <- ?Nat.add_sub_assoc by wp_bound.

(** [ks_finish] closes a leaf of [ks_run]. It first reduces its abstract side
to the abstract result ([ks_settle]). The abstract result is [Some] state and
error code, which equal the
abstraction of the concrete ones ([kabs_eq], [err_eq]), the invariant is
preserved ([repr_finish]), and the final state is the initial one updated at
other fields than the control fields. *)
Ltac ctl_finish := split; reflexivity.

Ltac ks_finish :=
  ks_settle;
  lazymatch goal with
  | |- Some _ = Some _ /\ repr_wf _ /\ ctl_same _ _ =>
    split; [apply some_pair_eq; [kabs_eq | err_eq] | split; [repr_finish | ctl_finish]]
  end.

(** ** Stepping both sides

[ks_run] is [wp_run] stepping both sides of a refinement together. It first puts
the abstract side of the goal in the normal form of the abstraction ("abs"), in
which the specifications of the helpers are stated, once: it only mentions the
abstraction of the initial state. It then runs the concrete side, and after
each step rewrites the abstract side with the results the step established
([abs_rw]), and takes the tests decided by a hypothesis or by the size of a
process table ([procs_wf]). On a goal without an abstract side, it is
[wp_run]. *)
Ltac ks_sync :=
  cbn [fst snd cowner cfree csize cdata mpid thart tbase tsize tfree mbase msize mslot mperm];
  abs_rw;
  repeat match goal with
  | Hw : procs_wf ?t |- context[length (array_abs proc_abs ?t)] => rewrite array_abs_length, (proj1 Hw)
  | H : ?P |- context[decide ?P] => rewrite (decide_True (P:=P)) by exact H
  end;
  cbn [negb]; cbv iota.

Ltac ks_run :=
  wp_run_with ltac:(fun _ => barocq_simpl "abs" goal) ltac:(fun _ => ks_sync).

(** ** Facts from the invariant

[kinv_facts Hinv] records the representation invariant and its part about the
process table. The invariant of each capability table ([ctable_inv]) is
recorded by the tactic of its kind, as the reads of the table take it. *)
Ltac kinv_facts Hinv :=
  pose proof (proj1 Hinv) as ?Hrepr;
  pose proof (repr_wf_procs_wf _ (proj1 Hinv)) as ?Hprocs.
