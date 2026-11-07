From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util cap proc sched kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Import Wp Arith WpTactics Abs CapAbs CapTactics.
From S3K.Verif Require Export MonAbs TslAbs MemAbs ProcAbs SchedAbs.
(* Exported: the tactics of [CapTactics] and below use the generated and
   configuration lemmas, which are only active where [S3KGen] and [Config]
   are imported. *)
From S3K.Verif Require Export Gen S3KGen Config.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Abstraction of the kernel state

As [wkernel_abs] of HOL4: the abstraction is a function, defined field by
field. The fields [sched_timeout], [active_pid], [reload] and [errcode] of the
concrete state are outputs of the Barocq functions, and are not abstracted. *)

Definition kabs (kb : Types_kstate) : kernel_t := {|
  kptable := array_abs proc_abs kb.(types_kstate_procs);
  ktsl_tbl := tsl_table_abs kb.(types_kstate_tsl_table);
  kmon_tbl := mon_table_abs kb.(types_kstate_mon_table);
  kmem_tbl := mem_table_abs kb.(types_kstate_mem_table);
  ksched := sched_abs kb.(types_kstate_sched);
|}.

(** Projections of [kabs], e.g.
[kabs_kmon_tbl : kmon_tbl (kabs kb) = mon_table_abs (types_kstate_mon_table kb)],
and its updates, e.g.
[kabs_set_types_kstate_mon_table :
   kabs (kb <| types_kstate_mon_table := t |>) = kabs kb <| kmon_tbl := mon_table_abs t |>]
and [kabs_set_types_kstate_errcode : kabs (kb <| types_kstate_errcode := e |>) = kabs kb]. *)
Elpi Barocq.abs "kabs".

(** Fields of updated records of the specification, e.g.
[kptable_set_ksched : kptable (k <| ksched := s |>) = kptable k]. *)
Elpi Barocq.record "kernel_t".
Elpi Barocq.record "proc_t".

(** ** Results of the operations

Most operations of the specification return a kernel state and an error code;
the concrete one returns the error code in the field [errcode]. *)

Definition Rks_err (r : kernel_t * int64) (kb : Types_kstate) : Prop :=
  r.1 = kabs kb /\ r.2 = kb.(types_kstate_errcode).

(** For partial abstract operations: if the abstract operation succeeds, the
concrete result corresponds to it. *)
Definition Rks_err_opt (o : option (kernel_t * int64)) (kb : Types_kstate) : Prop :=
  forall r, o = Some r -> Rks_err r kb.

(** ** Final states *)

(** Two updates of the same field agree if the values and the updated records do. *)
Lemma set_ext {R T} (proj : R -> T) `{!RecordSet.Setter proj} (x y : T) (r r' : R) :
  x = y -> r = r' ->
  RecordSet.set proj (fun _ => x) r = RecordSet.set proj (fun _ => y) r'.
Proof. by intros -> ->. Qed.

(** Error codes: equal by computation, or a success code carrying a natural
number equal to the value of the concrete word. *)
Ltac err_eq :=
  rewrite ?I64_of_u64_id; cap_fields_goal;
  first [ reflexivity
        | unfold err_success, nat_to_int64; apply repr_of_unsigned; wp_side ].

(** A field of the abstract state equals the abstraction of the concrete one:
a capability table ([cap_table_eq]), or the process table or the schedule,
updated at some indices. For the latter, the abstraction is pushed through
the concrete updates ([array_abs_insert], the update lemmas of [proc_abs],
[sched_abs_set]), and the abstract updates ([ptable_set]) are unfolded. *)
Ltac abs_array_eq :=
  unfold ptable_set;
  rewrite ?array_abs_insert;
  repeat (rewrite sched_abs_set by eassumption);
  barocq_simpl "abs" goal;
  reflexivity.

Ltac kabs_field_eq :=
  first [ reflexivity | cap_table_eq ltac:(cap_fields_goal) | abs_array_eq ].

(** An abstract state, the abstraction [kabs kb] updated at some fields, equals
the abstraction of a concrete state, once the latter is rewritten into
[kabs kb] updated at the same fields, field by field. *)
Ltac kabs_eq :=
  barocq_simpl "abs" goal;
  repeat lazymatch goal with
  | |- RecordSet.set ?p (fun _ => _) _ = RecordSet.set ?p (fun _ => _) _ =>
    apply set_ext; [kabs_field_eq |]
  end;
  reflexivity.

(** Prove that a final concrete state corresponds to the abstract result. *)
Ltac ks_finish_err := split; cbn [fst snd]; [kabs_eq | err_eq].

Ltac ks_finish :=
  lazymatch goal with
  | |- Rks_err_opt (Some _) _ =>
    let r := fresh "r" in let Hr := fresh "Hr" in
    intros r Hr; apply (inj Some) in Hr; subst r; ks_finish_err
  | |- Rks_err_opt None _ => intros ? [=]
  | |- _ => ks_finish_err
  end.

(** Smoke tests: a process and a schedule entry updated. *)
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
