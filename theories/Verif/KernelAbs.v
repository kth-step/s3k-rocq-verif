From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util cap proc sched kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Import Wp Arith WpTactics Abs AbsTactics CapAbs CapTactics.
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

(** ** Final states *)

(** Error codes: equal by computation, or a success code carrying a natural
number equal to the value of the concrete word. *)
Ltac err_eq :=
  rewrite ?I64_of_u64_id; cr_unfold_goal; field_norm_goal;
  first [ reflexivity
        | unfold err_success, nat_to_int64; apply repr_of_unsigned; wp_side ].

Lemma kernel_t_ext k k' :
  kptable k = kptable k' -> ktsl_tbl k = ktsl_tbl k' -> kmon_tbl k = kmon_tbl k' ->
  kmem_tbl k = kmem_tbl k' -> ksched k = ksched k' -> k = k'.
Proof. destruct k, k'; cbn. by intros -> -> -> -> ->. Qed.

Lemma ptable_set_insert i x (t : ptable_t) : ptable_set i x t = <[i := x]> t.
Proof. done. Qed.

Elpi Barocq.rewrite "abs" array_abs_insert.
Elpi Barocq.rewrite "abs" ptable_set_insert.
Elpi Barocq.rewrite "cond" sched_abs_set.

Ltac abs_norm :=
  repeat progress (cr_unfold_goal; field_norm_goal;
                   barocq_simpl "abs" goal; barocq_simpl "cond" erewrite;
                   abs_ids; abs_results).

Ltac kabs_eq := apply kernel_t_ext; abs_norm; reflexivity.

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
