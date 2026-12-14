From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util cap proc sched kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Wp Abs.
From S3K.Verif Require Import AbsTactics CapAbs.
From S3K.Verif Require Export MonAbs TslAbs MemAbs ProcAbs SchedAbs.
(* Exported: the tactics of [KernelTactics] and below use the generated and
   configuration lemmas, which are only active where [S3KGen] and [Config]
   are imported. *)
From S3K.Verif.Lib Require Export Gen.
From S3K.Verif Require Export S3KGen Config.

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

(** ** Final states

Equality of abstract states, field by field, and the equations of the
normal form of the abstraction ([kabs_norm], in [KernelTactics]). *)

Lemma kernel_t_ext k k' :
  kptable k = kptable k' -> ktsl_tbl k = ktsl_tbl k' -> kmon_tbl k = kmon_tbl k' ->
  kmem_tbl k = kmem_tbl k' -> ksched k = ksched k' -> k = k'.
Proof. destruct k, k'; cbn. by intros -> -> -> -> ->. Qed.

Lemma ptable_set_insert i x (t : ptable_t) : ptable_set i x t = <[i := x]> t.
Proof. done. Qed.

Elpi Barocq.rewrite "abs" array_abs_insert.
Elpi Barocq.rewrite "abs" ptable_set_insert.
Elpi Barocq.rewrite "cond" sched_abs_set.
Elpi Barocq.rewrite "cond" sched_get_lookup.

(** ** Control fields

The fields of the kernel state that the abstraction forgets: the active
process and the reload flag. [ctl_same kb kb']: they are the same in [kb]
and [kb']. *)
Definition ctl_same (kb kb' : Types_kstate) : Prop :=
  kb'.(types_kstate_active_pid) = kb.(types_kstate_active_pid) /\
  kb'.(types_kstate_reload) = kb.(types_kstate_reload).

(** ** Process updates *)

(** Updating a process in a way its abstraction does not see leaves the
abstraction of the state unchanged. *)
Lemma kabs_set_proc_same kb p pr pr' :
  kb.(types_kstate_procs) !! p = Some pr -> proc_abs pr' = proc_abs pr ->
  kabs (kb <| types_kstate_procs := <[p := pr']> kb.(types_kstate_procs) |>) = kabs kb.
Proof.
  intros Hpr Habs. rewrite kabs_set_types_kstate_procs, array_abs_insert, Habs.
  rewrite list_insert_id by (by rewrite array_abs_lookup, Hpr).
  rewrite <- kabs_kptable. by destruct (kabs kb).
Qed.

(** A state with its own process table. *)
Lemma kstate_set_procs_eta kb : kb <| types_kstate_procs := kb.(types_kstate_procs) |> = kb.
Proof. by destruct kb. Qed.

(** ** The epilogue of a syscall: result registers

An arm writes the result registers with [Proc_set_reg], whose specification
gives the abstract table as [ptable_reg_upd] of the previous one. Such a write
before the epilogue is part of the update of the registers of the epilogue. *)
Lemma retl_reg_upd ks T T' p n v po b upd :
  ptable_reg_upd p n v T = Some T' -> n <> reg_pc ->
  exec_syscall_retl (ks <| kptable := T' |>) p po b upd =
  exec_syscall_retl (ks <| kptable := T |>) p po b (upd ∘ <[n := v]>).
Proof.
  intros H Hn. unfold ptable_reg_upd in H.
  destruct (ptable_get p T) as [proc|] eqn:Hg; [|done].
  case_decide as Hlt; [|done]. injection H as <-.
  assert (Hp : p < length T) by (unfold ptable_get in Hg; by eapply lookup_lt_Some).
  unfold exec_syscall_retl, ptable_get, ptable_set in *. destruct ks. cbn.
  unfold_defs.
  rewrite list_lookup_insert_eq, Hg by done.
  unfold proc_reg_set. destruct proc as [regs pmp st]. cbn in *. 
  unfold_defs; rewrite length_insert.
  assert (Hpc : <[n:=v]> regs !!! 0 = regs !!! 0).
  { apply list_lookup_total_insert_ne. intros E. apply Hn. lia. }
  rewrite Hpc. case_decide; [done|].
  rewrite list_insert_insert_eq. reflexivity.
Qed.

Lemma retl_eq ks1 ks2 p po b u1 u2 :
  ks1 = ks2 -> (forall r, u1 r = u2 r) ->
  exec_syscall_retl ks1 p po b u1 = exec_syscall_retl ks2 p po b u2.
Proof.
  intros <- H. unfold exec_syscall_retl.
  destruct (ptable_get p (kptable ks1)); [|done]. by rewrite !H.
Qed.
