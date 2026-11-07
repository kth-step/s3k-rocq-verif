From stdpp Require Import prelude propset.
From S3K.ExecSem Require Import config cap proc sched.

(** * Core kernel state definitions *)

(** Kernel state contains the process table, three typed capability tables, and
    the executable schedule derived from time-slice capability ownership. *)
Record kernel_t := mk_kernel_t {
  kptable : ptable_t;
  ktsl_tbl : tsl_table_t;
  kmon_tbl : mon_table_t;
  kmem_tbl : mem_table_t;
  ksched : sched_t;
}.

Definition sched_pids (κ : kernel_t) (h t : nat) : propset nat :=
  {[ p | ∃ len, sched_get κ.(ksched) h (t `mod` TSLOT_CNT) = Some (Some p, len) ]}.

(** Well-formedness couples memory capabilities to process PMP entries and
    time-slice capabilities to scheduler entries, in addition to local bounds. *)
Definition kernel_wf (κ : kernel_t) : Prop :=
  length κ.(kptable) = PROC_CNT ∧
  ptable_wf κ.(kptable) ∧
  mem_table_wf κ.(kmem_tbl) κ.(kptable) ∧
  tsl_table_wf κ.(ktsl_tbl) ∧
  mon_table_wf κ.(kmon_tbl) ∧
  sched_wf κ.(ksched) κ.(ktsl_tbl).
