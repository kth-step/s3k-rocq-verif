From stdpp Require Import prelude.
From S3K.ExecSem Require Import cap proc sched.

(** * Tactics related to abstract specificaion *)

Create HintDb s3k_defs.

(** unfold hints for type definitions in ExecSem. *)
Hint Unfold cap_table_t mon_table_t tsl_table_t mem_table_t regs_t pmp_t ptable_t sched_t : s3k_defs.

Tactic Notation "unfold_defs" := autounfold with s3k_defs in *.
