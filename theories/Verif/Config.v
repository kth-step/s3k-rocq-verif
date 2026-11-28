From stdpp Require Import prelude.
From compcert Require Import Integers.
From S3K.ExecSem Require Import config.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Wp Gen.
From S3K.Verif Require Import S3KGen.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Configuration

The specification leaves the dimensions of the kernel abstract ([Parameter]s
of [S3K.ExecSem.config], constrained by axioms there); the implementation fixes
them in its [Config] and [Platform] modules. The axioms below say that the
specification is instantiated with the implementation's configuration. They
are the only axioms of the verification about the configuration, and show up
in [Print Assumptions].

They are consistent with the axioms of [S3K.ExecSem.config]: the values of the
implementation satisfy all of them ([config_values_ok] below), so the
parameters can be defined as these values.

The timing parameters ([SLOT_LEN], [PADDING], [WCET_SYSCALL], [WCET_YIELD],
[WCET_SCHED]) are not linked: the implementation of the kernel state does not
use them. *)

Axiom HART_CNT_def : HART_CNT = w2n Platform_num_harts.
Axiom PROC_CNT_def : PROC_CNT = w2n Config_max_pid.
Axiom MON_TBL_SZ_def : MON_TBL_SZ = w2n Config_mon_table_size.
Axiom TSL_TBL_SZ_def : TSL_TBL_SZ = w2n Config_tsl_table_size.
Axiom MEM_TBL_SZ_def : MEM_TBL_SZ = w2n Config_mem_table_size.
Axiom TSLOT_CNT_def : TSLOT_CNT = w2n Config_max_time_slot.

(** The dimensions that the specification fixes agree with the implementation. *)
Lemma REG_CNT_def : REG_CNT = w2n Config_num_regs.
Proof. by vm_compute. Qed.

Lemma PMP_CNT_def : PMP_CNT = w2n Config_max_pmp_slot.
Proof. by vm_compute. Qed.

(** The values of the implementation satisfy the axioms of [S3K.ExecSem.config]
on the linked parameters. *)
#[warnings="-abstract-large-number"]
Lemma config_values_ok :
  0 < w2n Platform_num_harts <= 65536 /\
  0 < w2n Config_max_pid <= 65535 /\
  0 < w2n Config_mon_table_size <= 65535 /\
  0 < w2n Config_tsl_table_size <= 65535 /\
  0 < w2n Config_mem_table_size <= 65535 /\
  0 < w2n Config_max_time_slot <= 65535.
Proof. vm_compute. lia. Qed.

(** Side conditions read the parameters as the values of the implementation's
constants (whose values are recorded under "words"). *)
Elpi Barocq.rewrite "config" HART_CNT_def.
Elpi Barocq.rewrite "config" PROC_CNT_def.
Elpi Barocq.rewrite "config" MON_TBL_SZ_def.
Elpi Barocq.rewrite "config" TSL_TBL_SZ_def.
Elpi Barocq.rewrite "config" MEM_TBL_SZ_def.
Elpi Barocq.rewrite "config" TSLOT_CNT_def.
Elpi Barocq.rewrite "config" REG_CNT_def.
Elpi Barocq.rewrite "config" PMP_CNT_def.

(** Smoke test *)
Goal TSLOT_CNT = 32 /\ REG_CNT = 32.
Proof. barocq_simpl "config" goal. unfold w2n. barocq_simpl "words" goal. done. Qed.
