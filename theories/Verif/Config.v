From stdpp Require Import prelude.
From compcert Require Import Integers.
From Stdlib Require Import ZifyClasses ZifyInst.
From S3K.ExecSem Require Import util config.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Wp WordZify Gen.

(** * Configuration axioms, lemmas, instances *)

Local Open Scope nat_scope.

(** Values of S3K constants. *)
Elpi Barocq.words "S3K_ShallowR" "Config_".
Elpi Barocq.words "S3K_ShallowR" "Platform_".
Elpi Barocq.words "S3K_ShallowR" "Types_invalid_pid".

(** Register their values for [lia] ([word_lia]) with Zify *)
Add Zify CstOp Platform_num_harts_zify.
Add Zify CstOp Platform_rtchz_zify.
Add Zify CstOp Platform_num_mem_caps_zify.
Add Zify CstOp Config_uint64_max_zify.
Add Zify CstOp Config_max_pid_zify.
Add Zify CstOp Config_max_time_fuel_zify.
Add Zify CstOp Config_tsl_table_size_zify.
Add Zify CstOp Config_max_mon_fuel_zify.
Add Zify CstOp Config_mon_table_size_zify.
Add Zify CstOp Config_max_mem_fuel_zify.
Add Zify CstOp Config_mem_table_size_zify.
Add Zify CstOp Config_max_time_slot_zify.
Add Zify CstOp Config_time_slot_us_zify.
Add Zify CstOp Config_time_slot_ticks_zify.
Add Zify CstOp Config_max_pmp_slot_zify.
Add Zify CstOp Config_num_regs_zify.
Add Zify CstOp Types_invalid_pid_zify.

(** Axioms giving abstract configurations concrete values *)
Axiom HART_CNT_def : HART_CNT = w2n Platform_num_harts.
Axiom PROC_CNT_def : PROC_CNT = w2n Config_max_pid.
Axiom MON_TBL_SZ_def : MON_TBL_SZ = w2n Config_mon_table_size.
Axiom TSL_TBL_SZ_def : TSL_TBL_SZ = w2n Config_tsl_table_size.
Axiom MEM_TBL_SZ_def : MEM_TBL_SZ = w2n Config_mem_table_size.
Axiom TSLOT_CNT_def : TSLOT_CNT = w2n Config_max_time_slot.

Lemma REG_CNT_def : REG_CNT = w2n Config_num_regs.
Proof. by vm_compute. Qed.

Lemma PMP_CNT_def : PMP_CNT = w2n Config_max_pmp_slot.
Proof. by vm_compute. Qed.

(** The values of the implementation satisfy the axioms of [S3K.ExecSem.config]
on the linked parameters. *)
Lemma config_values_ok :
  0 < w2n Platform_num_harts <= Z.to_nat 65536 /\
  0 < w2n Config_max_pid <= Z.to_nat 65535 /\
  0 < w2n Config_mon_table_size <= Z.to_nat 65535 /\
  0 < w2n Config_tsl_table_size <= Z.to_nat 65535 /\
  0 < w2n Config_mem_table_size <= Z.to_nat 65535 /\
  0 < w2n Config_max_time_slot <= Z.to_nat 65535.
Proof. lia. Qed.

Local Ltac word_value C := let v := eval vm_compute in (Int64.unsigned C) in exact v.

Local Ltac param_value def C := rewrite def, w2n_unsigned; vm_compute; reflexivity.

#[global] Instance HART_CNT_zify : CstOp HART_CNT :=
  mkcst _ _ HART_CNT Inj_nat_Z ltac:(word_value Platform_num_harts)
    ltac:(param_value HART_CNT_def Platform_num_harts).
Add Zify CstOp HART_CNT_zify.

#[global] Instance PROC_CNT_zify : CstOp PROC_CNT :=
  mkcst _ _ PROC_CNT Inj_nat_Z ltac:(word_value Config_max_pid)
    ltac:(param_value PROC_CNT_def Config_max_pid).
Add Zify CstOp PROC_CNT_zify.

#[global] Instance MON_TBL_SZ_zify : CstOp MON_TBL_SZ :=
  mkcst _ _ MON_TBL_SZ Inj_nat_Z ltac:(word_value Config_mon_table_size)
    ltac:(param_value MON_TBL_SZ_def Config_mon_table_size).
Add Zify CstOp MON_TBL_SZ_zify.

#[global] Instance TSL_TBL_SZ_zify : CstOp TSL_TBL_SZ :=
  mkcst _ _ TSL_TBL_SZ Inj_nat_Z ltac:(word_value Config_tsl_table_size)
    ltac:(param_value TSL_TBL_SZ_def Config_tsl_table_size).
Add Zify CstOp TSL_TBL_SZ_zify.

#[global] Instance MEM_TBL_SZ_zify : CstOp MEM_TBL_SZ :=
  mkcst _ _ MEM_TBL_SZ Inj_nat_Z ltac:(word_value Config_mem_table_size)
    ltac:(param_value MEM_TBL_SZ_def Config_mem_table_size).
Add Zify CstOp MEM_TBL_SZ_zify.

#[global] Instance TSLOT_CNT_zify : CstOp TSLOT_CNT :=
  mkcst _ _ TSLOT_CNT Inj_nat_Z ltac:(word_value Config_max_time_slot)
    ltac:(param_value TSLOT_CNT_def Config_max_time_slot).
Add Zify CstOp TSLOT_CNT_zify.

#[global] Instance REG_CNT_zify : CstOp REG_CNT :=
  mkcst _ _ REG_CNT Inj_nat_Z ltac:(word_value Config_num_regs)
    ltac:(param_value REG_CNT_def Config_num_regs).
Add Zify CstOp REG_CNT_zify.

#[global] Instance PMP_CNT_zify : CstOp PMP_CNT :=
  mkcst _ _ PMP_CNT Inj_nat_Z ltac:(word_value Config_max_pmp_slot)
    ltac:(param_value PMP_CNT_def Config_max_pmp_slot).
Add Zify CstOp PMP_CNT_zify.

Lemma MEM_ADDR_LIMIT_Z : Z.of_nat MEM_ADDR_LIMIT = (2 ^ 56)%Z.
Proof. unfold MEM_ADDR_LIMIT. rewrite Nat2Z.inj_pow. reflexivity. Qed.

#[global] Instance MEM_ADDR_LIMIT_zify : CstOp MEM_ADDR_LIMIT :=
  mkcst _ _ MEM_ADDR_LIMIT Inj_nat_Z (2 ^ 56)%Z MEM_ADDR_LIMIT_Z.
Add Zify CstOp MEM_ADDR_LIMIT_zify.

#[global] Arguments MEM_ADDR_LIMIT : simpl never.
#[global] Arguments PMP_CNT : simpl never.
#[global] Arguments REG_CNT : simpl never.


(** The conversions of the specification between words and [nat]. *)
Lemma nat_to_int64_unsigned n :
  Int64.unsigned (nat_to_int64 n) = (Z.of_nat n mod 18446744073709551616)%Z.
Proof. apply Int64.unsigned_repr_eq. Qed.

#[global] Instance nat_to_int64_zify : UnOp nat_to_int64 :=
  mkuop _ _ _ _ nat_to_int64 Inj_nat_Z Inj_int64_Z
    (fun z => z mod 18446744073709551616)%Z nat_to_int64_unsigned.
Add Zify UnOp nat_to_int64_zify.

#[global] Instance int64_to_nat_zify : UnOp int64_to_nat :=
  mkuop _ _ _ _ int64_to_nat Inj_int64_Z Inj_nat_Z (fun z => z) w2n_unsigned.
Add Zify UnOp int64_to_nat_zify.
