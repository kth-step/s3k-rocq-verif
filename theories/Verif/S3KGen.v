From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Wp WordZify Gen.

(** * Generated lemmas about the S3K shallow embedding *)

(** Values of S3K constants. *)
Elpi Barocq.words "S3K_ShallowR" "Config_".
Elpi Barocq.words "S3K_ShallowR" "Platform_".
Elpi Barocq.words "S3K_ShallowR" "Types_invalid_pid".

(** Their values for [lia] ([word_lia]): Elpi cannot register Zify instances,
so each one is registered here. A constant added to the program needs a line;
one removed makes its line fail. *)
(* FIXME either move this or rename file *)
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

