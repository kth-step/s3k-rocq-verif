From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Wp WordZify Gen.

(** * Generated lemmas about the S3K shallow embedding

Regenerate nothing by hand: when [S3K_ShallowR] changes, these commands
derive the lemmas anew. *)

(** Values of the configuration constants, e.g. [Config_mon_table_size_unsigned]
and [Platform_num_harts_unsigned]. *)
Elpi Barocq.words "S3K_ShallowR" "Config_".
Elpi Barocq.words "S3K_ShallowR" "Platform_".
(** The invalid process identifier, which the scheduler tests processes
against: without its value, [word_lia] cannot decide that test. *)
Elpi Barocq.words "S3K_ShallowR" "Types_invalid_pid".

(** Their values for [lia] ([word_lia]): Elpi cannot register Zify instances,
so each one is registered here. A constant added to the program needs a line;
one removed makes its line fail. *)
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

(** Smoke tests of the generated instances and of [barocq_simpl]. *)
Goal forall (b : Types_mon_t) w,
  Int64.unsigned (types_mon_t_cfree (b <| types_mon_t_owner := w |>))
  = Int64.unsigned Config_mon_table_size ->
  Int64.unsigned (types_mon_t_cfree b) = 32%Z.
Proof. intros b w H. barocq_simpl "records". word_lia. Qed.

Goal forall (k : Types_kstate) r v,
  types_kstate_procs (k <| types_kstate_errcode := v |> <| types_kstate_reload := r |>)
  = types_kstate_procs k.
Proof. intros. barocq_simpl "records" goal. reflexivity. Qed.

Goal forall i : int64, (w2n i < w2n Config_mon_table_size)%nat -> (w2n (Int64.add i Int64.one) <= 32)%nat.
Proof. intros. word_lia. Qed.
