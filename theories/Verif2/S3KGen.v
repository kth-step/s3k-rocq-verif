From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif2 Require Import Gen.

(** * Generated lemmas about the S3K shallow embedding

Regenerate nothing by hand: when [S3K_ShallowR] changes, these commands
derive the lemmas anew. *)

(** Values of the configuration constants, e.g. [Config_mon_table_size_unsigned]. *)
Elpi Barocq.words "S3K_ShallowR" "Config_".

(** Reading a field of an updated record, e.g. [types_mon_t_cfree_set_types_mon_t_owner]. *)
Elpi Barocq.record "Types_pmp_t".
Elpi Barocq.record "Types_trap_t".
Elpi Barocq.record "Types_proc_t".
Elpi Barocq.record "Types_tsl_t".
Elpi Barocq.record "Types_mem_t".
Elpi Barocq.record "Types_mon_t".
Elpi Barocq.record "Types_ipc_t".
Elpi Barocq.record "Types_frame_t".
Elpi Barocq.record "Types_kstate".

(** Decoding inverts encoding, e.g. [Types_capty_t_of_Z_to_Z], [Types_capty_t_to_Z_inj]. *)
Elpi Barocq.enum "Types_reg_t".
Elpi Barocq.enum "Types_capty_t".
Elpi Barocq.enum "Syscall_syscall".

(** Smoke test of the generated lemmas and the rewriting tactic. *)
Goal forall (b : Types_mon_t) w,
  Int64.unsigned (types_mon_t_cfree (b <| types_mon_t_owner := w |>))
  = Int64.unsigned Config_mon_table_size ->
  Int64.unsigned (types_mon_t_cfree b) = 32%Z.
Proof. intros b w H. barocq_simpl "Types_mon_t". barocq_simpl "words". exact H. Qed.
