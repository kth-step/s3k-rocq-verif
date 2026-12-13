From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Import Gen.

(** * Generated lemmas about the S3K shallow embedding

Regenerate nothing by hand: when [S3K_ShallowR] changes, these commands
derive the lemmas anew. *)

(** Values of the configuration constants, e.g. [Config_mon_table_size_unsigned]
and [Platform_num_harts_unsigned]. *)
Elpi Barocq.words "S3K_ShallowR" "Config_".
Elpi Barocq.words "S3K_ShallowR" "Platform_".

(** For every record, reading a field of an updated record, e.g.
[types_mon_t_cfree_set_types_mon_t_owner]; for every enumeration, that
decoding inverts encoding, e.g. [Syscall_syscall_of_Z_to_Z] and
[Syscall_syscall_to_Z_inj]. *)
Elpi Barocq.types "S3K_ShallowR".

(** Smoke tests of the generated lemmas and the rewriting tactic. *)
Goal forall (b : Types_mon_t) w,
  Int64.unsigned (types_mon_t_cfree (b <| types_mon_t_owner := w |>))
  = Int64.unsigned Config_mon_table_size ->
  Int64.unsigned (types_mon_t_cfree b) = 32%Z.
Proof. intros b w H. barocq_simpl "Types_mon_t". barocq_simpl "words". exact H. Qed.

Goal forall (k : Types_kstate) r v,
  types_kstate_procs (k <| types_kstate_errcode := v |> <| types_kstate_reload := r |>)
  = types_kstate_procs k.
Proof. intros. barocq_simpl "records" goal. reflexivity. Qed.

Goal forall a b, Syscall_syscall_to_Z a = Syscall_syscall_to_Z b -> a = b.
Proof. exact Syscall_syscall_to_Z_inj. Qed.

Goal Types_reg_t_of_Z (Types_reg_t_to_Z Types_Reg_a7) = Some Types_Reg_a7.
Proof. barocq_simpl "enums" goal. reflexivity. Qed.
