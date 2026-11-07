From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util cap.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Import Wp Abs CapAbs.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Abstraction of monitor capabilities *)

(** Process identifiers are stored one-based; zero means none. *)
Notation pid_abs := id_abs (only parsing).

#[export] Instance mon_repr : CapRepr Types_mon_t mon_t := {|
  cr_owner := types_mon_t_owner;
  cr_free := types_mon_t_cfree;
  cr_size := types_mon_t_csize;
  cr_data b := {| mpid := w2n b.(types_mon_t_pid) - 1 |};
|}.

Notation mon_abs := (@cap_abs Types_mon_t mon_t mon_repr).
Notation mon_table_abs := (@cap_table_abs Types_mon_t mon_t mon_repr).
Notation mon_wf := (@cap_wf Types_mon_t mon_t mon_repr Config_mon_table_size).
