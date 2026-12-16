From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util cap.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Wp Abs.
From S3K.Verif Require Import CapAbs CapInv.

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
  cr_zero := mk_Types_mon_t Int64.zero Int64.zero Int64.zero Int64.zero;
  cr_zero_owner := eq_refl;
  cr_zero_free := eq_refl;
  cr_zero_size := eq_refl;
|}.

Notation mon_abs := (@cap_abs Types_mon_t mon_t mon_repr).
Notation mon_table_abs := (@cap_table_abs Types_mon_t mon_t mon_repr).
Notation mon_wf := (@cap_wf Types_mon_t mon_t mon_repr Config_mon_table_size).
