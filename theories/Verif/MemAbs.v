From stdpp Require Import prelude gmap.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util config cap proc.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Import Wp Abs CapAbs.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Abstraction of memory capabilities

As [wmem_cap_abs] of HOL4. *)

(** The PMP slot of a capability is stored one-based (as [wpmp_slot_abs]); zero
means none. Larger values than [PMP_CNT] mean none as well. *)
Definition pmp_slot_abs (s : int) : option pmpreg_t :=
  let n := Z.to_nat (Int.unsigned s) in
  if decide (n = 0 \/ PMP_CNT < n) then None else Some (num2pmpreg_t (n - 1)).

(** Permissions are the low three bits of the low byte (read, write, execute). *)
Definition perm_abs (rwx : int) : gset perm_t := rwx_decode (Byte.repr (Int.unsigned rwx)).

#[export] Instance mem_repr : CapRepr Types_mem_t mem_t := {|
  cr_owner := types_mem_t_owner;
  cr_free := types_mem_t_cfree;
  cr_size := types_mem_t_csize;
  cr_data b := {| mbase := w2n b.(types_mem_t_base);
                  msize := w2n b.(types_mem_t_size);
                  mslot := pmp_slot_abs b.(types_mem_t_slot);
                  mperm := perm_abs b.(types_mem_t_rwx) |};
  cr_zero := mk_Types_mem_t Int64.zero Int64.zero Int64.zero Int.zero Int.zero
               Int64.zero Int64.zero;
  cr_zero_owner := eq_refl;
|}.

Notation mem_abs := (@cap_abs Types_mem_t mem_t mem_repr).
Notation mem_table_abs := (@cap_table_abs Types_mem_t mem_t mem_repr).
Notation mem_wf := (@cap_wf Types_mem_t mem_t mem_repr Config_mem_table_size).

Lemma pmp_slot_abs_zero : pmp_slot_abs Int.zero = None.
Proof. done. Qed.
