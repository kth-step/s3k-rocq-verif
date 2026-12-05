From stdpp Require Import prelude.
From compcert Require Import Integers.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util cap kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Wp WpTactics Gen Abs AbsTactics.
From S3K.Verif Require Import CapAbs CapTactics KernelAbs KernelInv KernelTactics.

Import BarrayNotations.
(* [S3K_ShallowR] opens [Z_scope]. *)
Local Open Scope option_monad_scope.
(* The specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Specifications of capability helpers, for any kind of capability

The helpers of the [Mon], [Tsl] and [Mem] modules that only read the header
of a capability have the same code; their specifications are instances of the
ones below. *)

(** Authorization, with what the check establishes about the slot read: the
capability given by its fields is the one authorized, it is owned by [ob], and
it is not empty. What the invariant of the table says about the slot (its
bounds, its property, its abstraction) comes with its lookup ([cap_lookup_wf]
etc., in [CapAbs]). A notation, so that [wp_open] splits it. *)
(* Its arguments are used in positions of different scopes; they are terms of
   known types, so the scopes do not matter. *)
#[warnings="-inconsistent-scopes"]
Notation cap_read_post t o i :=
  (fun b : bool =>
     if b then
       exists v, t !! w2n i = Some v /\
         cap_owner_get (cap_table_abs t) o (w2n i) =
           Some {| cowner := id_abs (cr_owner v); cfree := w2n (cr_free v);
                   csize := w2n (cr_size v); cdata := cr_data v |} /\
         id_abs (cr_owner v) = Some o /\
         cr_free v <> Int64.zero
     else cap_owner_get (cap_table_abs t) o (w2n i) = None) (only parsing).

(** The result of the check of introspection ([cap_introspect_check_spec]):
capability [i] of table [t] is authorized for [o] and [j] is in its range, as
[exec_*_introspect] tests. A [Notation], as [cap_read_post], so that its
instances state the same term. *)
#[warnings="-inconsistent-scopes"]
Notation cap_introspect_post t o i j :=
  (fun e : int64 =>
     match cap_owner_get (cap_table_abs t) o (w2n i) with
     | None => e = err_invalid_access
     | Some ci =>
         if decide (w2n i <= w2n j /\ w2n j < w2n i + ci.(csize))
         then e = err_success 0 /\ w2n j < length t
         else e = err_invalid_access
     end) (only parsing).

Section CapSpec.

Context {B A : Type} `{!CapRepr B A}.

(** Authorization: capability [i] of table [t] (of size [sz]) is owned by
[ob], with what is known of the slot read ([cap_read_post]). A slot owned by a
process is not empty ([cap_wf_empty]). *)
Lemma cap_read_spec (sz : int64) (t : list B) ob o i :
  cap_wf sz t ->
  id_abs ob = Some o ->
  wp (if Int64.ltu i sz then
        let* b := t.[USIZE.of_u64 i] in ret (Int64.eq (cr_owner b) ob)
      else ret false) (cap_read_post t o i).
Proof.
  intros Hwf Hob.
  wp_run.
  all: idx_norm; rewrite (cap_owner_get_abs _ _ _ _ Hob).
  - (* in range *)
    rewrite Hv, eq_dec_bool. case_bool_decide as Ho; [subst ob | done].
    assert (Hne : cr_free v <> Int64.zero).
    { intros Hz. by rewrite (cap_wf_empty _ _ Hwf _ _ Hv Hz), id_abs_zero in Hob. }
    exists v. by rewrite cap_abs_nonempty.
  - (* out of range *)
    by rewrite lookup_ge_None_2 by wp_bound.
Qed.

(** ** Introspection *)

(** The check of introspection: [i] is an authorized capability and [j] is in
its range. [va] is the authorization of [i] (the module's [valid_access]). *)
Lemma cap_introspect_check_spec (sz : int64) (t : list B) (va : option bool) o i j :
  cap_wf sz t ->
  wp va (cap_read_post t o i) ->
  wp (let* b1 := va in
      if negb b1 then ret Error_invalid_access
      else
        let* b2 := t.[USIZE.of_u64 i] in
        if (Int64.ltu j i) || (Int64.cmpu Cge j (Int64.add i (cr_size b2)))
        then ret Error_invalid_access
        else ret Error_success)
     (cap_introspect_post t o i j).
Proof.
  intros Hwf Hva.
  (* the authorization decides the abstract side *)
  wp_apply Hva; match goal with H : cap_owner_get _ _ _ = _ |- _ => rewrite H end.
  all: wp_run; idx_norm; simplify_eq; cbn [csize]; abs_decide; try done.
  (* in range *)
  split; [done | lia].
Qed.
End CapSpec.

(** * Specification of a capability operation

[cap_op_spec m a]: the concrete computation [m] succeeds, the abstract operation
[a] succeeds as well, with the abstraction of the concrete result (state and
error code), the representation invariant is preserved, and the control fields
of the initial state [kb], which the abstraction forgets, are unchanged
([ctl_same]). Most operations of the specification return a kernel state and an
error code, the partial ones in [option]. *)

Definition cap_op_spec (kb : Types_kstate) (m : option Types_kstate)
  (a : option (kernel_t * int64)) : Prop :=
  wp m (fun kb' => a = Some (kabs kb', kb'.(types_kstate_errcode)) /\ repr_wf kb' /\ ctl_same kb kb').
