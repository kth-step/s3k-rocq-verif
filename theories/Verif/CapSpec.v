From stdpp Require Import prelude.
From compcert Require Import Integers.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util cap kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Wp Arith WpTactics Gen Abs.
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

(** Authorization, with what is known of the slot read: its abstraction (the
capability given by its fields), that it is owned by [ob], not empty, within
the table, and the property [P] of the slots of the table. A notation, so that
[wp_open] splits it, [P] included. *)
(* Its arguments are used in positions of different scopes; they are terms of
   known types, so the scopes do not matter. *)
#[warnings="-inconsistent-scopes"]
Notation cap_read_post sz t o i P :=
  (fun b : bool =>
     if b then
       exists v, t !! w2n i = Some v /\
         cap_abs v = Some {| cowner := id_abs (cr_owner v); cfree := w2n (cr_free v);
                             csize := w2n (cr_size v); cdata := cr_data v |} /\
         cap_owner_get (cap_table_abs t) o (w2n i) =
           Some {| cowner := id_abs (cr_owner v); cfree := w2n (cr_free v);
                   csize := w2n (cr_size v); cdata := cr_data v |} /\
         id_abs (cr_owner v) = Some o /\
         cr_free v <> Int64.zero /\
         w2n i + w2n (cr_size v) <= length t /\ w2n (cr_free v) <= w2n (cr_size v) /\
         length t = w2n sz /\
         P v
     else cap_owner_get (cap_table_abs t) o (w2n i) = None) (only parsing).

Section CapSpec.

Context {B A : Type} `{!CapRepr B A}.

(** Authorization: capability [i] of table [t] (of size [sz]) is owned by
[ob]. When it is, the concrete slot and its abstract capability are exposed to
the caller. *)
Lemma cap_valid_access_spec (sz : int64) (t : list B) ob o i :
  cap_wf sz t ->
  id_abs ob = Some o ->
  wp (if Int64.ltu i sz then
        let* b := t.[USIZE.of_u64 i] in ret (Int64.eq (cr_owner b) ob)
      else ret false) (fun b =>
    if b then
      exists v c, t !! w2n i = Some v /\ cap_abs v = Some c /\
                  cap_owner_get (cap_table_abs t) o (w2n i) = Some c
    else cap_owner_get (cap_table_abs t) o (w2n i) = None).
Proof.
  intros Hwf Hob.
  wp_run.
  all: idx_norm; rewrite (cap_owner_get_abs _ _ _ _ Hob).
  - (* in range *)
    rewrite Hv.
    destruct (Int64.eq (cr_owner v) ob) eqn:Howner; [|done].
    rewrite eq_dec_bool in Howner; apply bool_decide_eq_true_1 in Howner; subst ob.
    destruct (cap_abs_owned _ _ _ _ _ Hwf Hv Hob) as (c & Hc & _).
    by exists v, c.
  - (* out of range *)
    by rewrite lookup_ge_None_2 by wp_side.
Qed.

(** Authorization, with what is known of the slot read ([cap_read_post]). *)
Lemma cap_read_spec (sz : int64) (P : B -> Prop) (t : list B) ob o i :
  ctable_inv sz P t ->
  id_abs ob = Some o ->
  wp (if Int64.ltu i sz then
        let* b := t.[USIZE.of_u64 i] in ret (Int64.eq (cr_owner b) ob)
      else ret false) (cap_read_post sz t o i P).
Proof.
  intros [Hwf Hrepr Hslot] Hob.
  eapply wp_mono; [apply (cap_valid_access_spec sz t ob o i Hwf Hob)|].
  intros [|] H; [|exact H]. destruct H as (v & c & Hv & Hc & Ho).
  pose proof Hc as Hc'. apply cap_abs_Some in Hc' as [Hne ->].
  exists v. split_and!; try done.
  - exact (cap_owner_get_owner _ _ _ _ Ho).
  - exact (cap_wf_range _ _ Hwf _ _ Hv).
  - exact (cap_wf_free_le _ _ Hwf _ _ Hv).
  - exact (cap_wf_len _ _ Hwf).
  - exact (Hslot _ _ Hv Hne).
Qed.

(** ** Introspection *)

(** The check of introspection: [i] is an authorized capability and [j] is in
its range. [va] is the authorization of [i] (the module's [valid_access]). *)
Lemma cap_introspect_check_spec (sz : int64) (t : list B) (va : option bool) o i j :
  cap_wf sz t ->
  wp va (fun b =>
    if b then
      exists v c, t !! w2n i = Some v /\ cap_abs v = Some c /\
                  cap_owner_get (cap_table_abs t) o (w2n i) = Some c
    else cap_owner_get (cap_table_abs t) o (w2n i) = None) ->
  wp (let* b1 := va in
      if negb b1 then ret Error_invalid_access
      else
        let* b2 := t.[USIZE.of_u64 i] in
        if (Int64.ltu j i) || (Int64.cmpu Cge j (Int64.add i (cr_size b2)))
        then ret Error_invalid_access
        else ret Error_success)
     (fun e =>
        match cap_owner_get (cap_table_abs t) o (w2n i) with
        | None => e = err_invalid_access
        | Some ci =>
            if decide (w2n i <= w2n j /\ w2n j < w2n i + ci.(csize))
            then e = err_success 0 /\ w2n j < length t
            else e = err_invalid_access
        end).
Proof.
  intros Hwf Hva.
  wp_apply Hva.
  - (* authorized: [Hpost0], [Hpost1] and [Hpost] are the slot, its abstraction
       and the authorization *)
    rewrite Hpost.
    destruct (cap_abs_Some _ _ Hpost1) as [Hne ->]. cbn [csize].
    cap_bounds.
    wp_run; idx_norm; rewrite Hpost0 in *; simplify_eq.
    + (* out of range *)
      rewrite decide_False; [done | lia].
    + (* in range *)
      rewrite decide_True by lia. split; [done | lia].
  - (* not authorized *)
    rewrite Hpost. wp_run. done.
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
