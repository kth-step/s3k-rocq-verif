From stdpp Require Import prelude.
From compcert Require Import Integers.
From BarocqComp Require Import Option Barray Intop.
From S3K.ExecSem Require Import util cap exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Import Wp Arith WpTactics Gen Abs CapAbs CapTactics.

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
        if ((Int64.ltu j i) || (Int64.cmpu Cge j (Int64.add i (cr_size b2)))) ||
           (Int64.cmpu Cge j sz)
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

(** ** Header of a capability *)

Lemma nat_to_int64_w2n w : nat_to_int64 (w2n w) = w.
Proof.
  unfold nat_to_int64, w2n. rewrite Z2Nat.id by apply Int64.unsigned_range.
  apply Int64.repr_unsigned.
Qed.

(** A non-zero identifier stored one-based, as the specification encodes it. *)
Lemma nat_to_int64_S_pred w : w <> Int64.zero -> nat_to_int64 (S (w2n w - 1)) = w.
Proof.
  intros Hw. apply unsigned_nonzero in Hw. pose proof (Int64.unsigned_range w).
  replace (S (w2n w - 1)) with (w2n w) by (unfold w2n; lia). apply nat_to_int64_w2n.
Qed.

(** The owner as the specification encodes it ([Some p] as [p + 1]) is the
stored word. *)
Lemma id_abs_word w :
  match id_abs w with None => Int64.zero | Some v => nat_to_int64 (S v) end = w.
Proof.
  destruct (id_abs w) as [v|] eqn:E.
  - pose proof (id_abs_Some_nonzero _ _ E) as Hnz. apply unsigned_nonzero in Hnz.
    unfold id_abs in E. destruct (Int64.eq w Int64.zero); [done|]. injection E as <-.
    pose proof (Int64.unsigned_range w).
    replace (S (w2n w - 1)) with (w2n w) by (unfold w2n; lia). apply nat_to_int64_w2n.
  - symmetry. by apply id_abs_None.
Qed.

(** The packed header of a non-empty capability, as the specification packs
its abstraction. *)
Lemma cap_header_abs b c :
  cap_abs b = Some c ->
  Types_cap_header_pack (cr_owner b) (cr_free b) (cr_size b) =
  cap_header_pack (match c.(cowner) with None => Int64.zero | Some v => nat_to_int64 (S v) end)
                  (nat_to_int64 c.(cfree)) (nat_to_int64 c.(csize)).
Proof.
  intros Hc. destruct (cap_abs_Some _ _ Hc) as [_ ->]. cbn.
  rewrite id_abs_word, !nat_to_int64_w2n. reflexivity.
Qed.

End CapSpec.
