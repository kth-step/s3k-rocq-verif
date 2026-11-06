From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util config cap kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif2 Require Import Wp Arith WpTactics Abs CapAbs.

(** * Abstraction of the monitor table and state correspondence

The concrete state is related to the abstract one by the abstraction of the
monitor table and an invariant on the concrete table. How the rest of the
state is related is a parameter, constrained by [MonFrame]. *)

(** ** Monitor capabilities *)

(** Process identifiers are stored one-based; zero means none. *)
Notation pid_abs := id_abs (only parsing).

#[export] Instance mon_repr : CapRepr Types_mon_t mon_t := {|
  cr_owner := types_mon_t_owner;
  cr_free := types_mon_t_cfree;
  cr_size := types_mon_t_csize;
  cr_data b := {| mpid := int64_to_nat b.(types_mon_t_pid) - 1 |};
|}.

Notation mon_abs := (@cap_abs Types_mon_t mon_t mon_repr).
Notation mon_table_abs := (@cap_table_abs Types_mon_t mon_t mon_repr).
Notation mon_wf := (@cap_wf Types_mon_t mon_t mon_repr Config_mon_table_size).

(** Read the generic header projections as the concrete record fields. *)
Ltac mon_repr_simpl := cbn [cr_owner cr_free cr_size cr_data mon_repr] in *.

(** The configured table size is small. *)
Lemma mon_cfg_size : Int64.unsigned Config_mon_table_size = 32%Z.
Proof. reflexivity. Qed.

(** Side conditions mention the specification's [int64_to_nat], the configured
table size, and header projections. *)
Ltac wp_side_hook ::=
  mon_repr_simpl; unfold int64_to_nat in *; rewrite ?mon_cfg_size in *.

(** Clearing a slot's owner and free extent empties it. *)
Lemma mon_abs_cleared b :
  mon_abs (b <| types_mon_t_owner := Int64.repr 0 |> <| types_mon_t_cfree := Int64.repr 0 |>)
  = None.
Proof. by apply cap_abs_empty. Qed.

(** ** State correspondence *)

(** The correspondence [Rrest] of the parts of the state that monitor operations
do not touch is preserved by updates of the monitor table and the error code. *)
Class MonFrame (Rrest : kernel_t -> Types_kstate -> Prop) := {
  frame_mon : forall ka kb t t', Rrest ka kb ->
    Rrest (ka <| kmon_tbl := t |>) (kb <| types_kstate_mon_table := t' |>);
  frame_err : forall ka kb e, Rrest ka kb ->
    Rrest ka (kb <| types_kstate_errcode := e |>);
}.

Section State.

Context (Rrest : kernel_t -> Types_kstate -> Prop) `{!MonFrame Rrest}.

Record Rks (ka : kernel_t) (kb : Types_kstate) : Prop := {
  Rks_mon : ka.(kmon_tbl) = mon_table_abs kb.(types_kstate_mon_table);
  Rks_rest : Rrest ka kb;
}.

Definition Rks_err (r : kernel_t * int64) (kb : Types_kstate) : Prop :=
  Rks r.1 kb /\ r.2 = kb.(types_kstate_errcode).

(** For partial abstract operations: if the abstract operation succeeds, the
concrete result corresponds to it. *)
Definition Rks_err_opt (o : option (kernel_t * int64)) (kb : Types_kstate) : Prop :=
  forall r, o = Some r -> Rks_err r kb.

(** Final states: only the error code changed... *)
Lemma Rks_err_errcode ka kb e e' :
  Rks ka kb -> e = e' ->
  Rks_err (ka, e) (kb <| types_kstate_errcode := e' |>).
Proof. intros [Hmon Hrest] ->. split; [split|]; [done | by apply frame_err | done]. Qed.

(** ...or the monitor table was updated as well. *)
Lemma Rks_err_mon_update ka kb t kt e e' :
  Rks ka kb -> kt = mon_table_abs t -> e = e' ->
  Rks_err (ka <| kmon_tbl := kt |>, e)
          (kb <| types_kstate_mon_table := t |> <| types_kstate_errcode := e' |>).
Proof.
  intros [Hmon Hrest] -> ->.
  split; [split|]; [done | by apply frame_err, frame_mon | done].
Qed.

End State.

Arguments Rks_mon {_ _ _} _.
