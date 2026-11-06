From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util config cap kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif2 Require Import Wp Arith WpTactics Abs CapAbs CapTactics.
(* Exported: the hooks and tactics below use the generated lemmas, which are
   only active where [S3KGen] is imported. *)
From S3K.Verif2 Require Export Gen S3KGen.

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
  cr_data b := {| mpid := w2n b.(types_mon_t_pid) - 1 |};
|}.

Notation mon_abs := (@cap_abs Types_mon_t mon_t mon_repr).
Notation mon_table_abs := (@cap_table_abs Types_mon_t mon_t mon_repr).
Notation mon_wf := (@cap_wf Types_mon_t mon_t mon_repr Config_mon_table_size).

(** Read the generic header projections as the concrete record fields. *)
Ltac mon_repr_simpl := cbn [cr_owner cr_free cr_size cr_data mon_repr] in *.

(** ...and simplify fields of updated monitor records with the generated
lemmas, leaving all other terms (in particular record updates) untouched. *)
Ltac mon_fields := mon_repr_simpl; barocq_simpl "Types_mon_t".

(** The same in the goal only, for side conditions. *)
Ltac mon_fields_goal :=
  cbn [cr_owner cr_free cr_size cr_data mon_repr]; barocq_simpl "Types_mon_t" goal.

(** Side conditions mention header projections, the specification's
[int64_to_nat] (read as [w2n]), and configured sizes (whose values are
generated in [S3KGen]). *)
Ltac wp_side_hook ::=
  mon_repr_simpl; barocq_simpl "Types_mon_t" goal;
  change int64_to_nat with w2n in *; barocq_simpl "words".

(** Clearing a slot's owner and free extent empties it. *)
Lemma mon_abs_cleared b :
  mon_abs (b <| types_mon_t_owner := Int64.repr 0 |> <| types_mon_t_cfree := Int64.repr 0 |>)
  = None.
Proof. apply cap_abs_empty. by mon_fields. Qed.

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

(** ** Final states *)

(** Error codes: equal by computation, or a success code carrying a natural
number equal to the value of the concrete word. *)
Ltac err_eq :=
  rewrite ?I64_of_u64_id; mon_fields_goal;
  first [ reflexivity
        | unfold err_success, nat_to_int64; apply repr_of_unsigned; wp_side ].

(** Prove that a final concrete state corresponds to the abstract result:
only the error code changed, or the monitor table was updated as well. *)
Ltac rks_finish :=
  lazymatch goal with
  | |- Rks_err_opt _ (Some _) _ => intros ? [= <-]
  | |- Rks_err_opt _ None _ => intros ? [=]
  | |- _ => idtac
  end;
  cbn [fst snd];
  first [ apply (Rks_err_errcode _); [assumption | err_eq]
        | apply (Rks_err_mon_update _); [assumption | cap_table_eq ltac:(mon_fields_goal) | err_eq] ].

Arguments Rks_mon {_ _ _} _.
