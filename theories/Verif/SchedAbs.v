From stdpp Require Import prelude.
From compcert Require Import Integers.
From S3K.ExecSem Require Import util sched.
From S3K.Barocq Require Import S3K_ShallowR.
From RecordUpdate Require Import RecordUpdate.
From S3K.Verif Require Import AbsTactics.
From S3K.Verif.Lib Require Import Word Wp Abs.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Abstraction of the schedule

As [wsched_entry_abs] of HOL4: an entry [(pid, length)] is the optional
process (one-based, zero for an idle entry) and the length as a number. *)

Definition frame_abs (f : Types_frame_t) : option nat * nat :=
  (id_abs f.(types_frame_t_pid), w2n f.(types_frame_t_length)).

Definition hsched_abs (l : list Types_frame_t) : hsched_t := HSched (array_abs frame_abs l).

Definition sched_abs (s : list (list Types_frame_t)) : sched_t := array_abs hsched_abs s.

Lemma sched_get_abs s h i :
  sched_get (sched_abs s) h i = frame_abs <$> (s !! h ≫= (!!) i).
Proof.
  unfold sched_get, sched_abs.
  unfold_defs; rewrite array_abs_lookup.
  destruct (s !! h) as [l|]; [|done]. cbn. apply array_abs_lookup.
Qed.

(** An entry read from the schedule, as the specification sees it: for the
abstract side of a run, where the reads are known ("cond"). *)
Lemma sched_get_lookup s h hs i f :
  s !! h = Some hs -> hs !! i = Some f ->
  sched_get (sched_abs s) h i = Some (id_abs f.(types_frame_t_pid), w2n f.(types_frame_t_length)).
Proof. intros Hh Hi. by rewrite sched_get_abs, Hh; cbn; rewrite Hi. Qed.

(** [Sched_set] writes entry [i] of hart [h], as [sched_set] does. The frame
written is the one read at that index, with both fields updated. *)
Lemma sched_abs_set s h hs i f pid len :
  s !! h = Some hs ->
  sched_abs (<[h := <[i := f <| types_frame_t_pid := pid |> <| types_frame_t_length := len |>]> hs]> s) =
  sched_set (sched_abs s) (h, i, id_abs pid, w2n len).
Proof.
  intros Hh. unfold sched_set, sched_abs.
  unfold_defs.
  rewrite array_abs_lookup. rewrite Hh. cbn.
  rewrite array_abs_insert. f_equal.
  (* the frame read is overwritten entirely *)
  unfold hsched_abs. by rewrite array_abs_insert.
Qed.
