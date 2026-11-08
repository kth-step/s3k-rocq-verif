From stdpp Require Import prelude.
From S3K.ExecSem Require Import config cap.

(** * Scheduler definitions *)

(** Scheduler data structure per hart *)
Inductive hsched_t := HSched : list (option nat * nat) -> hsched_t.

(** Scheduler datatype *)
Notation sched_t := (list hsched_t) (only parsing).

Definition hsched_size (h : hsched_t) : nat :=
  match h with HSched hsched => length hsched end.

Definition hsched_set (h : hsched_t) '(i, p_opt, len) : hsched_t :=
  match h with HSched hsched => HSched (<[ i := (p_opt, len) ]> hsched) end.

Definition sched_set (sched : sched_t) '(h, i, p_opt, len) : sched_t :=
  match sched !! h with
  | None => sched
  | Some hsched => <[ h := hsched_set hsched (i, p_opt, len) ]> sched
  end.

Definition hsched_get (h : hsched_t) (i : nat) : option (option nat * nat) :=
  match h with HSched hsched => hsched !! i end.

Definition sched_get (sched : sched_t) (h i : nat) : option (option nat * nat) :=
  match sched !! h with
  | None => None
  | Some hsched => hsched_get hsched i
  end.

(** Every nonempty time-slice capability has a matching base entry, and every
    nonzero schedule entry is justified by such a capability on this hart. *)
Definition hsched_wf (h : nat) (hsched : hsched_t) (tsl_tbl : tsl_table_t) : Prop :=
  hsched_size hsched = TSLOT_CNT ∧
  (∀ i ci, cap_get tsl_tbl i = Some (Some ci) ∧ ci.(cdata).(tfree) ≠ 0 ∧ ci.(cdata).(thart) = h →
           hsched_get hsched ci.(cdata).(tbase) = Some (ci.(cowner), ci.(cdata).(tfree))) ∧
  (∀ base p_opt len, hsched_get hsched base = Some (p_opt, len) ∧ len = 0 →
                     p_opt = None) ∧
  (∀ base p_opt len, hsched_get hsched base = Some (p_opt, len) ∧ len ≠ 0 →
                     ∃ i ci, cap_get tsl_tbl i = Some (Some ci) ∧ ci.(cowner) = p_opt ∧
                             ci.(cdata).(tfree) = len ∧ ci.(cdata).(tbase) = base ∧
                             ci.(cdata).(thart) = h).

(** There is exactly one well-formed per-hart schedule for each modeled hart. *)
Definition sched_wf (sched : sched_t) (tsl_tbl : tsl_table_t) : Prop :=
  length sched = HART_CNT ∧
  (∀ h hsched, sched !! h = Some hsched → hsched_wf h hsched tsl_tbl).
