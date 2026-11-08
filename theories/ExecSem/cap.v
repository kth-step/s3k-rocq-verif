From stdpp Require Import prelude gmap propset.
From S3K.ExecSem Require Import config proc.

Set Implicit Arguments.

(** * Capability definitions *)

Section Cap.

Variable A : Type.

(** ** Capability datatypes *)

(** A capability occupies [csize] table indices. Its first [cfree] indices form
    the unallocated prefix available for deriving children; [None] owner means
    unowned. *)
Record cap_t := mk_cap_t {
  cowner : option nat;
  cfree : nat;
  csize : nat;
  cdata : A;
}.

(** Capability table *)
Local Notation cap_table_t := (list (option cap_t)) (only parsing).

(** [None] is out of bounds; [Some None] is an empty slot. *)
Definition cap_get (l : cap_table_t) (i : nat) : option (option cap_t) :=
  l !! i.

(** Empty, out-of-bounds, and wrong-owner slots all fail authorization. *)
Definition cap_owner_get (τ : cap_table_t) (p : nat) (i : nat) : option cap_t :=
  match cap_get τ i with
  | None => None
  | Some None => None
  | Some (Some ci) => if decide (ci.(cowner) = Some p) then Some ci else None
  end.

(** Writes beyond the fixed table extent are no-ops. *)
Definition cap_set (l : cap_table_t) '(i, v) : cap_table_t :=
  <[ i := v ]> l.

Definition ctable_size (l : cap_table_t) : nat :=
  length l.

Definition cap_upd (τ : cap_table_t) '(i, v) : option cap_table_t :=
  if decide (i < ctable_size τ) then Some (cap_set τ (i, v)) else None.

Definition cap_owner (τ : cap_table_t) (p i : nat) : Prop :=
  ∃ ci, cap_get τ i = Some (Some ci) ∧ ci.(cowner) = Some p.

(** ** Well-formedness *)

(** Full and free capability ranges are half-open intervals of table indices. *)
Definition cap_range (τ : cap_table_t) (i : nat) : propset nat :=
  match cap_get τ i with
  | None => ∅
  | Some None => ∅
  | Some (Some v) => {[ j | i ≤ j ∧ j < i + v.(csize) ]}
  end.

Definition cap_frange (τ : cap_table_t) (i : nat) : propset nat :=
  match cap_get τ i with
  | None => ∅
  | Some None => ∅
  | Some (Some v) => {[ j | i ≤ j ∧ j < i + v.(cfree) ]}
  end.

Definition ctable_wf (τ : cap_table_t) (sz : nat) : Prop :=
  (* For every existing capability, 0 < cfree ≤ csize. *)
  (∀ i c, cap_get τ i = Some (Some c) → 0 < c.(cfree) ∧ c.(cfree) ≤ c.(csize)) ∧
  (* Every capability owned by a process has a valid process id. *)
  (∀ i p c, cap_get τ i = Some (Some c) ∧ c.(cowner) = Some p → p < PROC_CNT) ∧
  (* Size of cap table *)
  (ctable_size τ = sz) ∧
  (* Child indices are valid. *)
  (∀ i j, j ∈ cap_range τ i → j < ctable_size τ) ∧
  (* Every index in the range belongs to some free range. *)
  (∀ i j, j ∈ cap_range τ i → ∃ k, j ∈ cap_frange τ k) ∧
  (* Range of child is subset of parent's range. *)
  (∀ i j, j ∈ cap_range τ i → cap_range τ j ⊆ cap_range τ i) ∧
  (* No other capabilities allocated in the free range. *)
  (∀ i j, i ≠ j ∧ j ∈ cap_frange τ i → cap_get τ j = Some None).

End Cap.

Notation cap_table_t A := (list (option (cap_t A))) (only parsing).

(** ** Monitor table *)

Record mon_t := mk_mon_t {
  mpid : nat
}.

Notation mon_table_t := (cap_table_t mon_t) (only parsing).

Definition mon_get (τ : mon_table_t) (i : nat) : option nat :=
  match cap_get τ i with
  | None => None
  | Some None => None
  | Some (Some ci) => Some ci.(cdata).(mpid)
  end.

Definition mon_range (τ : mon_table_t) (i : nat) : propset nat :=
  match cap_get τ i with
  | None => ∅
  | Some None => ∅
  | Some (Some ci) => {[ ci.(cdata).(mpid) ]}
  end.

Definition mon_table_wf (τ : mon_table_t) : Prop :=
  ctable_wf τ MON_TBL_SZ ∧
  (∀ i p, p ∈ mon_range τ i → p < PROC_CNT) ∧
  (∀ i j, j ∈ cap_range τ i → mon_range τ j ⊆ mon_range τ i).

(** ** Time slice table *)

(** A time-slice capability covers a half-open slot interval on one hart. *)
Record tsl_t := mk_tsl_t {
  thart : nat;
  tbase : nat;
  tsize : nat;
  tfree : nat;
}.

Notation tsl_table_t := (cap_table_t tsl_t) (only parsing).

Definition tsl_frame (τ : tsl_table_t) (i : nat) : propset nat :=
  match cap_get τ i with
  | None => ∅
  | Some None => ∅
  | Some (Some c) => {[ j | c.(cdata).(tbase) ≤ j ∧ j < c.(cdata).(tbase) + c.(cdata).(tsize) ]}
  end.

Definition tsl_fframe (τ : tsl_table_t) (i : nat) : propset nat :=
  match cap_get τ i with
  | None => ∅
  | Some None => ∅
  | Some (Some c) => {[ j | c.(cdata).(tbase) ≤ j ∧ j < c.(cdata).(tbase) + c.(cdata).(tfree) ]}
  end.

Definition tsl_hart (τ : tsl_table_t) (i : nat) : propset nat :=
  match cap_get τ i with
  | None => ∅
  | Some None => ∅
  | Some (Some c) => {[ c.(cdata).(thart) ]}
  end.

(** Capabilities are ordered without overlap on each hart, children stay within
    their parent frame, and free frames cover every hardware time slot. *)
Definition tsl_table_wf (τ : tsl_table_t) : Prop :=
  ctable_wf τ TSL_TBL_SZ ∧
  (∀ i c, cap_get τ i = Some (Some c) →
          0 < c.(cdata).(tsize) ∧ c.(cdata).(tfree) ≤ c.(cdata).(tsize) ∧
          c.(cdata).(tbase) + c.(cdata).(tsize) ≤ TSLOT_CNT ∧ c.(cdata).(thart) < HART_CNT) ∧
  (∀ i j x y, i < j → cap_get τ i = Some (Some x) ∧ cap_get τ j = Some (Some y) →
              x.(cdata).(thart) = y.(cdata).(thart) →
              x.(cdata).(tbase) + x.(cdata).(tfree) ≤ y.(cdata).(tbase)) ∧
  (* Capabilities outside a subtree start after the whole parent frame. *)
  (∀ i j x y, i + x.(csize) ≤ j → cap_get τ i = Some (Some x) ∧ cap_get τ j = Some (Some y) →
              x.(cdata).(thart) = y.(cdata).(thart) →
              x.(cdata).(tbase) + x.(cdata).(tsize) ≤ y.(cdata).(tbase)) ∧
  (∀ i j, j ∈ cap_range τ i → tsl_hart τ j ⊆ tsl_hart τ i ∧ tsl_frame τ j ⊆ tsl_frame τ i) ∧
  (∀ h, h < HART_CNT → ∀ t, t < TSLOT_CNT → ∃ i, h ∈ tsl_hart τ i ∧ t ∈ tsl_fframe τ i).

(** ** Memory table *)

(** A memory capability carries an address range, permissions, and at most one
    process PMP slot currently realizing that authority. *)
Record mem_t := mk_mem_t {
  mbase : nat;
  msize : nat;
  mslot : option pmpreg_t;
  mperm : gset perm_t;
}.

Notation mem_table_t := (cap_table_t mem_t) (only parsing).

Definition mem_mslot (τ : mem_table_t) (i : nat) : option pmpreg_t :=
  match cap_get τ i with
  | None => None
  | Some None => None
  | Some (Some c) => c.(cdata).(mslot)
  end.

Definition mem_range (τ : mem_table_t) (i : nat) : propset (nat * perm_t) :=
  match cap_get τ i with
  | None => ∅
  | Some None => ∅
  | Some (Some c) =>
      {[ ap | c.(cdata).(mbase) ≤ ap.1 ∧ ap.1 < c.(cdata).(mbase) + c.(cdata).(msize) ∧
              ap.2 ∈ c.(cdata).(mperm) ]}
  end.

(** Memory authority narrows down the capability tree, PMP slots are unique per
    owner, and capability metadata agrees in both directions with the ptable. *)
Definition mem_table_wf (memtbl : mem_table_t) (ptable : ptable_t) : Prop :=
  ctable_wf memtbl MEM_TBL_SZ ∧
  (∀ i j, j ∈ cap_range memtbl i → mem_range memtbl j ⊆ mem_range memtbl i) ∧
  (∀ i j p r, cap_owner memtbl p i ∧ mem_mslot memtbl i = Some r ∧
              cap_owner memtbl p j ∧ mem_mslot memtbl j = Some r → i = j) ∧
  (∀ i p r,
     cap_owner memtbl p i ∧ mem_mslot memtbl i = Some r →
     ∃ conf, ptable_pmp_get p r ptable = Some conf) ∧
  (∀ p r conf,
     ptable_pmp_get p r ptable = Some conf →
     ∃ i ci pbase psize pperm,
       cap_get memtbl i = Some (Some ci) ∧ ci.(cowner) = Some p ∧
       mem_mslot memtbl i = Some r ∧ pmp_decode conf = (pperm, pbase, psize) ∧
       ci.(cdata).(mbase) ≤ pbase ∧ pbase + psize ≤ ci.(cdata).(mbase) + ci.(cdata).(msize) ∧
       pperm ⊆ ci.(cdata).(mperm)).
