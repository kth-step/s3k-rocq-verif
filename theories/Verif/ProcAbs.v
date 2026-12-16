From stdpp Require Import prelude.
From compcert Require Import Integers.
From BarocqComp Require Import Intop.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util proc.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Wp Abs Gen.
From S3K.Verif Require Import AbsTactics Bits Config.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Abstraction of process control blocks

The registers and the state flags are words in both the specification and the
implementation, and are kept as they are. The trap state ([types_proc_t_trap],
for the exception handling extension) and the stored identifier
([types_proc_t_pid]) have no counterpart in the specification. *)

(** ** PMP configuration

The implementation stores the configuration bytes of the eight PMP entries in
one word, entry [i] in byte [i]; the specification stores them with the
addresses, one [pmpconf_t] per entry. *)

Definition pmp_abs (p : Types_pmp_t) : pmp_t :=
  imap (fun i a => {| wpmp_conf := byte_at p.(types_pmp_t_cfg) i; wpmp_addr := a |})
    p.(types_pmp_t_addr).

Lemma pmp_abs_length p : length (pmp_abs p) = length p.(types_pmp_t_addr).
Proof. apply length_imap. Qed.

Lemma pmp_abs_lookup p i :
  pmp_abs p !! i =
  (fun a => {| wpmp_conf := byte_at p.(types_pmp_t_cfg) i; wpmp_addr := a |})
    <$> p.(types_pmp_t_addr) !! i.
Proof. unfold pmp_abs. unfold_defs; by rewrite list_lookup_imap. Qed.

(** Setting entry [j], as [Proc_pmp_set] does: its address, and its
configuration byte to the low byte of [b]. *)
Lemma pmp_abs_set p j a b :
  length p.(types_pmp_t_addr) <= 8 -> j < 8 ->
  pmp_abs (p <| types_pmp_t_addr := <[j := a]> p.(types_pmp_t_addr) |>
             <| types_pmp_t_cfg := Int64.or (Int64.and p.(types_pmp_t_cfg) (Int64.not (byte_mask j)))
                  (Int64.shl (Int64.and b (Int64.repr 255)) (Int64.repr (8 * Z.of_nat j))) |>) =
  <[j := {| wpmp_conf := int64_to_byte b; wpmp_addr := a |}]> (pmp_abs p).
Proof.
  intros Hlen Hj. apply list_eq; intros i.
  rewrite !pmp_abs_lookup. barocq_simpl "records" goal.
  setoid_rewrite list_lookup_insert. rewrite pmp_abs_length, pmp_abs_lookup.
  case_decide as Hc.
  - destruct Hc as [-> ?]. cbn. rewrite byte_at_set, decide_True by lia. done.
  - destruct (types_pmp_t_addr p !! i) eqn:Hi; [|done]. cbn. apply lookup_lt_Some in Hi.
    rewrite byte_at_set by lia. rewrite decide_False; [done|]. intros ->. apply Hc. lia.
Qed.

(** Clearing entry [j], as [Proc_pmp_clear] does. *)
Lemma pmp_abs_clear p j :
  length p.(types_pmp_t_addr) <= 8 -> j < 8 ->
  pmp_abs (p <| types_pmp_t_addr := <[j := Int64.repr 0]> p.(types_pmp_t_addr) |>
             <| types_pmp_t_cfg := Int64.and p.(types_pmp_t_cfg) (Int64.not (byte_mask j)) |>) =
  <[j := pmpconf_zero]> (pmp_abs p).
Proof.
  intros Hlen Hj. apply list_eq; intros i.
  rewrite !pmp_abs_lookup. barocq_simpl "records" goal.
  setoid_rewrite list_lookup_insert. rewrite pmp_abs_length, pmp_abs_lookup.
  case_decide as Hc.
  - destruct Hc as [-> ?]. cbn. rewrite byte_at_clear, decide_True by lia. done.
  - destruct (types_pmp_t_addr p !! i) eqn:Hi; [|done]. cbn. apply lookup_lt_Some in Hi.
    rewrite byte_at_clear by lia. rewrite decide_False; [done|]. intros ->. apply Hc. lia.
Qed.

(** Entry [j] is set, as [Proc_pmp_is_set] tests it, iff the specification
sees a configuration there ([proc_pmp_get]). *)
Lemma pmp_abs_is_set p j :
  j < length p.(types_pmp_t_addr) -> length p.(types_pmp_t_addr) <= 8 ->
  bool_decide (Int64.and (Int64.shru p.(types_pmp_t_cfg) (Int64.repr (8 * Z.of_nat j)))
                         (Int64.repr 255) <> Int64.repr 0) =
  bool_decide (is_Some (pmp_abs p !! j ≫= pmpconf_view)).
Proof.
  intros Hj Hlen. rewrite bool_decide_not, pmp_abs_lookup.
  destruct (lookup_lt_is_Some_2 _ _ Hj) as [a ->]. cbn. unfold pmpconf_view. cbn.
  change (Int64.repr 0) with Int64.zero.
  pose proof (byte_at_eq_zero p.(types_pmp_t_cfg) j) as Hz.
  destruct (decide (byte_at p.(types_pmp_t_cfg) j = Byte.zero)) as [E|E].
  - rewrite bool_decide_eq_true_2 by (by apply Hz). rewrite bool_decide_eq_false_2; [done|].
    by intros [? ?].
  - rewrite bool_decide_eq_false_2 by (intros ?; apply E, Hz; done).
    rewrite bool_decide_eq_true_2; [done|]. by eexists.
Qed.

(** ** State flags

The specification's operations on the state word, as the word operations of
the implementation: bit [1] is busy, bit [2] is suspended. *)

Lemma proc_busy_get_word q :
  proc_busy_get q = Int64.cmpu Cne (Int64.and q.(pstate) (Int64.repr 1)) (Int64.repr 0).
Proof.
  unfold proc_busy_get, Int64.cmpu. rewrite eq_dec_bool. change (Int64.repr 0) with Int64.zero.
  by rewrite bool_decide_not.
Qed.

Lemma proc_suspend_get_word q :
  proc_suspend_get q = Int64.cmpu Cne (Int64.and q.(pstate) (Int64.repr 2)) (Int64.repr 0).
Proof.
  unfold proc_suspend_get, Int64.cmpu. rewrite eq_dec_bool. change (Int64.repr 0) with Int64.zero.
  by rewrite bool_decide_not.
Qed.

(** A process can be acquired iff neither flag is set. *)
Lemma proc_can_acquire_word q :
  Int64.eq (Int64.and q.(pstate) (Int64.or (Int64.repr 1) (Int64.repr 2))) (Int64.repr 0) =
  negb (proc_busy_get q || proc_suspend_get q).
Proof.
  rewrite proc_busy_get_word, proc_suspend_get_word. unfold Int64.cmpu.
  change (Int64.repr 0) with Int64.zero. rewrite !eq_dec_bool.
  pose proof (and_or_eq_zero q.(pstate) (Int64.repr 1) (Int64.repr 2)).
  destruct (decide (Int64.and q.(pstate) (Int64.repr 1) = Int64.zero)),
           (decide (Int64.and q.(pstate) (Int64.repr 2) = Int64.zero));
    repeat first [ rewrite bool_decide_eq_true_2 by tauto | rewrite bool_decide_eq_false_2 by tauto ];
    done.
Qed.

(** Acquiring sets the busy flag. *)
Lemma proc_busy_set_true_word q :
  proc_busy_set true q = q <| pstate := Int64.or q.(pstate) (Int64.repr 1) |>.
Proof. unfold proc_busy_set. by rewrite (or_clear_set q.(pstate)). Qed.

(** Releasing clears it. *)
Lemma proc_busy_set_false_word q :
  proc_busy_set false q = q <| pstate := Int64.and q.(pstate) (Int64.not (Int64.repr 1)) |>.
Proof. unfold proc_busy_set. by rewrite Int64.or_zero. Qed.

(** Suspending and resuming clear the suspended flag, and set it again to suspend. *)
Lemma proc_suspend_set_word b q :
  proc_suspend_set b q =
  q <| pstate := let st := Int64.and q.(pstate) (Int64.not (Int64.repr 2)) in
                 if b then Int64.or st (Int64.repr 2) else st |>.
Proof. unfold proc_suspend_set. destruct b; [done|]. by rewrite Int64.or_zero. Qed.

(** ** Registers

The registers are stored in the order of the specification ([reg_t2num]). *)

Definition reg_abs (r : Types_reg_t) : reg_t :=
  match r with
  | Types_Reg_pc => REG_PC
  | Types_Reg_ra => REG_RA
  | Types_Reg_sp => REG_SP
  | Types_Reg_gp => REG_GP
  | Types_Reg_tp => REG_TP
  | Types_Reg_t0 => REG_T0
  | Types_Reg_t1 => REG_T1
  | Types_Reg_t2 => REG_T2
  | Types_Reg_t3 => REG_T3
  | Types_Reg_t4 => REG_T4
  | Types_Reg_t5 => REG_T5
  | Types_Reg_t6 => REG_T6
  | Types_Reg_a0 => REG_A0
  | Types_Reg_a1 => REG_A1
  | Types_Reg_a2 => REG_A2
  | Types_Reg_a3 => REG_A3
  | Types_Reg_a4 => REG_A4
  | Types_Reg_a5 => REG_A5
  | Types_Reg_a6 => REG_A6
  | Types_Reg_a7 => REG_A7
  | Types_Reg_s0 => REG_S0
  | Types_Reg_s1 => REG_S1
  | Types_Reg_s2 => REG_S2
  | Types_Reg_s3 => REG_S3
  | Types_Reg_s4 => REG_S4
  | Types_Reg_s5 => REG_S5
  | Types_Reg_s6 => REG_S6
  | Types_Reg_s7 => REG_S7
  | Types_Reg_s8 => REG_S8
  | Types_Reg_s9 => REG_S9
  | Types_Reg_s10 => REG_S10
  | Types_Reg_s11 => REG_S11
  end.

Lemma reg_abs_index r : w2n (U64.of_Z (Types_reg_t_to_Z r)) = reg_t2num (reg_abs r).
Proof. by destruct r. Qed.

(** ** Processes *)

Definition proc_abs (p : Types_proc_t) : proc_t := {|
  pregs := p.(types_proc_t_regs);
  ppmp := pmp_abs p.(types_proc_t_pmp);
  pstate := p.(types_proc_t_state);
|}.

(** Projections of [proc_abs], e.g. [proc_abs_pregs], and its updates, e.g.
[proc_abs_set_types_proc_t_trap : proc_abs (p <| types_proc_t_trap := v |>) = proc_abs p]. *)
Elpi Barocq.abs "proc_abs".

(** The configuration of a PMP entry given by the configuration byte [conf]
and the address [addr] that [Proc_pmp_set] stores. *)
Definition pmpconf_of (conf addr : int64) : pmpconf_t :=
  {| wpmp_conf := int64_to_byte conf; wpmp_addr := addr |}.

(** A configuration given by its own fields, with the byte as a word. *)
Lemma pmpconf_of_eta c : pmpconf_of (byte_to_int64 c.(wpmp_conf)) c.(wpmp_addr) = c.
Proof.
  unfold pmpconf_of, int64_to_byte, byte_to_int64. destruct c as [b a]. cbn. f_equal.
  pose proof (Byte.unsigned_range b).
  rewrite Int64.unsigned_repr
    by (change Byte.modulus with 256%Z in *; change Int64.max_unsigned with 18446744073709551615%Z; lia).
  apply Byte.repr_unsigned.
Qed.
Elpi Barocq.rewrite "values" pmpconf_of_eta.

(** ** The process table

Lookups and updates of the abstract process table. *)

Lemma ptable_get_abs (procs : list Types_proc_t) p pr :
  procs !! p = Some pr -> ptable_get p (array_abs proc_abs procs) = Some (proc_abs pr).
Proof. intros Hpr. unfold ptable_get. unfold_defs; rewrite array_abs_lookup. by rewrite Hpr. Qed.

(** A process looked up comes with its abstraction ([Barocq.lookup]). *)
Elpi Barocq.lookup "ptable_get_abs".

(** An update of a process, as the abstraction of the concrete update. *)
Lemma ptable_upd_abs (procs : list Types_proc_t) p pr (f : proc_t -> proc_t) pr' :
  procs !! p = Some pr -> f (proc_abs pr) = proc_abs pr' ->
  ptable_upd p f (array_abs proc_abs procs) = Some (array_abs proc_abs (<[p := pr']> procs)).
Proof.
  intros Hpr Hf. unfold ptable_upd. rewrite (ptable_get_abs _ _ _ Hpr), Hf.
  unfold ptable_set. by rewrite array_abs_insert.
Qed.

(** The results of the primitives updating a process, as explicit updates of
the table: for reasoning about several updates of the same process. *)
Lemma ptable_reg_upd_Some p n v T T' :
  ptable_reg_upd p n v T = Some T' ->
  exists proc, ptable_get p T = Some proc /\ n < length proc.(pregs) /\
               T' = ptable_set p (proc_reg_set n v proc) T.
Proof.
  unfold ptable_reg_upd. destruct (ptable_get p T) as [proc|]; [|done].
  case_decide; [|done]. intros [= <-]. by exists proc.
Qed.

Lemma ptable_busy_upd_Some p b T T' :
  ptable_busy_upd p b T = Some T' ->
  exists proc, ptable_get p T = Some proc /\ T' = ptable_set p (proc_busy_set b proc) T.
Proof.
  unfold ptable_busy_upd, ptable_upd. destruct (ptable_get p T) as [proc|]; [|done].
  intros [= <-]. by exists proc.
Qed.
