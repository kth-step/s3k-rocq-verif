From stdpp Require Import prelude gmap.
From compcert Require Import Integers.
From BarocqComp Require Import Intop.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util config cap proc.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Import Wp Arith Bits Abs CapAbs.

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
  cr_zero_free := eq_refl;
  cr_zero_size := eq_refl;
|}.

Notation mem_abs := (@cap_abs Types_mem_t mem_t mem_repr).
Notation mem_table_abs := (@cap_table_abs Types_mem_t mem_t mem_repr).
Notation mem_wf := (@cap_wf Types_mem_t mem_t mem_repr Config_mem_table_size).

Lemma pmp_slot_abs_zero : pmp_slot_abs Int.zero = None.
Proof. done. Qed.

(** ** PMP slots

The implementation stores the slot argument [reg] of the PMP syscalls
([0] for none, [1]-[8] for an entry) as the slot of the capability; the
specification decodes it with [word2pmpreg_opt]. *)

Lemma pmpreg_t2num_bound r : pmpreg_t2num r < 8.
Proof. destruct r; cbn; lia. Qed.

Lemma pmpreg_t2num_num2pmpreg_t n : n < PMP_CNT -> pmpreg_t2num (num2pmpreg_t n) = n.
Proof. intros Hn. do 8 (destruct n as [|n]; [done|]). unfold PMP_CNT in Hn. lia. Qed.

Lemma word2pmpreg_opt_slot (reg : int64) :
  w2n reg <= PMP_CNT -> word2pmpreg_opt reg = Some (pmp_slot_abs (U32.of_u64 reg)).
Proof.
  intros Hreg. unfold word2pmpreg_opt, pmp_slot_abs, U32.of_u64, word2pmpreg.
  pose proof (Int64.unsigned_range reg).
  rewrite Int.unsigned_repr by (unfold w2n, PMP_CNT in *; rep_lia).
  change int64_to_nat with w2n. fold (w2n reg).
  destruct (decide (reg = Int64.zero)) as [->|Hnz].
  - done.
  - assert (w2n reg <> 0) by (apply unsigned_nonzero in Hnz; unfold w2n; lia).
    rewrite w2n_sub by (change (Int64.unsigned Int64.one) with 1%Z; unfold w2n in *; lia).
    change (w2n Int64.one) with 1.
    rewrite decide_True by lia. rewrite decide_False by lia. done.
Qed.

(** The slot set by [Mem_pmp_set] (the argument [reg], one-based). *)
Lemma pmp_slot_abs_of_u64 (reg : int64) :
  0 < w2n reg <= PMP_CNT ->
  pmp_slot_abs (U32.of_u64 reg) = Some (num2pmpreg_t (w2n reg - 1)).
Proof.
  intros Hreg. unfold pmp_slot_abs, U32.of_u64.
  rewrite Int.unsigned_repr by (unfold w2n, PMP_CNT in *; rep_lia).
  change (Z.to_nat (Int64.unsigned reg)) with (w2n reg).
  rewrite decide_False by lia. done.
Qed.

(** A slot within the PMP entries is none only if it is zero. *)
Lemma pmp_slot_abs_None (s : int) :
  Z.to_nat (Int.unsigned s) <= PMP_CNT -> pmp_slot_abs s = None -> s = Int.zero.
Proof.
  unfold pmp_slot_abs. intros Hs. case_decide as Hn; [|done]. intros _.
  destruct Hn as [Hn|Hn]; [|lia]. pose proof (Int.unsigned_range s).
  rewrite <- (Int.repr_unsigned s). change Int.zero with (Int.repr 0). f_equal. lia.
Qed.

(** The test of [Mem_pmp_set] on the slot of a capability. *)
Lemma pmp_slot_abs_cmpu (s : int) :
  Z.to_nat (Int.unsigned s) <= PMP_CNT ->
  Int.cmpu Cne s (Int.repr 0) = bool_decide (is_Some (pmp_slot_abs s)).
Proof.
  intros Hs. unfold pmp_slot_abs. cbn. unfold Int.eq.
  rewrite (Int.unsigned_repr 0) by rep_lia. pose proof (Int.unsigned_range s).
  destruct (Coqlib.zeq (Int.unsigned s) 0) as [E|E]; cbn.
  - rewrite E, decide_True by lia. rewrite bool_decide_eq_false_2; [done|]. by intros [? ?].
  - rewrite decide_False by lia. rewrite bool_decide_eq_true_2; [done|]. by eexists.
Qed.

(** The slot set by [Mem_pmp_set] is a PMP entry. *)
Lemma slot_of_u64_bound (reg : int64) :
  w2n reg <= PMP_CNT -> Z.to_nat (Int.unsigned (U32.of_u64 reg)) <= PMP_CNT.
Proof.
  intros Hreg. unfold U32.of_u64.
  rewrite Int.unsigned_repr by (unfold w2n, PMP_CNT in *; rep_lia). done.
Qed.

(** The PMP entry of a slot, as [Mem_clear_slot] computes it. *)
Lemma pmp_slot_abs_index (s : int) r :
  pmp_slot_abs s = Some r ->
  s <> Int.zero /\ w2n (U64.of_u32 (Int.sub s (Int.repr 1))) = pmpreg_t2num r.
Proof.
  unfold pmp_slot_abs. case_decide as Hn; [done|]. intros [= <-].
  pose proof (Int.unsigned_range s).
  split.
  - intros ->. apply Hn. left. done.
  - unfold U64.of_u32, Int.sub, w2n.
    rewrite (Int.unsigned_repr 1) by rep_lia.
    rewrite Int.unsigned_repr by (unfold PMP_CNT in Hn; rep_lia).
    rewrite Int64.unsigned_repr by rep_lia.
    rewrite pmpreg_t2num_num2pmpreg_t by lia. lia.
Qed.

(** ** The PMP configuration word of the syscall ABI *)

Lemma pmpconf_byte_abs raw :
  int64_to_byte (Mem_pmpconf_byte raw) = (pmpconf_unpack raw).(wpmp_conf).
Proof.
  unfold Mem_pmpconf_byte, Types_pmp_MODE_NAPOT, pmpconf_unpack. cbn.
  rewrite int64_to_byte_or, int64_to_byte_and, !int64_to_byte_repr by lia. done.
Qed.

Lemma pmpconf_addr_abs raw : Mem_pmpconf_addr raw = (pmpconf_unpack raw).(wpmp_addr).
Proof. done. Qed.

(** ** Permissions

Permissions are three bits. The lemmas below are proved by enumerating their
values. *)

Lemma and_7_bound (x : int64) : Int64.and x (Int64.repr 7) = x -> (Int64.unsigned x < 8)%Z.
Proof.
  intros <-. unfold Int64.and. rewrite (Int64.unsigned_repr 7) by rep_lia.
  pose proof (Int64.unsigned_range x).
  change 7%Z with (Z.ones 3). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound (Int64.unsigned x) (2 ^ 3) ltac:(lia)).
  rewrite Int64.unsigned_repr by rep_lia. lia.
Qed.

Lemma int_and_7_bound (x : int) : Int.and x (Int.repr 7) = x -> (Int.unsigned x < 8)%Z.
Proof.
  intros <-. unfold Int.and. rewrite (Int.unsigned_repr 7) by rep_lia.
  pose proof (Int.unsigned_range x).
  change 7%Z with (Z.ones 3). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound (Int.unsigned x) (2 ^ 3) ltac:(lia)).
  rewrite Int.unsigned_repr by rep_lia. lia.
Qed.

(** The stored permissions of a derived capability ([perm as mem_perm_t]). *)
Lemma perm_abs_of_u64 perm : perm_abs (U32.of_u64 perm) = rwx_decode (int64_to_byte perm).
Proof. unfold perm_abs. by rewrite byte_of_u32_of_u64. Qed.

(** Fields of capabilities set by the code, as the abstraction reads them. *)
Lemma pmp_slot_abs_repr_0 : pmp_slot_abs (Int.repr 0) = None.
Proof. done. Qed.
Elpi Barocq.rewrite "records" perm_abs_of_u64.
Elpi Barocq.rewrite "records" pmp_slot_abs_repr_0.

Lemma perm_cases (z : Z) : (0 <= z < 8)%Z ->
  z = 0%Z \/ z = 1%Z \/ z = 2%Z \/ z = 3%Z \/ z = 4%Z \/ z = 5%Z \/ z = 6%Z \/ z = 7%Z.
Proof. lia. Qed.

Lemma perm_subset_abs perm parent :
  Int64.and perm (Int64.repr 7) = perm -> Int.and parent (Int.repr 7) = parent ->
  Mem_perm_subset perm parent = bool_decide (rwx_decode (int64_to_byte perm) ⊆ perm_abs parent).
Proof.
  intros Hp Hq. apply and_7_bound in Hp. apply int_and_7_bound in Hq.
  pose proof (Int64.unsigned_range perm). pose proof (Int.unsigned_range parent).
  rewrite <- (Int64.repr_unsigned perm), <- (Int.repr_unsigned parent).
  destruct (perm_cases (Int64.unsigned perm)) as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; [lia|..];
  destruct (perm_cases (Int.unsigned parent)) as [F|[F|[F|[F|[F|[F|[F|F]]]]]]]; try lia;
  rewrite E, F; vm_compute; reflexivity.
Qed.

(** The stored permissions of a derived capability are three bits, as the
argument is. *)
Lemma int_and_7_of_u64 perm :
  Int64.and perm (Int64.repr 7) = perm -> Int.and (U32.of_u64 perm) (Int.repr 7) = U32.of_u64 perm.
Proof.
  intros Hp. apply and_7_bound in Hp. pose proof (Int64.unsigned_range perm).
  rewrite <- (Int64.repr_unsigned perm).
  destruct (perm_cases (Int64.unsigned perm)) as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; [lia|..];
  rewrite E; reflexivity.
Qed.

Lemma perm_valid_abs perm :
  Int64.and perm (Int64.repr 7) = perm ->
  Mem_perm_valid perm =
  bool_decide ((PERM_WRITE ∈ rwx_decode (int64_to_byte perm) -> PERM_READ ∈ rwx_decode (int64_to_byte perm)) /\
               (PERM_EXEC ∈ rwx_decode (int64_to_byte perm) -> PERM_READ ∈ rwx_decode (int64_to_byte perm))).
Proof.
  intros Hp. apply and_7_bound in Hp. pose proof (Int64.unsigned_range perm).
  rewrite <- (Int64.repr_unsigned perm).
  destruct (perm_cases (Int64.unsigned perm)) as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; try lia;
  rewrite E; vm_compute; reflexivity.
Qed.

(** Introspection reports the permissions as the stored bits. *)
Lemma perm_encode_abs rwx :
  Int.and rwx (Int.repr 7) = rwx -> byte_to_int64 (rwx_encode (perm_abs rwx)) = U64.of_u32 rwx.
Proof.
  intros Hp. apply int_and_7_bound in Hp. pose proof (Int.unsigned_range rwx).
  rewrite <- (Int.repr_unsigned rwx).
  destruct (perm_cases (Int.unsigned rwx)) as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; try lia;
  rewrite E; vm_compute; reflexivity.
Qed.
