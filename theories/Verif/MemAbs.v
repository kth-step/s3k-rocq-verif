From stdpp Require Import prelude gmap.
From compcert Require Import Integers.
From BarocqComp Require Import Intop.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util config cap proc.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Wp WordZify Abs.
From S3K.Verif Require Import Bits CapAbs ProcAbs.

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

(** ** PMP slots

The implementation stores the slot argument [reg] of the PMP syscalls
([0] for none, [1]-[8] for an entry) as the slot of the capability; the
specification decodes it with [word2pmpreg_opt]. *)

Lemma pmpreg_t2num_bound r : pmpreg_t2num r < 8.
Proof. destruct r; cbn; lia. Qed.

Lemma pmpreg_t2num_num2pmpreg_t n : n < PMP_CNT -> pmpreg_t2num (num2pmpreg_t n) = n.
Proof. intros Hn. do 8 (destruct n as [|n]; [done|]). unfold PMP_CNT in Hn. lia. Qed.

Lemma num2pmpreg_t_pmpreg_t2num r : num2pmpreg_t (pmpreg_t2num r) = r.
Proof. by destruct r. Qed.

Lemma word2pmpreg_opt_slot (reg : int64) :
  w2n reg <= PMP_CNT -> word2pmpreg_opt reg = Some (pmp_slot_abs (U32.of_u64 reg)).
Proof.
  intros Hreg. unfold word2pmpreg_opt, pmp_slot_abs, U32.of_u64, word2pmpreg.
  pose proof (Int64.unsigned_range reg).
  rewrite Int.unsigned_repr by (unfold w2n, PMP_CNT in *; word_lia).
  change int64_to_nat with w2n. fold (w2n reg).
  destruct (decide (reg = Int64.zero)) as [->|Hnz].
  - done.
  - unfold PMP_CNT in *. rewrite w2n_sub by word_lia. change (w2n Int64.one) with 1.
    rewrite decide_True by word_lia. rewrite decide_False by word_lia. done.
Qed.

(** The slot of a capability given by its value: none for zero, else the
entry before it. *)
Lemma pmp_slot_abs_zero (s : int) : Int.unsigned s = 0%Z -> pmp_slot_abs s = None.
Proof. intros Hs. unfold pmp_slot_abs. rewrite Hs, decide_True by lia. done. Qed.

Lemma pmp_slot_abs_nonzero (s : int) :
  0 < Z.to_nat (Int.unsigned s) <= PMP_CNT ->
  pmp_slot_abs s = Some (num2pmpreg_t (Z.to_nat (Int.unsigned s) - 1)).
Proof. intros Hs. unfold pmp_slot_abs. rewrite decide_False by lia. done. Qed.

(** The slot set by [Mem_pmp_set] is a PMP entry. *)
Lemma slot_of_u64_bound (reg : int64) :
  w2n reg <= PMP_CNT -> Z.to_nat (Int.unsigned (U32.of_u64 reg)) <= PMP_CNT.
Proof.
  intros Hreg. unfold U32.of_u64.
  rewrite Int.unsigned_repr by (unfold w2n, PMP_CNT in *; word_lia). done.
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
    rewrite (Int.unsigned_repr 1) by word_lia.
    rewrite Int.unsigned_repr by (unfold PMP_CNT in Hn; word_lia).
    rewrite Int64.unsigned_repr by word_lia.
    rewrite pmpreg_t2num_num2pmpreg_t by lia. lia.
Qed.

(** ** The PMP configuration word of the syscall ABI *)

Lemma Mem_pmpconf_byte_conf raw :
  int64_to_byte (Mem_pmpconf_byte raw) = (pmpconf_unpack raw).(wpmp_conf).
Proof.
  unfold Mem_pmpconf_byte, Types_pmp_MODE_NAPOT, pmpconf_unpack. cbn.
  rewrite int64_to_byte_or, int64_to_byte_and, !int64_to_byte_repr by lia. done.
Qed.

Lemma Mem_pmpconf_addr_pure raw : Mem_pmpconf_addr raw = (pmpconf_unpack raw).(wpmp_addr).
Proof. done. Qed.


(** ** Permissions

Permissions are three bits. The lemmas below are proved by enumerating their
values. *)

Lemma and_7_bound (x : int64) : Int64.and x (Int64.repr 7) = x -> (Int64.unsigned x < 8)%Z.
Proof.
  intros <-. unfold Int64.and. rewrite (Int64.unsigned_repr 7) by word_lia.
  pose proof (Int64.unsigned_range x).
  change 7%Z with (Z.ones 3). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound (Int64.unsigned x) (2 ^ 3) ltac:(lia)).
  rewrite Int64.unsigned_repr by word_lia. lia.
Qed.

Lemma int_and_7_bound (x : int) : Int.and x (Int.repr 7) = x -> (Int.unsigned x < 8)%Z.
Proof.
  intros <-. unfold Int.and. rewrite (Int.unsigned_repr 7) by word_lia.
  pose proof (Int.unsigned_range x).
  change 7%Z with (Z.ones 3). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound (Int.unsigned x) (2 ^ 3) ltac:(lia)).
  rewrite Int.unsigned_repr by word_lia. lia.
Qed.

(** The stored permissions of a derived capability ([perm as mem_perm_t]). *)
Lemma perm_abs_of_u64 perm : perm_abs (U32.of_u64 perm) = rwx_decode (int64_to_byte perm).
Proof. unfold perm_abs. by rewrite byte_of_u32_of_u64. Qed.

(** Fields of capabilities set by the code, as the abstraction reads them. *)
Lemma pmp_slot_abs_repr_0 : pmp_slot_abs (Int.repr 0) = None.
Proof. done. Qed.
(* Applied after the simplification of fields of updated records ("records"),
   by [cr_unfold] and [field_norm]. *)
Elpi Barocq.rewrite "values" perm_abs_of_u64.
Elpi Barocq.rewrite "values" pmp_slot_abs_repr_0.
(* The slots of the specification, decided by the words of the code
   ([pmp_slot_abs_zero], [pmp_slot_abs_nonzero]); the argument of the PMP
   syscalls is a 64-bit word that fits in 32 bits ([u32_of_u64_nat]). *)
Elpi Barocq.rewrite "cond" pmp_slot_abs_zero.
Elpi Barocq.rewrite "cond" pmp_slot_abs_nonzero.
Elpi Barocq.rewrite "cond" u32_of_u64_nat.
Elpi Barocq.rewrite "cond" pmpreg_t2num_num2pmpreg_t.

Lemma perm_cases (z : Z) : (0 <= z < 8)%Z ->
  z = 0%Z \/ z = 1%Z \/ z = 2%Z \/ z = 3%Z \/ z = 4%Z \/ z = 5%Z \/ z = 6%Z \/ z = 7%Z.
Proof. lia. Qed.

Lemma Mem_perm_subset_pure perm parent :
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

Lemma Mem_perm_valid_pure perm :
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
Lemma perm_abs_encode rwx :
  Int.and rwx (Int.repr 7) = rwx -> byte_to_int64 (rwx_encode (perm_abs rwx)) = U64.of_u32 rwx.
Proof.
  intros Hp. apply int_and_7_bound in Hp. pose proof (Int.unsigned_range rwx).
  rewrite <- (Int.repr_unsigned rwx).
  destruct (perm_cases (Int.unsigned rwx)) as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; try lia;
  rewrite E; vm_compute; reflexivity.
Qed.

(** ** Checks of derive and PMP set

The implementation compares words, and guards against the wrap-around of the
end of a range ([cend >= base], [base <= top]); the specification compares
numbers. They agree because the range of a capability ends below
[MEM_ADDR_LIMIT] ([mem_cap_repr_wf]): a range whose end wraps does not fit in
it. *)

(** Arithmetic on the values of words, with the end of the range of the
capability [b] below [MEM_ADDR_LIMIT] ([Hlim]) and the possible wrap-around of
the sums [a + c] in the goal, an equivalence. *)
Local Ltac mem_range_arith Hlim :=
  let Hl := fresh "Hl" in
  assert (Hl : (Z.of_nat MEM_ADDR_LIMIT = 72057594037927936)%Z)
    by (unfold MEM_ADDR_LIMIT; rewrite Nat2Z.inj_pow; done);
  unfold w2n in *;
  apply Nat2Z.inj_le in Hlim; rewrite Nat2Z.inj_add, !Z2Nat.id, Hl in Hlim by apply Int64.unsigned_range;
  clear Hl;
  repeat match goal with
  | |- context[Int64.unsigned (Int64.add ?a ?c)] =>
    let H := fresh "Hadd" in
    destruct (unsigned_add_cases a c) as [[? H]|[? H]]; rewrite H; clear H
  end;
  repeat match goal with
  | |- context[Int64.unsigned ?w] =>
    lazymatch goal with
    | _ : (0 <= Int64.unsigned w < _)%Z |- _ => fail
    | _ => pose proof (Int64.unsigned_range w)
    end
  end;
  change Int64.max_unsigned with 18446744073709551615%Z in *;
  change Int64.modulus with 18446744073709551616%Z in *;
  split; intros; intuition lia.

(** The check of [Mem_derive], as the condition of [exec_mem_derive]. *)
Lemma Mem_derivable_pure b csz base size perm :
  w2n b.(types_mem_t_base) + w2n b.(types_mem_t_size) <= MEM_ADDR_LIMIT ->
  Int64.and perm (Int64.repr 7) = perm ->
  Int.and b.(types_mem_t_rwx) (Int.repr 7) = b.(types_mem_t_rwx) ->
  Mem_derivable b csz base size perm =
  bool_decide (0 < w2n csz /\ w2n csz < w2n b.(types_mem_t_cfree) /\ 0 < w2n size /\
               w2n b.(types_mem_t_base) <= w2n base /\
               w2n base + w2n size < w2n b.(types_mem_t_base) + w2n b.(types_mem_t_size) /\
               rwx_decode (int64_to_byte perm) ⊆ perm_abs b.(types_mem_t_rwx)).
Proof.
  intros Hlim Hp Hq. unfold Mem_derivable. rewrite Mem_perm_subset_pure by done.
  rewrite !cmpu_ge_nat, !cmpu_ne_eq, !eq_zero_nat, !ltu_nat.
  rewrite <- !bool_decide_not, <- !bool_decide_and. apply bool_decide_ext.
  generalize (rwx_decode (int64_to_byte perm) ⊆ perm_abs b.(types_mem_t_rwx)). intros P.
  clear Hp Hq. mem_range_arith Hlim.
Qed.

(** Runs read the check as its condition, from the invariant of the parent. *)
Elpi Barocq.rewrite "pure" Mem_derivable_pure.

(** The permissions of a PMP configuration are its three low bits. *)
Lemma rwx_decode_and_7 (c : byte) : rwx_decode (c &₈ Byte.repr 7) = rwx_decode c.
Proof. unfold rwx_decode. rewrite !Byte.and_assoc. reflexivity. Qed.

Lemma pmpconf_unpack_nonzero raw : (pmpconf_unpack raw).(wpmp_conf) <> Byte.zero.
Proof.
  cbn. intros E. apply (f_equal (fun c => Byte.testbit c 3)) in E.
  rewrite Byte.bits_or, Byte.bits_zero in E by (change Byte.zwordsize with 8%Z; lia).
  done.
Qed.

(** How the specification decodes a configuration, as the implementation does. *)
Lemma pmp_decode_unpack raw :
  pmp_decode (pmpconf_unpack raw) =
  (rwx_decode (pmpconf_unpack raw).(wpmp_conf),
   w2n (Mem_napot_decode_base (pmpconf_unpack raw).(wpmp_addr)),
   w2n (Mem_napot_decode_size (pmpconf_unpack raw).(wpmp_addr))).
Proof. done. Qed.

(* The decoding of the specification, as the check below states it once its
   words are unpacked ([Mem_pmpconf_addr_pure]). *)
Elpi Barocq.rewrite "abs" pmp_decode_unpack.

(** The check of [Mem_pmp_set], as the condition of [exec_mem_pmp_set] on the
decoded configuration. *)
Lemma Mem_valid_pmpconf_pure b raw :
  w2n b.(types_mem_t_base) + w2n b.(types_mem_t_size) <= MEM_ADDR_LIMIT ->
  Int.and b.(types_mem_t_rwx) (Int.repr 7) = b.(types_mem_t_rwx) ->
  Mem_valid_pmpconf b raw =
  bool_decide ((pmpconf_unpack raw).(wpmp_conf) <> Byte.zero /\
               w2n b.(types_mem_t_base) <= w2n (Mem_napot_decode_base (Mem_pmpconf_addr raw)) /\
               w2n (Mem_napot_decode_base (Mem_pmpconf_addr raw)) +
                 w2n (Mem_napot_decode_size (Mem_pmpconf_addr raw)) <=
                 w2n b.(types_mem_t_base) + w2n b.(types_mem_t_size) /\
               rwx_decode (pmpconf_unpack raw).(wpmp_conf) ⊆ perm_abs b.(types_mem_t_rwx) /\
               (PERM_WRITE ∈ rwx_decode (pmpconf_unpack raw).(wpmp_conf) ->
                  PERM_READ ∈ rwx_decode (pmpconf_unpack raw).(wpmp_conf)) /\
               (PERM_EXEC ∈ rwx_decode (pmpconf_unpack raw).(wpmp_conf) ->
                  PERM_READ ∈ rwx_decode (pmpconf_unpack raw).(wpmp_conf))).
Proof.
  intros Hlim Hq.
  set (pperm := rwx_decode (pmpconf_unpack raw).(wpmp_conf)).
  set (pbase := w2n (Mem_napot_decode_base (Mem_pmpconf_addr raw))).
  set (psize := w2n (Mem_napot_decode_size (Mem_pmpconf_addr raw))).
  unfold Mem_valid_pmpconf.
  (* the permissions: the three low bits of the configuration byte *)
  assert (Hp : Int64.and (Int64.and (Mem_pmpconf_byte raw) (Int64.repr 7)) (Int64.repr 7) =
               Int64.and (Mem_pmpconf_byte raw) (Int64.repr 7))
    by (rewrite Int64.and_assoc; reflexivity).
  assert (Hperm : rwx_decode (int64_to_byte (Int64.and (Mem_pmpconf_byte raw) (Int64.repr 7))) = pperm).
  { rewrite int64_to_byte_and, int64_to_byte_repr, Mem_pmpconf_byte_conf by lia.
    apply rwx_decode_and_7. }
  rewrite Mem_perm_subset_pure, Mem_perm_valid_pure, Hperm by done.
  rewrite !cmpu_le_nat. rewrite <- !bool_decide_and. apply bool_decide_ext.
  pose proof (pmpconf_unpack_nonzero raw).
  generalize (pperm ⊆ perm_abs b.(types_mem_t_rwx)) (PERM_WRITE ∈ pperm -> PERM_READ ∈ pperm)
             (PERM_EXEC ∈ pperm -> PERM_READ ∈ pperm). intros P1 P2 P3.
  subst pbase psize. clear Hq Hp Hperm.
  mem_range_arith Hlim.
Qed.

Elpi Barocq.rewrite "pure" Mem_valid_pmpconf_pure.

(** The configuration byte of the syscall ABI: it fits in a byte. *)
Lemma pmpconf_byte_bound raw : (Int64.unsigned (Mem_pmpconf_byte raw) < 256)%Z.
Proof.
  unfold Mem_pmpconf_byte. set (p := Int64.and _ (Int64.repr 7)).
  assert (Hp : (Int64.unsigned p < 8)%Z).
  { apply and_7_bound. subst p. rewrite Int64.and_assoc. reflexivity. }
  pose proof (Int64.unsigned_range p). rewrite <- (Int64.repr_unsigned p).
  destruct (perm_cases (Int64.unsigned p)) as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; [lia|..];
    rewrite E; by vm_compute.
Qed.

(** The configuration words of [Mem_pmp_set], as the specification unpacks
them: the arguments of [Proc_pmp_set] are those of [pmpconf_of] for
[pmpconf_unpack raw] ([pmpconf_of_eta]). *)
Lemma Mem_pmpconf_byte_pure raw :
  Mem_pmpconf_byte raw = byte_to_int64 (pmpconf_unpack raw).(wpmp_conf).
Proof.
  rewrite <- Mem_pmpconf_byte_conf. unfold byte_to_int64, int64_to_byte.
  pose proof (pmpconf_byte_bound raw). pose proof (Int64.unsigned_range (Mem_pmpconf_byte raw)).
  rewrite Byte.unsigned_repr by (change Byte.max_unsigned with 255%Z; lia).
  symmetry. apply Int64.repr_unsigned.
Qed.

Elpi Barocq.rewrite "pure" Mem_pmpconf_byte_pure.
Elpi Barocq.rewrite "pure" Mem_pmpconf_addr_pure.

(** A slot argument above the number of PMP entries is refused. *)
Lemma word2pmpreg_opt_large (reg : int64) :
  PMP_CNT < w2n reg -> word2pmpreg_opt reg = None.
Proof.
  intros Hreg. unfold word2pmpreg_opt, word2pmpreg. unfold PMP_CNT in *.
  rewrite decide_False by word_lia.
  change int64_to_nat with w2n. rewrite w2n_sub by word_lia. change (w2n Int64.one) with 1.
  rewrite decide_False by word_lia. done.
Qed.

Lemma slot_unsigned_repr_0 : Z.to_nat (Int.unsigned (Int.repr 0)) = 0.
Proof. done. Qed.
