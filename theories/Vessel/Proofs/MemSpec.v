From stdpp Require Import prelude propset.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Intop.
From S3K.ExecSem Require Import util config cap proc kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Abs.
From S3K.Vessel.Lib Require Import WordRel FsTactics.
From S3K.Verif Require Import Bits ProcAbs MemAbs KernelInv Config.
From S3K.Vessel.Proofs Require Import Ops Vessel Abs KernelAbs ProcSpec CapSpec FsS3K.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * Functional step: memory capabilities

The vessels of the [Mem] module at the decoded instance, against the
specification on [dabs], as in [MemSpec.v]. *)

(** ** Slots *)

Lemma lit_n32_0 : lit_n32 0 = 0. Proof. reflexivity. Qed.
Lemma lit_n32_1 : lit_n32 1 = 1. Proof. reflexivity. Qed.

Lemma sub_n32_small n m : m <= n -> n <= PMP_CNT -> sub_n32 n m = n - m.
Proof.
  intros ? ?. unfold sub_n32, mod32. change Int.modulus with 4294967296%Z.
  rewrite Z.mod_small by lia. lia.
Qed.

(** As [MemSpec.Mem_clear_slot_spec]: the PMP entry of the slot of a
capability is cleared if it has an owner and a slot. The owner is none or a
process, and the slot is a PMP entry or none. *)
Lemma Mem_clear_slot_A k o s :
  procs_wf k.(ka_procs) -> s <= PMP_CNT -> (forall p, id_of o = Some p -> p < PROC_CNT) ->
  exists procs', Mem_clear_slot_G ops_A k o s = Some (k <| ka_procs := procs' |>) /\
    ptable_pmp_try_clear (id_of o) (slot_of s) (array_abs proc_abs k.(ka_procs)) =
      Some (array_abs proc_abs procs') /\
    procs_wf procs'.
Proof.
  intros Hw Hs Ho. unfold Mem_clear_slot_G.
  cbn [ops_A n_cmpu s_ne n_lit s_lit s_sub s2n]. unfold cmp_n. rewrite lit_0, lit_n32_0, lit_n32_1.
  destruct (decide (o = 0 \/ s = 0)) as [Hz|Hnz].
  - exists k.(ka_procs). split_and!; [| | done].
    { repeat case_bool_decide; cbn [andb]; first [exfalso; lia | by destruct k]. }
    destruct Hz as [-> | ->]; [done|]. unfold slot_of. rewrite decide_True by lia.
    by destruct (id_of o).
  - rewrite !bool_decide_eq_true_2 by lia. cbn [andb]. rewrite sub_n32_small by lia.
    assert (Hid : id_of o = Some (o - 1)) by (apply id_of_Some; lia).
    pose proof (Ho _ Hid) as Hp. destruct (proc_exists _ _ Hw Hp) as [pr Hpr].
    destruct (Proc_pmp_clear_A k o (o - 1) pr Hw Hid Hp Hpr (s - 1) ltac:(lia))
      as (procs' & H1 & H2 & H3).
    exists procs'. split_and!; [exact H1 | | exact H3].
    rewrite Hid. unfold slot_of. rewrite decide_False by lia. exact H2.
Qed.

(** ** Ranges

The implementation computes the ends of ranges modulo [2^64] and guards
against their wrap-around; the specification adds numbers. They agree because
the range of a capability ends below [MEM_ADDR_LIMIT] ([mem_repr_A]). *)

Lemma MEM_ADDR_LIMIT_Z : Z.of_nat MEM_ADDR_LIMIT = 72057594037927936%Z.
Proof. unfold MEM_ADDR_LIMIT. rewrite Nat2Z.inj_pow. reflexivity. Qed.

Lemma add_n_wrap n m :
  (Z.of_nat n < Int64.modulus)%Z -> (Z.of_nat m < Int64.modulus)%Z ->
  ((Z.of_nat (n + m) < Int64.modulus)%Z /\ add_n n m = n + m) \/
  (Int64.modulus <= Z.of_nat (n + m) /\ Z.of_nat (add_n n m) = Z.of_nat (n + m) - Int64.modulus)%Z.
Proof.
  intros Hn Hm. destruct (Z.lt_ge_cases (Z.of_nat (n + m)) Int64.modulus) as [H|H].
  - left. split; [done|]. by apply add_n_small.
  - right. split; [done|]. unfold add_n, mod64.
    rewrite Z2Nat.id by (apply Z.mod_pos_bound; reflexivity).
    rewrite modulus64 in *. Z.div_mod_to_equations. lia.
Qed.

(** As [MemAbs.Mem_derivable_abs], on decoded slots. *)
Lemma Mem_derivable_A a csz base size perm :
  ea_base a + ea_size a <= MEM_ADDR_LIMIT ->
  (Z.of_nat base < Int64.modulus)%Z -> (Z.of_nat size < Int64.modulus)%Z ->
  Int64.and perm (Int64.repr 7) = perm -> Int.and (ea_rwx a) (Int.repr 7) = ea_rwx a ->
  Mem_derivable_G ops_A a csz base size perm =
  bool_decide (0 < csz /\ csz < ea_cfree a /\ 0 < size /\ ea_base a <= base /\
               base + size < ea_base a + ea_size a /\
               rwx_decode (int64_to_byte perm) ⊆ perm_abs (ea_rwx a)).
Proof.
  intros Hlim Hb Hs Hp Hq. unfold Mem_derivable_G.
  change (Mem_perm_subset_G ops_A perm (ec_rwx ops_A a)) with (Mem_perm_subset perm (ea_rwx a)).
  rewrite perm_subset_abs by done.
  cbn [ops_A n_add n_cmpu n_ltu n_lit ec_base ec_size ec_cfree]. unfold cmp_n. rewrite lit_0.
  apply Nat2Z.inj_le in Hlim. rewrite MEM_ADDR_LIMIT_Z in Hlim.
  rewrite (add_n_small (ea_base a)) by (rewrite modulus64; lia).
  rewrite <- !bool_decide_and. apply bool_decide_ext.
  generalize (rwx_decode (int64_to_byte perm) ⊆ perm_abs (ea_rwx a)). intros P.
  destruct (add_n_wrap base size Hb Hs) as [[Hlt ->]|[Hge Heq]]; rewrite modulus64 in *.
  - split; intros; intuition lia.
  - split; intros; intuition lia.
Qed.

(** As [MemAbs.Mem_valid_pmpconf_abs], on decoded slots. *)
Lemma Mem_valid_pmpconf_A a raw :
  ea_base a + ea_size a <= MEM_ADDR_LIMIT -> Int.and (ea_rwx a) (Int.repr 7) = ea_rwx a ->
  Mem_valid_pmpconf_G ops_A a raw =
  bool_decide ((pmpconf_unpack raw).(wpmp_conf) <> Byte.zero /\
               ea_base a <= w2n (Mem_napot_decode_base (Mem_pmpconf_addr raw)) /\
               w2n (Mem_napot_decode_base (Mem_pmpconf_addr raw)) +
                 w2n (Mem_napot_decode_size (Mem_pmpconf_addr raw)) <= ea_base a + ea_size a /\
               rwx_decode (pmpconf_unpack raw).(wpmp_conf) ⊆ perm_abs (ea_rwx a) /\
               (PERM_WRITE ∈ rwx_decode (pmpconf_unpack raw).(wpmp_conf) ->
                  PERM_READ ∈ rwx_decode (pmpconf_unpack raw).(wpmp_conf)) /\
               (PERM_EXEC ∈ rwx_decode (pmpconf_unpack raw).(wpmp_conf) ->
                  PERM_READ ∈ rwx_decode (pmpconf_unpack raw).(wpmp_conf))).
Proof.
  intros Hlim Hq.
  set (B := Mem_napot_decode_base (Mem_pmpconf_addr raw)).
  set (Sz := Mem_napot_decode_size (Mem_pmpconf_addr raw)).
  set (perm := Int64.and (Mem_pmpconf_byte raw) (Int64.repr 7)).
  change (Mem_valid_pmpconf_G ops_A a raw) with
    (bool_decide (ea_base a <= w2n B) && Int64.cmpu Cle B (Int64.add B Sz) &&
     bool_decide (w2n (Int64.add B Sz) <= add_n (ea_base a) (ea_size a)) &&
     Mem_perm_subset perm (ea_rwx a) && Mem_perm_valid perm)%bool.
  assert (Hp : Int64.and perm (Int64.repr 7) = perm) by (subst perm; rewrite Int64.and_assoc; reflexivity).
  assert (Hperm : rwx_decode (int64_to_byte perm) = rwx_decode (pmpconf_unpack raw).(wpmp_conf)).
  { subst perm. rewrite int64_to_byte_and, int64_to_byte_repr, pmpconf_byte_abs by lia.
    apply rwx_decode_and_7. }
  rewrite perm_subset_abs, perm_valid_abs, Hperm by done. rewrite cmpu_le_nat.
  apply Nat2Z.inj_le in Hlim. rewrite MEM_ADDR_LIMIT_Z in Hlim.
  rewrite add_n_small by (rewrite modulus64; lia).
  rewrite <- !bool_decide_and. apply bool_decide_ext.
  pose proof (pmpconf_unpack_nonzero raw).
  generalize (rwx_decode (pmpconf_unpack raw).(wpmp_conf) ⊆ perm_abs (ea_rwx a))
    (PERM_WRITE ∈ rwx_decode (pmpconf_unpack raw).(wpmp_conf) -> PERM_READ ∈ rwx_decode (pmpconf_unpack raw).(wpmp_conf))
    (PERM_EXEC ∈ rwx_decode (pmpconf_unpack raw).(wpmp_conf) -> PERM_READ ∈ rwx_decode (pmpconf_unpack raw).(wpmp_conf)).
  intros P1 P2 P3. clear Hq Hp Hperm. unfold w2n.
  destruct (unsigned_add_cases B Sz) as [[? E]|[? E]]; rewrite E;
    pose proof (Int64.unsigned_range B); pose proof (Int64.unsigned_range Sz);
    change Int64.max_unsigned with 18446744073709551615%Z in *;
    change Int64.modulus with 18446744073709551616%Z in *;
    split; intros; intuition lia.
Qed.

Section Mem.

Context (k : kstate_A) (ob oa : nat).
Hypothesis Hinv : kinv_A k.
Hypothesis Hob : id_of ob = Some oa.

Local Lemma Hwf : dtable_wf 32 k.(ka_mem).
Proof. exact (kinv_mem_wf_A _ Hinv). Qed.

Local Lemma Hrepr : repr_A k.
Proof. apply Hinv. Qed.

Lemma Mem_valid_access_A i : Mem_valid_access_G ops_A k ob i = vaccess k.(ka_mem) ob i.
Proof. reflexivity. Qed.

(** The access check, with the slot it grants access to. *)
Lemma mem_access i :
  match cap_owner_get (dtable_abs k.(ka_mem)) oa i with
  | None => Mem_valid_access_G ops_A k ob i = Some false
  | Some ci => Mem_valid_access_G ops_A k ob i = Some true /\
      exists a, k.(ka_mem) !! i = Some a /\ ea_cfree a <> 0 /\ ea_owner a = ob /\
        ci = {| cowner := id_of (ea_owner a); cfree := ea_cfree a; csize := ea_csize a;
                cdata := {| mbase := ea_base a; msize := ea_size a; mslot := slot_of (ea_slot a);
                            mperm := perm_abs (ea_rwx a) |} |}
  end.
Proof.
  rewrite Mem_valid_access_A. pose proof (vaccess_spec _ ob oa i Hwf Hob) as H.
  destruct (cap_owner_get _ _ _); [|done]. destruct H as [Hv (a & Ha & Hnz & Ho & Hc)].
  split; [done|]. exists a. split_and!; try done. rewrite dcap_abs_nonempty in Hc by done.
  by injection Hc as <-.
Qed.

(** The facts of a slot that [Mem_clear_slot] needs: its slot is a PMP entry or
none, its owner is none or a process. *)
Lemma mem_slot i a :
  k.(ka_mem) !! i = Some a ->
  mem_repr_A a /\ forall p, id_of (ea_owner a) = Some p -> p < PROC_CNT.
Proof.
  intros Ha. split; [exact (Forall_lookup_1 _ _ _ _ (ra_mem_cap _ Hrepr) Ha)|].
  intros p Hp. exact (dwf_owner _ _ Hwf _ _ p Ha Hp).
Qed.

(** Small numbers: everything about a slot is bounded by the table. *)
Lemma mem_small i a : k.(ka_mem) !! i = Some a -> i + ea_csize a <= 32 /\ ea_cfree a <= ea_csize a.
Proof.
  intros Ha. pose proof (dwf_range _ _ Hwf _ _ Ha) as H1. pose proof (dwf_free_le _ _ Hwf _ _ Ha) as H2.
  rewrite (dwf_len _ _ Hwf) in H1. cbn in *. lia.
Qed.

Local Ltac small := rewrite ?modulus64 in *; lia.

(** ** Introspection *)

Lemma Mem_introspect_check_A i j :
  match cap_owner_get (dtable_abs k.(ka_mem)) oa i with
  | None => Mem_introspect_check_G ops_A k ob i j = Some err_invalid_access
  | Some ci =>
      if decide (i <= j /\ j < i + ci.(csize))
      then Mem_introspect_check_G ops_A k ob i j = Some (err_success 0) /\ j < 32
      else Mem_introspect_check_G ops_A k ob i j = Some err_invalid_access
  end.
Proof.
  unfold Mem_introspect_check_G. pose proof (mem_access i) as Hacc.
  destruct (cap_owner_get _ oa i) as [ci|]; [|by rewrite Hacc].
  destruct Hacc as [-> (a & Ha & Hnz & Ho & ->)]. destruct (mem_small _ _ Ha) as [Hr Hle].
  cbn [Option.bind Option.ret ops_A aget ks_mem ec_csize negb n_ltu n_cmpu n_add e_lit csize].
  rewrite Ha. cbn [Option.bind Option.ret]. rewrite add_n_small by small. unfold cmp_n.
  case_decide; repeat case_bool_decide; cbn [orb]; first [split; [reflexivity | lia] | reflexivity | lia].
Qed.

(** The packed slot [j] in three words, as [exec_mem_introspect] packs its
abstraction (zero for an empty slot). *)
Lemma Mem_introspect_raw_A j a :
  k.(ka_mem) !! j = Some a ->
  Mem_introspect_raw_G ops_A k j =
    Some (match dcap_abs a with
          | None => Int64.zero
          | Some cj =>
              Int64.or (cap_header_pack
                          (match cj.(cowner) with None => Int64.zero | Some w => nat_to_int64 (S w) end)
                          (nat_to_int64 cj.(cfree)) (nat_to_int64 cj.(csize)))
                       (Int64.shl (byte_to_int64 (rwx_encode cj.(cdata).(mperm))) (Int64.repr 48))
          end).
Proof.
  intros Ha. unfold Mem_introspect_raw_G, cap_header_pack_G.
  cbn [Option.bind Option.ret ops_A aget ks_mem ec_owner ec_cfree ec_csize ec_rwx w_or w_shl w_lit n2w b2w].
  rewrite Ha. cbn [Option.bind Option.ret]. f_equal.
  destruct (decide (ea_cfree a = 0)) as [Hz|Hnz].
  - rewrite dcap_abs_empty by done.
    rewrite (Forall_lookup_1 _ _ _ _ (ra_mem _ Hrepr) Ha Hz). reflexivity.
  - rewrite dcap_abs_nonempty by done.
    pose proof (Forall_lookup_1 _ _ _ _ (ra_mem_cap _ Hrepr) Ha) as (_ & _ & Hrwx).
    destruct a as [ao af acs asl arwx ab asz]. cbn [ea_owner ea_cfree ea_csize ea_rwx] in Hnz, Hrwx |- *.
    cbn -[id_of perm_abs rwx_encode byte_to_int64 n2w_n nat_to_int64 Int64.or Int64.shl Int64.repr
          U64.of_u32].
    rewrite perm_encode_abs by done.
    assert (Ho : n2w_n ao = match id_of ao with None => Int64.zero | Some w => nat_to_int64 (S w) end).
    { unfold id_of. case_decide; [by subst|]. unfold nat_to_int64, n2w_n. do 2 f_equal. lia. }
    rewrite <- Ho. reflexivity.
Qed.

Lemma Mem_introspect_base_A j a :
  k.(ka_mem) !! j = Some a ->
  Mem_introspect_base_G ops_A k j =
    Some (match dcap_abs a with None => Int64.zero | Some cj => nat_to_int64 cj.(cdata).(mbase) end).
Proof.
  intros Ha. unfold Mem_introspect_base_G. cbn [Option.bind Option.ret ops_A aget ks_mem ec_base n2w].
  rewrite Ha. cbn [Option.bind Option.ret]. f_equal.
  destruct (decide (ea_cfree a = 0)) as [Hz|Hnz].
  - rewrite dcap_abs_empty by done. rewrite (Forall_lookup_1 _ _ _ _ (ra_mem _ Hrepr) Ha Hz). reflexivity.
  - rewrite dcap_abs_nonempty by done. reflexivity.
Qed.

Lemma Mem_introspect_size_A j a :
  k.(ka_mem) !! j = Some a ->
  Mem_introspect_size_G ops_A k j =
    Some (match dcap_abs a with None => Int64.zero | Some cj => nat_to_int64 cj.(cdata).(msize) end).
Proof.
  intros Ha. unfold Mem_introspect_size_G. cbn [Option.bind Option.ret ops_A aget ks_mem ec_size n2w].
  rewrite Ha. cbn [Option.bind Option.ret]. f_equal.
  destruct (decide (ea_cfree a = 0)) as [Hz|Hnz].
  - rewrite dcap_abs_empty by done. rewrite (Forall_lookup_1 _ _ _ _ (ra_mem _ Hrepr) Ha Hz). reflexivity.
  - rewrite dcap_abs_nonempty by done. reflexivity.
Qed.

End Mem.

(** ** The operations, by [fs_run]

The access case, the facts of memory slots, and the calls of
[Mem_clear_slot] and of the checks of derive and PMP set, for [fs_run]. *)
Ltac fs_mem_case ::=
  match goal with
  | Hk : kinv_A ?k, Hob : id_of ?ob = Some ?oa |- context [cap_owner_get (dtable_abs (ka_mem ?k)) ?oa ?i] =>
      let Hacc := fresh "Hacc" in
      pose proof (mem_access k ob oa Hk Hob i) as Hacc;
      destruct (cap_owner_get (dtable_abs (ka_mem k)) oa i);
      [ let a := fresh "a" in let Ha := fresh "Ha" in let Hnz := fresh "Hnz" in let Ho := fresh "Ho" in
        destruct Hacc as [? (a & Ha & Hnz & Ho & ->)]
      | ]
  end.

Ltac fs_mem_facts ::=
  match goal with
  | Hk : kinv_A ?k, H : ?k.(ka_mem) !! ?i = Some ?a |- _ =>
      lazymatch goal with _ : i + ea_csize a <= 32 |- _ => fail | _ => idtac end;
      destruct (mem_small _ Hk _ _ H) as [? ?]; destruct (mem_slot _ Hk _ _ H) as [(? & ? & ?) ?]
  end.

Ltac fs_mem_calls ::=
  match goal with
  | |- context [Mem_clear_slot_G ops_A ?k1 ?o ?sl] =>
      let Hw := fresh "Hw" in
      assert (Hw : procs_wf k1.(ka_procs))
        by (repeat fs_proj; first [eassumption | apply ra_procs; eassumption]);
      let P := fresh "P" in let E := fresh "E" in let U := fresh "U" in let W := fresh "W" in
      destruct (Mem_clear_slot_A k1 o sl Hw ltac:(fs_solve) ltac:(fs_solve)) as (P & E & U & W);
      rewrite E; revert U; fs_norm_fact; intros U
  | |- context [Mem_valid_pmpconf_G ops_A ?a ?raw] =>
      rewrite (Mem_valid_pmpconf_A a raw) by fs_solve
  | |- context [Mem_derivable_G ops_A ?a ?cs ?b ?sz ?perm] =>
      rewrite (Mem_derivable_A a cs b sz perm) by fs_solve
  end.

Section Ops.

Context (k : kstate_A) (ob oa : nat).
Hypothesis Hinv : kinv_A k.
Hypothesis Hob : id_of ob = Some oa.

Theorem mem_delete_A i :
  op_A k (Mem_delete_G ops_A k ob i) (exec_mem_delete (dabs k) oa i).
Proof. unfold Mem_delete_G, exec_mem_delete. fs_run. Qed.

Theorem mem_transfer_A i tb ta :
  id_of tb = Some ta ->
  op_A k (Mem_transfer_G ops_A k ob i tb) (exec_mem_transfer (dabs k) oa i ta).
Proof. intros Htb. unfold Mem_transfer_G, exec_mem_transfer. fs_run. Qed.

(** As [Verif/MemSpec.mem_revoke_spec]: the child is merged into its parent,
and the PMP entry of the child's slot is cleared in its owner. *)
Theorem mem_revoke_A i :
  op_A k (Mem_revoke_G ops_A k ob i) (exec_mem_revoke (dabs k) oa i).
Proof. unfold Mem_revoke_G, Mem_revoke_once_G, exec_mem_revoke. fs_run. Qed.

(** The child takes the last [cs] free slots of its parent, and is owned by
the caller. Its base and size come from registers, and its permissions are
three bits, as the syscall checks ([Verif/MemSpec.mem_derive_spec]). *)
Theorem mem_derive_A i cs base size perm :
  (Z.of_nat base < Int64.modulus)%Z -> (Z.of_nat size < Int64.modulus)%Z ->
  Int64.and perm (Int64.repr 7) = perm ->
  op_A k (Mem_derive_G ops_A k ob i cs base size perm)
    (exec_mem_derive (dabs k) oa i cs base size (rwx_decode (int64_to_byte perm))).
Proof. intros Hb Hs Hp. unfold Mem_derive_G, exec_mem_derive. fs_run. Qed.

(** The slot argument [reg] is at most the number of PMP entries, as the
syscall checks; zero clears the entry of the capability, and [reg] sets entry
[reg - 1] ([slot_of], as [Verif/MemSpec.mem_pmp_set_spec]). *)
Theorem mem_pmp_set_A i reg raw :
  reg <= PMP_CNT ->
  op_A k (Mem_pmp_set_G ops_A k ob i reg raw)
    (exec_mem_pmp_set (dabs k) oa i (slot_of reg) (pmpconf_unpack raw)).
Proof. intros Hreg. unfold Mem_pmp_set_G, exec_mem_pmp_set. fs_run. Qed.

End Ops.
