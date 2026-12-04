From stdpp Require Import prelude propset.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Intop.
From S3K.ExecSem Require Import util config cap proc kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Abs WordRel.
From S3K.Verif Require Import Bits ProcAbs MemAbs KernelInv Config.
From S3K.Verif.Vessel Require Import Ops Vessel Abs Dabs FProc FCap.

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

(** The slot argument of PMP set: zero for none, else the entry before it. *)
Lemma slot_of_Some n : n <> 0 -> n <= PMP_CNT -> slot_of n = Some (num2pmpreg_t (n - 1)).
Proof. intros ? ?. unfold slot_of. rewrite decide_False by lia. done. Qed.

Lemma n2s_small n : n <= PMP_CNT -> mod32 (Z.of_nat n) = n.
Proof.
  intros ?. unfold mod32. change Int.modulus with 4294967296%Z. unfold PMP_CNT in *.
  rewrite Z.mod_small by lia. lia.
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

Local Ltac denied := cbn [Option.bind Option.ret negb]; apply op_A_err, Hrepr.

Local Ltac mem_cbn :=
  cbn -[Mem_clear_slot_G dabs id_of slot_of perm_abs cap_set dtable_abs aset_A
        ptable_pmp_try_clear array_abs MEM_ADDR_LIMIT] in *.

(** The same on the goal only: on the context it would also unfold the
invariant. [MEM_ADDR_LIMIT] is [2 ^ 56] in [nat]: never unfold it. *)
Local Ltac mem_red :=
  cbn -[Mem_clear_slot_G dabs id_of slot_of perm_abs cap_set dtable_abs aset_A
        ptable_pmp_try_clear array_abs add_n sub_n n2w_n Int.repr MEM_ADDR_LIMIT].

(** Small numbers: everything about a slot is bounded by the table. *)
Lemma mem_small i a : k.(ka_mem) !! i = Some a -> i + ea_csize a <= 32 /\ ea_cfree a <= ea_csize a.
Proof.
  intros Ha. pose proof (dwf_range _ _ Hwf _ _ Ha) as H1. pose proof (dwf_free_le _ _ Hwf _ _ Ha) as H2.
  rewrite (dwf_len _ _ Hwf) in H1. cbn in *. lia.
Qed.

Local Ltac small := rewrite ?modulus64 in *; lia.

Theorem mem_delete_A i :
  op_A k (Mem_delete_G ops_A k ob i) (exec_mem_delete (dabs k) oa i).
Proof.
  unfold Mem_delete_G, exec_mem_delete. change (kmem_tbl (dabs k)) with (dtable_abs k.(ka_mem)).
  pose proof (mem_access i) as Hacc.
  destruct (cap_owner_get (dtable_abs k.(ka_mem)) oa i) as [ci|]; [|rewrite Hacc; denied].
  destruct Hacc as [-> (a & Ha & Hnz & Ho & ->)]. destruct (mem_slot _ _ Ha) as [(_ & Hs & _) Hown].
  rewrite Ho in Hown.
  destruct (Mem_clear_slot_A k ob (ea_slot a) (ra_procs _ Hrepr) Hs Hown) as (procs' & Hc & Hu & Hw').
  cbn [Option.bind Option.ret ops_A aget aset ks_mem ks_set_mem ks_set_err ec_slot ec_set_owner
    n_lit e_lit]. rewrite Ha. cbn [Option.bind Option.ret]. rewrite Hc. cbn [Option.bind Option.ret].
  change (kptable (dabs k)) with (array_abs proc_abs k.(ka_procs)).
  cbn [cowner cdata mslot]. rewrite Ho, Hu.
  destruct a as [ao af acs asl arwx ab asz]. mem_cbn. rewrite ka_mem_set_procs, Ha. cbn [Option.bind Option.ret].
  rewrite (aset_A_lookup _ _ (mk_mem_A ao af acs asl arwx ab asz)) by done.
  cbn [Option.bind Option.ret]. rewrite lit_0.
  eexists. split_and!; [reflexivity | | | done | done].
  - rewrite dabs_set_err, dabs_set_mem, dabs_set_procs, dtable_insert. unfold cap_set.
    rewrite dcap_abs_nonempty by (cbn; lia). reflexivity.
  - apply repr_A_set_err, repr_A_set_mem; [| | apply repr_A_set_procs; [done | apply Hrepr]].
    + apply dtable_repr_insert; [apply Hrepr | intros H; exfalso; exact (Hnz H)].
    + apply Forall_insert; [apply Hrepr|]. exact (Forall_lookup_1 _ _ _ _ (ra_mem_cap _ Hrepr) Ha).
Qed.

Theorem mem_transfer_A i tb ta :
  id_of tb = Some ta ->
  op_A k (Mem_transfer_G ops_A k ob i tb) (exec_mem_transfer (dabs k) oa i ta).
Proof.
  intros Htb. unfold Mem_transfer_G, exec_mem_transfer.
  change (kmem_tbl (dabs k)) with (dtable_abs k.(ka_mem)).
  pose proof (mem_access i) as Hacc.
  destruct (cap_owner_get (dtable_abs k.(ka_mem)) oa i) as [ci|]; [|rewrite Hacc; denied].
  destruct Hacc as [-> (a & Ha & Hnz & Ho & ->)]. destruct (mem_slot _ _ Ha) as [(_ & Hs & _) Hown].
  rewrite Ho in Hown.
  destruct (Mem_clear_slot_A k ob (ea_slot a) (ra_procs _ Hrepr) Hs Hown) as (procs' & Hc & Hu & Hw').
  cbn [Option.bind Option.ret ops_A aget aset ks_mem ks_set_mem ks_set_err ec_slot ec_set_owner
    ec_set_slot n_lit s_lit e_lit]. rewrite Ha. cbn [Option.bind Option.ret]. rewrite Hc.
  cbn [Option.bind Option.ret].
  change (kptable (dabs k)) with (array_abs proc_abs k.(ka_procs)).
  cbn [cowner cdata mslot]. rewrite Ho, Hu.
  destruct a as [ao af acs asl arwx ab asz]. mem_cbn. rewrite ka_mem_set_procs, Ha.
  cbn [Option.bind Option.ret].
  rewrite (aset_A_lookup _ _ (mk_mem_A ao af acs asl arwx ab asz)) by done.
  cbn [Option.bind Option.ret]. rewrite lit_n32_0.
  eexists. split_and!; [reflexivity | | | done | done].
  - rewrite dabs_set_err, dabs_set_mem, dabs_set_procs, dtable_insert. unfold cap_set.
    rewrite dcap_abs_nonempty by (cbn; lia). rewrite <- Htb. reflexivity.
  - apply repr_A_set_err, repr_A_set_mem; [| | apply repr_A_set_procs; [done | apply Hrepr]].
    + apply dtable_repr_insert; [apply Hrepr | intros H; exfalso; exact (Hnz H)].
    + apply Forall_insert; [apply Hrepr|].
      pose proof (Forall_lookup_1 _ _ _ _ (ra_mem_cap _ Hrepr) Ha) as Hp.
      unfold mem_repr_A in Hp |- *. cbn [ea_base ea_size ea_slot ea_rwx] in Hp.
      change (ab + asz <= MEM_ADDR_LIMIT /\ 0 <= PMP_CNT /\ Int.and arwx (Int.repr 7) = arwx).
      split_and!; [lia | lia | apply Hp].
Qed.

(** As [MemSpec.mem_revoke_spec]: the child is merged into its parent, and the
PMP entry of the child's slot is cleared in its owner. *)
Theorem mem_revoke_A i :
  op_A k (Mem_revoke_G ops_A k ob i) (exec_mem_revoke (dabs k) oa i).
Proof.
  unfold Mem_revoke_G, Mem_revoke_once_G, exec_mem_revoke.
  change (kmem_tbl (dabs k)) with (dtable_abs k.(ka_mem)).
  pose proof (mem_access i) as Hacc.
  destruct (cap_owner_get (dtable_abs k.(ka_mem)) oa i) as [ci|]; [|rewrite Hacc; denied].
  destruct Hacc as [-> (a & Ha & Hnz & Ho & ->)]. destruct (mem_small _ _ Ha) as [Hr Hle].
  cbn [Option.bind Option.ret ops_A aget aset ks_mem ks_set_mem ks_set_err ec_owner ec_slot ec_cfree
    ec_csize ec_set_owner ec_set_cfree ec_set_csize ec_set_slot ec_set_rwx ec_set_base ec_set_size
    n_lit s_lit b_lit e_lit n_ltu n_add n_sub n2e cfree csize].
  rewrite Ha. cbn [Option.bind Option.ret].
  destruct (decide (ea_cfree a < ea_csize a)) as [Hlt|Hge]; cycle 1.
  { rewrite bool_decide_eq_false_2 by done. denied. }
  destruct (lookup_lt_is_Some_2 k.(ka_mem) (i + ea_cfree a) ltac:(rewrite (dwf_len _ _ Hwf); lia))
    as [b Hb].
  destruct (dwf_child _ _ Hwf _ _ _ Ha Hnz Hlt Hb) as [Hnzb Hsum]. cbn in Hnzb, Hsum.
  destruct (mem_slot _ _ Hb) as [(_ & Hsb & _) Hownb].
  rewrite bool_decide_eq_true_2 by done. rewrite add_n_small by small. rewrite Hb.
  cbn [Option.bind Option.ret]. rewrite dtable_get, Hb. cbn [fmap option_fmap option_map].
  rewrite (dcap_abs_nonempty b) by done. rewrite (aset_A_lookup _ _ a) by done.
  cbn [Option.bind Option.ret].
  rewrite list_lookup_insert_ne by lia. rewrite Hb. cbn [Option.bind Option.ret].
  rewrite aset_A_lookup with (d := b) by (rewrite list_lookup_insert_ne by lia; done).
  cbn [Option.bind Option.ret]. rewrite lit_0, lit_n32_0.
  destruct a as [ao af acs asl arwx ab asz], b as [bo bf bcs bsl brwx bb bsz].
  cbn [ea_owner ea_cfree ea_csize ea_slot ea_rwx ea_base ea_size] in *. mem_red.
  rewrite !add_n_small by small. rewrite sub_n_small by small.
  match goal with |- context [Mem_clear_slot_G ops_A ?k1 bo bsl] =>
    destruct (Mem_clear_slot_A k1 bo bsl ltac:(exact (ra_procs _ Hrepr)) Hsb Hownb)
      as (procs' & Hc & Hu & Hw') end.
  rewrite Hc. change (kptable (dabs k)) with (array_abs proc_abs k.(ka_procs)).
  rewrite (Hu : ptable_pmp_try_clear (id_of bo) (slot_of bsl) (array_abs proc_abs k.(ka_procs)) = _).
  replace (acs - (af + bf)) with (acs - af - bf) by lia.
  eexists. split_and!; [reflexivity | | | done | done].
  - rewrite dabs_set_procs, dabs_set_err, dabs_set_mem, !dtable_insert. unfold cap_set.
    rewrite (dcap_abs_empty (mk_mem_A 0 0 0 0 (Int.repr 0) 0 0)) by done.
    rewrite dcap_abs_nonempty by (cbn; lia). reflexivity.
  - apply repr_A_set_procs; [done|]. apply repr_A_set_err, repr_A_set_mem; [| | apply Hrepr].
    + apply dtable_repr_insert; [apply dtable_repr_insert; [apply Hrepr|]|];
        cbn; intros; first [lia | done].
    + apply Forall_insert; [apply Forall_insert; [apply Hrepr|]|].
      * exact (Forall_lookup_1 _ _ _ _ (ra_mem_cap _ Hrepr) Ha).
      * unfold mem_repr_A. cbn [ea_base ea_size ea_slot ea_rwx]. split_and!; [lia | lia | reflexivity].
Qed.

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

(** ** Derive

The child takes the last [cs] free slots of its parent, and is owned by the
caller. Its base and size come from registers, and its permissions are three
bits, as the syscall checks ([MemSpec.mem_derive_spec]). *)
Theorem mem_derive_A i cs base size perm :
  (Z.of_nat base < Int64.modulus)%Z -> (Z.of_nat size < Int64.modulus)%Z ->
  Int64.and perm (Int64.repr 7) = perm ->
  op_A k (Mem_derive_G ops_A k ob i cs base size perm)
    (exec_mem_derive (dabs k) oa i cs base size (rwx_decode (int64_to_byte perm))).
Proof.
  intros Hbase Hsize Hp. unfold Mem_derive_G, exec_mem_derive.
  change (kmem_tbl (dabs k)) with (dtable_abs k.(ka_mem)).
  pose proof (mem_access i) as Hacc.
  destruct (cap_owner_get (dtable_abs k.(ka_mem)) oa i) as [ci|]; [|rewrite Hacc; denied].
  destruct Hacc as [-> (a & Ha & Hnz & Ho & ->)]. destruct (mem_small _ _ Ha) as [Hr Hle].
  destruct (mem_slot _ _ Ha) as [(Hlim & Hsl & Hrwx) _].
  rewrite dtable_size, (dwf_len _ _ Hwf).
  cbn [Option.bind Option.ret ops_A aget aset ks_mem ks_set_mem ks_set_err ec_owner ec_cfree
    ec_set_owner ec_set_cfree ec_set_csize ec_set_slot ec_set_rwx ec_set_base ec_set_size
    n_lit s_lit e_lit n_add n_sub n2e w2b cfree cdata mbase msize mperm].
  rewrite Ha. cbn [Option.bind Option.ret].
  rewrite Mem_derivable_A by done.
  destruct (decide (0 < cs /\ cs < ea_cfree a /\ 0 < size /\ ea_base a <= base /\
                    base + size < ea_base a + ea_size a /\
                    rwx_decode (int64_to_byte perm) ⊆ perm_abs (ea_rwx a))) as [Hok|Hbad]; cycle 1.
  { rewrite bool_decide_eq_false_2 by done. denied. }
  rewrite bool_decide_eq_true_2 by done. cbn [negb].
  destruct Hok as (Hc0 & Hcf & Hs0 & Hbl & Hbu & Hsub).
  rewrite decide_True by lia.
  rewrite (aset_A_lookup _ _ a) by done. cbn [Option.bind Option.ret].
  destruct (lookup_lt_is_Some_2 k.(ka_mem) (i + (ea_cfree a - cs)) ltac:(rewrite (dwf_len _ _ Hwf); lia))
    as [b Hb].
  destruct a as [ao af acs asl arwx ab asz], b as [bo bf bcs bsl brwx bb bsz].
  cbn [ea_owner ea_cfree ea_csize ea_slot ea_rwx ea_base ea_size] in *. mem_red.
  rewrite sub_n_small by small. rewrite add_n_small by small.
  rewrite list_lookup_insert_ne by lia. rewrite Hb. cbn [Option.bind Option.ret].
  rewrite aset_A_lookup with (d := mk_mem_A bo bf bcs bsl brwx bb bsz)
    by (rewrite list_lookup_insert_ne by lia; done).
  cbn [Option.bind Option.ret]. rewrite lit_n32_0. mem_red.
  replace (i + af - cs) with (i + (af - cs)) by lia.
  eexists. split_and!; [reflexivity | | | done | done].
  - rewrite dabs_set_err, dabs_set_mem, !dtable_insert. unfold cap_set.
    rewrite !dcap_abs_nonempty by (cbn; lia). mem_red.
    rewrite perm_abs_of_u64, Ho, Hob. reflexivity.
  - apply repr_A_set_err, repr_A_set_mem; [| | apply Hrepr].
    + apply dtable_repr_insert; [apply dtable_repr_insert; [apply Hrepr|]|]; cbn; intros; lia.
    + apply Forall_insert; [apply Forall_insert; [apply Hrepr|]|]; unfold mem_repr_A;
        cbn [ea_base ea_size ea_slot ea_rwx].
      * split_and!; [lia | lia | done].
      * split_and!; [lia | lia | by apply int_and_7_of_u64].
Qed.

(** ** PMP set

The slot argument [reg] is at most the number of PMP entries, as the syscall
checks; zero clears the entry of the capability, and [reg] sets entry
[reg - 1] ([slot_of], as [MemSpec.mem_pmp_set_spec]). *)
Theorem mem_pmp_set_A i reg raw :
  reg <= PMP_CNT ->
  op_A k (Mem_pmp_set_G ops_A k ob i reg raw)
    (exec_mem_pmp_set (dabs k) oa i (slot_of reg) (pmpconf_unpack raw)).
Proof.
  intros Hreg. unfold Mem_pmp_set_G, exec_mem_pmp_set.
  change (kmem_tbl (dabs k)) with (dtable_abs k.(ka_mem)).
  change (kptable (dabs k)) with (array_abs proc_abs k.(ka_procs)).
  pose proof (mem_access i) as Hacc.
  destruct (cap_owner_get (dtable_abs k.(ka_mem)) oa i) as [ci|]; [|rewrite Hacc; denied].
  destruct Hacc as [-> (a & Ha & Hnz & Ho & ->)].
  destruct (mem_slot _ _ Ha) as [(Hlim & Hsl & Hrwx) Hown]. rewrite Ho in Hown.
  pose proof (Hown _ Hob) as Hoa. pose proof (ra_procs _ Hrepr) as Hw.
  destruct (proc_exists _ _ Hw Hoa) as [pr Hpr].
  cbn [Option.bind Option.ret ops_A aget aset ks_mem ks_set_mem ks_set_err ec_slot ec_set_slot
    n_lit s_lit e_lit n_eq n_sub n2s s_ne negb cdata mslot cowner mbase msize mperm].
  rewrite Ha. cbn [Option.bind Option.ret]. rewrite lit_0, lit_n32_0.
  destruct (decide (reg = 0)) as [->|Hr0].
  - (* clear the entry *)
    rewrite bool_decide_eq_true_2 by done.
    change (slot_of 0) with (@None pmpreg_t). cbn beta iota.
    destruct (Mem_clear_slot_A k ob (ea_slot a) Hw Hsl Hown) as (procs' & Hc & Hu & Hw').
    rewrite Hc. cbn [Option.bind Option.ret]. rewrite Ho, Hu, ka_mem_set_procs, Ha.
    cbn [Option.bind Option.ret].
    destruct a as [ao af acs asl arwx ab asz]. cbn [ea_owner ea_cfree ea_csize ea_slot ea_rwx ea_base ea_size] in *.
    rewrite (aset_A_lookup _ _ (mk_mem_A ao af acs asl arwx ab asz)) by done. cbn [Option.bind Option.ret].
    eexists. split_and!; [reflexivity | | | done | done].
    + rewrite dabs_set_err, dabs_set_mem, dabs_set_procs, dtable_insert. unfold cap_set.
      rewrite dcap_abs_nonempty by (cbn; lia). mem_red. rewrite Ho. reflexivity.
    + apply repr_A_set_err, repr_A_set_mem; [| | apply repr_A_set_procs; [done | apply Hrepr]].
      * apply dtable_repr_insert; [apply Hrepr | intros H; exfalso; exact (Hnz H)].
      * apply Forall_insert; [apply Hrepr|]. unfold mem_repr_A.
        change (ab + asz <= MEM_ADDR_LIMIT /\ 0 <= PMP_CNT /\ Int.and arwx (Int.repr 7) = arwx).
        split_and!; [done | lia | done].
  - (* set entry [reg - 1] *)
    rewrite bool_decide_eq_false_2 by done. rewrite (slot_of_Some reg) by done. cbn beta iota.
    destruct (decide (ea_slot a = 0)) as [Hs0|Hs0]; cycle 1.
    { (* the capability is already in a PMP entry *)
      rewrite bool_decide_eq_true_2 by done. rewrite (slot_of_Some (ea_slot a)) by done.
      cbn beta iota. apply op_A_err, Hrepr. }
    rewrite bool_decide_eq_false_2 by tauto. rewrite Hs0. change (slot_of 0) with (@None pmpreg_t).
    cbn beta iota. rewrite lit_1, sub_n_small by small.
    rewrite (ptable_get_abs _ _ _ Hpr). cbn beta iota.
    rewrite decide_False; cycle 1.
    { cbn [proc_abs ppmp]. rewrite pmp_abs_length, pmpreg_t2num_num2pmpreg_t by lia.
      destruct Hw as [_ H]. destruct (H _ _ Hpr) as [_ ->]. lia. }
    rewrite (Proc_pmp_is_set_A k ob oa pr Hw Hob Hoa Hpr (reg - 1)) by lia.
    cbn [Option.bind Option.ret].
    destruct (proc_pmp_get (proc_abs pr) (num2pmpreg_t (reg - 1))) as [c|] eqn:Hg.
    { (* the entry is in use *)
      rewrite bool_decide_eq_true_2 by done. apply op_A_err, Hrepr. }
    rewrite bool_decide_eq_false_2 by (intros [? ?]; done).
    rewrite Mem_valid_pmpconf_A by done. rewrite pmp_decode_unpack. cbn beta iota.
    case_decide as Hok; cycle 1.
    { rewrite bool_decide_eq_false_2 by exact Hok. apply op_A_err, Hrepr. }
    rewrite bool_decide_eq_true_2 by exact Hok. cbn [negb].
    destruct (Proc_pmp_set_A k ob oa pr Hw Hob Hoa Hpr (reg - 1) (Mem_pmpconf_byte_G ops_A raw)
                (Mem_pmpconf_addr_G ops_A raw) ltac:(lia)) as (procs' & Hs & Hu & Hw').
    rewrite Hs. cbn [Option.bind Option.ret].
    assert (Hconf : pmpconf_of (Mem_pmpconf_byte_G ops_A raw) (Mem_pmpconf_addr_G ops_A raw) =
                    pmpconf_unpack raw).
    { unfold pmpconf_of. change (Mem_pmpconf_byte_G ops_A raw) with (Mem_pmpconf_byte raw).
      rewrite pmpconf_byte_abs. reflexivity. }
    rewrite Hconf in Hu. rewrite Hu, ka_mem_set_procs, Ha. cbn [Option.bind Option.ret].
    rewrite n2s_small by done.
    destruct a as [ao af acs asl arwx ab asz].
    cbn [ea_owner ea_cfree ea_csize ea_slot ea_rwx ea_base ea_size] in *.
    rewrite (aset_A_lookup _ _ (mk_mem_A ao af acs asl arwx ab asz)) by done. cbn [Option.bind Option.ret].
    eexists. split_and!; [reflexivity | | | done | done].
    + rewrite dabs_set_err, dabs_set_mem, dabs_set_procs, dtable_insert. unfold cap_set.
      rewrite dcap_abs_nonempty by (cbn; lia). mem_red. rewrite (slot_of_Some reg) by done.
      reflexivity.
    + apply repr_A_set_err, repr_A_set_mem; [| | apply repr_A_set_procs; [done | apply Hrepr]].
      * apply dtable_repr_insert; [apply Hrepr | intros H; exfalso; exact (Hnz H)].
      * apply Forall_insert; [apply Hrepr|]. unfold mem_repr_A.
        change (ab + asz <= MEM_ADDR_LIMIT /\ reg <= PMP_CNT /\ Int.and arwx (Int.repr 7) = arwx).
        split_and!; [done | done | done].
Qed.

End Mem.
