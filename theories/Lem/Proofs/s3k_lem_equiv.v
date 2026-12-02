(** * Equivalence of the Lem-generated semantics with ExecSem

    See [s3k_lem_conv.v] for the conversions [*_L] and the lemmas relating
    the data structure operations. This file proves that every executable
    operation commutes with the conversions, culminating in
    [exec_syscall_handler_L] and [exec_sched_L], and that the kernel state
    conversion is a bijection. *)

From stdpp Require Import prelude gmap.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From S3K.ExecSem Require Import util config cap proc sched kernel exec.
From S3K.Lem.Lib Require coqharness lem_bool lem_maybe lem_list.
From S3K.Lem.Semantics Require s3k_word_target s3k_config s3k_proc s3k_cap.
From S3K.Lem.Semantics Require s3k_sched s3k_kernel s3k_exec.
From S3K.Lem.Proofs Require Import s3k_lem_conv.

Import s3k_word_target.

(** ** Executable operations *)

Lemma cap_header_pack_L a b c : s3k_exec.cap_header_pack a b c = cap_header_pack a b c.
Proof. done. Qed.

Lemma err_success_L n : s3k_exec.err_success n = err_success n.
Proof. done. Qed.

#[global] Hint Rewrite cap_header_pack_L err_success_L : lemL.

Lemma exec_release_L ks p :
  s3k_exec.exec_release (kernel_L ks) p = kernel_L <$> exec_release ks p.
Proof. unfold s3k_exec.exec_release, exec_release. lsolve. Qed.

Lemma exec_mon_introspect_L ks o i j :
  s3k_exec.exec_mon_introspect (kernel_L ks) o i j = exec_mon_introspect ks o i j.
Proof. unfold s3k_exec.exec_mon_introspect, exec_mon_introspect. lsolve. Qed.

Lemma exec_mon_transfer_L ks o i t :
  s3k_exec.exec_mon_transfer (kernel_L ks) o i t = kres_L (exec_mon_transfer ks o i t).
Proof. unfold s3k_exec.exec_mon_transfer, exec_mon_transfer. lsolve. Qed.

Lemma exec_mon_derive_L ks o i n :
  s3k_exec.exec_mon_derive (kernel_L ks) o i n = kres_L <$> exec_mon_derive ks o i n.
Proof. unfold s3k_exec.exec_mon_derive, exec_mon_derive. lsolve. Qed.

Lemma exec_mon_revoke_L ks o i :
  s3k_exec.exec_mon_revoke (kernel_L ks) o i = kres_L <$> exec_mon_revoke ks o i.
Proof. unfold s3k_exec.exec_mon_revoke, exec_mon_revoke. lsolve. Qed.

Lemma exec_mon_delete_L ks o i :
  s3k_exec.exec_mon_delete (kernel_L ks) o i = kres_L (exec_mon_delete ks o i).
Proof. unfold s3k_exec.exec_mon_delete, exec_mon_delete. lsolve. Qed.

Lemma exec_tsl_introspect_L ks o i j :
  s3k_exec.exec_tsl_introspect (kernel_L ks) o i j = exec_tsl_introspect ks o i j.
Proof. unfold s3k_exec.exec_tsl_introspect, exec_tsl_introspect. lsolve. Qed.

Lemma exec_tsl_transfer_L ks o i t :
  s3k_exec.exec_tsl_transfer (kernel_L ks) o i t = kres_L (exec_tsl_transfer ks o i t).
Proof. unfold s3k_exec.exec_tsl_transfer, exec_tsl_transfer. lsolve. Qed.

Lemma exec_tsl_derive_L ks o i n m :
  s3k_exec.exec_tsl_derive (kernel_L ks) o i n m = kres_L <$> exec_tsl_derive ks o i n m.
Proof. unfold s3k_exec.exec_tsl_derive, exec_tsl_derive. lsolve. Qed.

Lemma exec_tsl_revoke_L ks o i :
  s3k_exec.exec_tsl_revoke (kernel_L ks) o i = kres_L <$> exec_tsl_revoke ks o i.
Proof. unfold s3k_exec.exec_tsl_revoke, exec_tsl_revoke. lsolve. Qed.

Lemma exec_tsl_delete_L ks o i :
  s3k_exec.exec_tsl_delete (kernel_L ks) o i = kres_L (exec_tsl_delete ks o i).
Proof. unfold s3k_exec.exec_tsl_delete, exec_tsl_delete. lsolve. Qed.

Lemma exec_mem_introspect_L ks o i j :
  s3k_exec.exec_mem_introspect (kernel_L ks) o i j = exec_mem_introspect ks o i j.
Proof. unfold s3k_exec.exec_mem_introspect, exec_mem_introspect. lsolve. Qed.

Lemma exec_mem_transfer_L ks o i t :
  s3k_exec.exec_mem_transfer (kernel_L ks) o i t = kres_L <$> exec_mem_transfer ks o i t.
Proof. unfold s3k_exec.exec_mem_transfer, exec_mem_transfer. lsolve. Qed.

Lemma exec_mem_derive_L ks o i n b s perm :
  s3k_exec.exec_mem_derive (kernel_L ks) o i n b s (perms_L perm) =
  kres_L <$> exec_mem_derive ks o i n b s perm.
Proof. unfold s3k_exec.exec_mem_derive, exec_mem_derive. lsolve. Qed.

Lemma exec_mem_revoke_L ks o i :
  s3k_exec.exec_mem_revoke (kernel_L ks) o i = kres_L <$> exec_mem_revoke ks o i.
Proof. unfold s3k_exec.exec_mem_revoke, exec_mem_revoke. lsolve. Qed.

Lemma exec_mem_delete_L ks o i :
  s3k_exec.exec_mem_delete (kernel_L ks) o i = kres_L <$> exec_mem_delete ks o i.
Proof. unfold s3k_exec.exec_mem_delete, exec_mem_delete. lsolve. Qed.

Lemma exec_mem_pmp_set_L ks o i r c :
  s3k_exec.exec_mem_pmp_set (kernel_L ks) o i (pmpreg_L <$> r) (pmpconf_L c) =
  kres_L <$> exec_mem_pmp_set ks o i r c.
Proof. unfold s3k_exec.exec_mem_pmp_set, exec_mem_pmp_set. lsolve. Qed.

Lemma exec_mon_suspend_L ks o i b :
  s3k_exec.exec_mon_suspend (kernel_L ks) o i b = kres_L <$> exec_mon_suspend ks o i b.
Proof. unfold s3k_exec.exec_mon_suspend, exec_mon_suspend. lsolve. Qed.

(** Unlike in HOL4, register reads are total on both sides, so no bound on
    [reg] is needed. *)
Lemma exec_mon_reg_get_L ks p i reg :
  s3k_exec.exec_mon_reg_get (kernel_L ks) p i reg = exec_mon_reg_get ks p i reg.
Proof. unfold s3k_exec.exec_mon_reg_get, exec_mon_reg_get. lsolve. Qed.

Lemma exec_mon_reg_set_L ks p i reg v :
  s3k_exec.exec_mon_reg_set (kernel_L ks) p i reg v = kres_L <$> exec_mon_reg_set ks p i reg v.
Proof. unfold s3k_exec.exec_mon_reg_set, exec_mon_reg_set. lsolve. Qed.

Lemma exec_trap_entry_L ks p regs :
  s3k_exec.exec_trap_entry (kernel_L ks) p regs = kernel_L <$> exec_trap_entry ks p regs.
Proof.
  unfold s3k_exec.exec_trap_entry, exec_trap_entry. simpl.
  rewrite (ptable_upd_L p (λ proc, proc <| pregs := regs |>)); [|done].
  lsolve.
Qed.

(** ** System calls *)

Lemma exec_syscall_retl_L ks p (po : option nat) b (upd upd' : list int64 → list int64) :
  (∀ l, upd' l = upd l) →
  s3k_exec.exec_syscall_retl (kernel_L ks) p po b upd' =
  sres_L <$> exec_syscall_retl ks p po b upd.
Proof.
  intros Hupd. unfold s3k_exec.exec_syscall_retl, exec_syscall_retl. simpl.
  rewrite ptable_get_L. destruct (ptable_get p (kptable ks)); simpl; [|done].
  rewrite !Hupd. lsolve.
Qed.

Lemma exec_syscall_ret1_L ks p b a0 :
  s3k_exec.exec_syscall_ret1 (kernel_L ks) p b a0 = sres_L <$> exec_syscall_ret1 ks p b a0.
Proof.
  apply exec_syscall_retl_L. intros l. by rewrite update_insert.
Qed.

Lemma exec_syscall_ret2_L ks p b a0 a1 :
  s3k_exec.exec_syscall_ret2 (kernel_L ks) p b a0 a1 =
  sres_L <$> exec_syscall_ret2 ks p b a0 a1.
Proof.
  apply exec_syscall_retl_L. intros l. by rewrite !update_insert.
Qed.

Lemma exec_syscall_ret3_L ks p b a0 a1 a2 :
  s3k_exec.exec_syscall_ret3 (kernel_L ks) p b a0 a1 a2 =
  sres_L <$> exec_syscall_ret3 ks p b a0 a1 a2.
Proof.
  apply exec_syscall_retl_L. intros l. by rewrite !update_insert.
Qed.

Lemma exec_syscall_ret4_L ks p b a0 a1 a2 a3 :
  s3k_exec.exec_syscall_ret4 (kernel_L ks) p b a0 a1 a2 a3 =
  sres_L <$> exec_syscall_ret4 ks p b a0 a1 a2 a3.
Proof.
  apply exec_syscall_retl_L. intros l. by rewrite !update_insert.
Qed.

#[global] Hint Rewrite exec_release_L exec_mon_introspect_L exec_mon_transfer_L
  exec_mon_derive_L exec_mon_revoke_L exec_mon_delete_L exec_tsl_introspect_L
  exec_tsl_transfer_L exec_tsl_derive_L exec_tsl_revoke_L exec_tsl_delete_L
  exec_mem_introspect_L exec_mem_transfer_L exec_mem_derive_L exec_mem_revoke_L
  exec_mem_delete_L exec_mem_pmp_set_L exec_mon_suspend_L exec_mon_reg_get_L
  exec_mon_reg_set_L exec_syscall_ret1_L exec_syscall_ret2_L exec_syscall_ret3_L
  exec_syscall_ret4_L : lemL.

Lemma exec_syscall_finish_L p r :
  s3k_exec.exec_syscall_finish p (kres_L <$> r) = sres_L <$> exec_syscall_finish p r.
Proof.
  unfold s3k_exec.exec_syscall_finish, exec_syscall_finish.
  destruct r as [[ks e]|]; simpl; [|done]. by apply exec_syscall_ret1_L.
Qed.

#[global] Hint Rewrite exec_syscall_finish_L : lemL.

Ltac sys_solve f g := unfold f, g; lsolve.

Lemma exec_syscall_pid_get_L ks p :
  s3k_exec.exec_syscall_pid_get (kernel_L ks) p = sres_L <$> exec_syscall_pid_get ks p.
Proof.
  unfold s3k_exec.exec_syscall_pid_get, exec_syscall_pid_get.
  rewrite <-exec_syscall_ret1_L. by rewrite Nat.add_1_r.
Qed.

Lemma exec_syscall_sync_L ks p :
  s3k_exec.exec_syscall_sync (kernel_L ks) p = sres_L <$> exec_syscall_sync ks p.
Proof. by apply exec_syscall_ret1_L. Qed.

Lemma exec_syscall_invalid_L ks p :
  s3k_exec.exec_syscall_invalid (kernel_L ks) p = sres_L <$> exec_syscall_invalid ks p.
Proof. by apply exec_syscall_ret1_L. Qed.

Lemma exec_syscall_yield_L ks p :
  s3k_exec.exec_syscall_yield (kernel_L ks) p = sres_L <$> exec_syscall_yield ks p.
Proof.
  unfold s3k_exec.exec_syscall_yield, exec_syscall_yield. rewrite exec_release_L.
  destruct (exec_release ks p); simpl; [|done].
  apply exec_syscall_retl_L. intros l. by rewrite update_insert.
Qed.

Lemma exec_syscall_mon_introspect_L ks p a b :
  s3k_exec.exec_syscall_mon_introspect (kernel_L ks) p a b =
  sres_L <$> exec_syscall_mon_introspect ks p a b.
Proof. sys_solve s3k_exec.exec_syscall_mon_introspect exec_syscall_mon_introspect. Qed.

Lemma exec_syscall_mon_grant_L ks p a b :
  s3k_exec.exec_syscall_mon_grant (kernel_L ks) p a b =
  sres_L <$> exec_syscall_mon_grant ks p a b.
Proof. sys_solve s3k_exec.exec_syscall_mon_grant exec_syscall_mon_grant. Qed.

Lemma exec_syscall_mon_delete_L ks p a :
  s3k_exec.exec_syscall_mon_delete (kernel_L ks) p a =
  sres_L <$> exec_syscall_mon_delete ks p a.
Proof. sys_solve s3k_exec.exec_syscall_mon_delete exec_syscall_mon_delete. Qed.

Lemma exec_syscall_mon_derive_L ks p a b :
  s3k_exec.exec_syscall_mon_derive (kernel_L ks) p a b =
  sres_L <$> exec_syscall_mon_derive ks p a b.
Proof. sys_solve s3k_exec.exec_syscall_mon_derive exec_syscall_mon_derive. Qed.

Lemma exec_syscall_mon_revoke_L ks p a :
  s3k_exec.exec_syscall_mon_revoke (kernel_L ks) p a =
  sres_L <$> exec_syscall_mon_revoke ks p a.
Proof. sys_solve s3k_exec.exec_syscall_mon_revoke exec_syscall_mon_revoke. Qed.

Lemma exec_syscall_mon_yield_L ks p a :
  s3k_exec.exec_syscall_mon_yield (kernel_L ks) p a =
  sres_L <$> exec_syscall_mon_yield ks p a.
Proof.
  unfold s3k_exec.exec_syscall_mon_yield, exec_syscall_mon_yield. lnorm.
  repeat (lsplit; lnorm); try done.
  all: try (apply exec_syscall_retl_L; intros ?regs; by rewrite update_insert).
  all: lfinish.
Qed.

Lemma exec_syscall_tsl_introspect_L ks p a b :
  s3k_exec.exec_syscall_tsl_introspect (kernel_L ks) p a b =
  sres_L <$> exec_syscall_tsl_introspect ks p a b.
Proof. sys_solve s3k_exec.exec_syscall_tsl_introspect exec_syscall_tsl_introspect. Qed.

Lemma exec_syscall_tsl_grant_L ks p a b :
  s3k_exec.exec_syscall_tsl_grant (kernel_L ks) p a b =
  sres_L <$> exec_syscall_tsl_grant ks p a b.
Proof. sys_solve s3k_exec.exec_syscall_tsl_grant exec_syscall_tsl_grant. Qed.

Lemma exec_syscall_tsl_delete_L ks p a :
  s3k_exec.exec_syscall_tsl_delete (kernel_L ks) p a =
  sres_L <$> exec_syscall_tsl_delete ks p a.
Proof. sys_solve s3k_exec.exec_syscall_tsl_delete exec_syscall_tsl_delete. Qed.

Lemma exec_syscall_tsl_derive_L ks p a b c :
  s3k_exec.exec_syscall_tsl_derive (kernel_L ks) p a b c =
  sres_L <$> exec_syscall_tsl_derive ks p a b c.
Proof. sys_solve s3k_exec.exec_syscall_tsl_derive exec_syscall_tsl_derive. Qed.

Lemma exec_syscall_tsl_revoke_L ks p a :
  s3k_exec.exec_syscall_tsl_revoke (kernel_L ks) p a =
  sres_L <$> exec_syscall_tsl_revoke ks p a.
Proof. sys_solve s3k_exec.exec_syscall_tsl_revoke exec_syscall_tsl_revoke. Qed.

Lemma exec_syscall_mem_introspect_L ks p a b :
  s3k_exec.exec_syscall_mem_introspect (kernel_L ks) p a b =
  sres_L <$> exec_syscall_mem_introspect ks p a b.
Proof. sys_solve s3k_exec.exec_syscall_mem_introspect exec_syscall_mem_introspect. Qed.

Lemma exec_syscall_mem_delete_L ks p a :
  s3k_exec.exec_syscall_mem_delete (kernel_L ks) p a =
  sres_L <$> exec_syscall_mem_delete ks p a.
Proof. sys_solve s3k_exec.exec_syscall_mem_delete exec_syscall_mem_delete. Qed.

Lemma exec_syscall_mem_derive_L ks p a b c d e :
  s3k_exec.exec_syscall_mem_derive (kernel_L ks) p a b c d e =
  sres_L <$> exec_syscall_mem_derive ks p a b c d e.
Proof. sys_solve s3k_exec.exec_syscall_mem_derive exec_syscall_mem_derive. Qed.

Lemma exec_syscall_mem_revoke_L ks p a :
  s3k_exec.exec_syscall_mem_revoke (kernel_L ks) p a =
  sres_L <$> exec_syscall_mem_revoke ks p a.
Proof. sys_solve s3k_exec.exec_syscall_mem_revoke exec_syscall_mem_revoke. Qed.

Lemma exec_syscall_mem_grant_L ks p a b :
  s3k_exec.exec_syscall_mem_grant (kernel_L ks) p a b =
  sres_L <$> exec_syscall_mem_grant ks p a b.
Proof. sys_solve s3k_exec.exec_syscall_mem_grant exec_syscall_mem_grant. Qed.

Lemma exec_syscall_mem_set_L ks p a b c :
  s3k_exec.exec_syscall_mem_set (kernel_L ks) p a b c =
  sres_L <$> exec_syscall_mem_set ks p a b c.
Proof. sys_solve s3k_exec.exec_syscall_mem_set exec_syscall_mem_set. Qed.

Lemma exec_syscall_mon_suspend_L ks p a b :
  s3k_exec.exec_syscall_mon_suspend (kernel_L ks) p a b =
  sres_L <$> exec_syscall_mon_suspend ks p a b.
Proof. sys_solve s3k_exec.exec_syscall_mon_suspend exec_syscall_mon_suspend. Qed.

Lemma exec_syscall_mon_reg_get_L ks p a b :
  s3k_exec.exec_syscall_mon_reg_get (kernel_L ks) p a b =
  sres_L <$> exec_syscall_mon_reg_get ks p a b.
Proof. sys_solve s3k_exec.exec_syscall_mon_reg_get exec_syscall_mon_reg_get. Qed.

Lemma exec_syscall_mon_reg_set_L ks p a b c :
  s3k_exec.exec_syscall_mon_reg_set (kernel_L ks) p a b c =
  sres_L <$> exec_syscall_mon_reg_set ks p a b c.
Proof. sys_solve s3k_exec.exec_syscall_mon_reg_set exec_syscall_mon_reg_set. Qed.

Lemma exec_syscall_mon_mem_set_L ks p a b c d :
  s3k_exec.exec_syscall_mon_mem_set (kernel_L ks) p a b c d =
  sres_L <$> exec_syscall_mon_mem_set ks p a b c d.
Proof. sys_solve s3k_exec.exec_syscall_mon_mem_set exec_syscall_mon_mem_set. Qed.

Lemma exec_syscall_decode_L w :
  s3k_exec.exec_syscall_decode w = syscall_L (exec_syscall_decode w).
Proof.
  unfold s3k_exec.exec_syscall_decode, exec_syscall_decode. unfold_words.
  generalize (Z.to_nat (Int64.unsigned w)) as n. intros n.
  do 24 (destruct n as [|n]; [reflexivity|]). reflexivity.
Qed.

(** ** Main results *)

Theorem exec_syscall_handler_L ks p :
  s3k_exec.exec_syscall_handler (kernel_L ks) p = sres_L <$> exec_syscall_handler ks p.
Proof.
  unfold s3k_exec.exec_syscall_handler, exec_syscall_handler. simpl.
  rewrite ptable_get_L. destruct (ptable_get p (kptable ks)) as [x|]; simpl; [|done].
  rewrite proc_get_args_L. destruct (proc_get_args x) as [args|]; simpl; [|done].
  rewrite exec_syscall_decode_L.
  destruct (exec_syscall_decode (args_a7 args)); simpl.
  - by apply exec_syscall_pid_get_L.
  - by apply exec_syscall_yield_L.
  - by apply exec_syscall_sync_L.
  - by apply exec_syscall_mem_introspect_L.
  - by apply exec_syscall_mem_derive_L.
  - by apply exec_syscall_mem_revoke_L.
  - by apply exec_syscall_mem_delete_L.
  - by apply exec_syscall_mem_grant_L.
  - by apply exec_syscall_tsl_introspect_L.
  - by apply exec_syscall_tsl_derive_L.
  - by apply exec_syscall_tsl_revoke_L.
  - by apply exec_syscall_tsl_delete_L.
  - by apply exec_syscall_tsl_grant_L.
  - by apply exec_syscall_mon_introspect_L.
  - by apply exec_syscall_mon_derive_L.
  - by apply exec_syscall_mon_revoke_L.
  - by apply exec_syscall_mon_delete_L.
  - by apply exec_syscall_mon_grant_L.
  - by apply exec_syscall_mem_set_L.
  - by apply exec_syscall_mon_suspend_L.
  - by apply exec_syscall_mon_yield_L.
  - by apply exec_syscall_mon_reg_get_L.
  - by apply exec_syscall_mon_reg_set_L.
  - by apply exec_syscall_mon_mem_set_L.
  - by apply exec_syscall_invalid_L.
Qed.

Theorem exec_sched_L ks h t :
  s3k_exec.exec_sched TSLOT_CNT (kernel_L ks) h t = sres_L <$> exec_sched ks h t.
Proof. unfold s3k_exec.exec_sched, exec_sched. lsolve. Qed.

Theorem exec_sched_yield_L ks p :
  s3k_exec.exec_sched_yield (kernel_L ks) p = kernel_L <$> exec_sched_yield ks p.
Proof. by apply exec_release_L. Qed.

(** ** The conversion is a bijection *)

(** Injectivity *)

#[local] Instance perms_L_inj' : Inj (=) (=) perms_L.
Proof. intros ???. by apply perms_L_inj. Qed.

#[local] Instance pmpreg_L_inj : Inj (=) (=) pmpreg_L.
Proof. by intros [] []. Qed.

#[local] Instance pmpconf_L_inj : Inj (=) (=) pmpconf_L.
Proof. intros [] [] [=]. by subst. Qed.

#[local] Instance proc_L_inj : Inj (=) (=) proc_L.
Proof. intros [] [] [= ? H ?]. apply (inj _) in H. by subst. Qed.

#[local] Instance cap_L_inj {A B} (f : A → B) : Inj (=) (=) f → Inj (=) (=) (cap_L f).
Proof. intros Hf [] [] [= ? ? ? Heq]. apply (inj f) in Heq. by subst. Qed.

#[local] Instance mon_L_inj : Inj (=) (=) mon_L.
Proof. intros [] [] [=]. by subst. Qed.

#[local] Instance tsl_L_inj : Inj (=) (=) tsl_L.
Proof. intros [] [] [=]. by subst. Qed.

#[local] Instance mem_L_inj : Inj (=) (=) mem_L.
Proof.
  intros [] [] H.
  pose proof (f_equal s3k_cap.mbase H). pose proof (f_equal s3k_cap.msize H).
  pose proof (f_equal s3k_cap.mslot H) as Hs. pose proof (f_equal s3k_cap.mperm H) as Hp.
  simpl in *. apply (inj _) in Hs. apply (inj _) in Hp. by subst.
Qed.

#[local] Instance hsched_L_inj : Inj (=) (=) hsched_L.
Proof. intros [] [] [=]. by subst. Qed.

#[local] Instance ctbl_L_inj {A B} (f : A → B) : Inj (=) (=) f → Inj (=) (=) (ctbl_L f).
Proof. intros Hf t1 t2. unfold ctbl_L. intros Heq. by apply (inj _) in Heq. Qed.

Theorem kernel_L_inj : Inj (=) (=) kernel_L.
Proof.
  intros [] [] [= H1 H2 H3 H4 H5].
  apply (inj _) in H1, H2, H3, H4, H5. by subst.
Qed.

(** Surjectivity, through an inverse conversion *)

Definition perms_M (r : s3k_proc.perm_set) : gset perm_t :=
  (if s3k_proc.perm_read r then {[ PERM_READ ]} else ∅) ∪
  (if s3k_proc.perm_write r then {[ PERM_WRITE ]} else ∅) ∪
  (if s3k_proc.perm_exec r then {[ PERM_EXEC ]} else ∅).

Definition pmpreg_M (r : s3k_proc.pmpreg_t) : pmpreg_t :=
  match r with
  | s3k_proc.PMPREG0 => PMP_REG0 | s3k_proc.PMPREG1 => PMP_REG1
  | s3k_proc.PMPREG2 => PMP_REG2 | s3k_proc.PMPREG3 => PMP_REG3
  | s3k_proc.PMPREG4 => PMP_REG4 | s3k_proc.PMPREG5 => PMP_REG5
  | s3k_proc.PMPREG6 => PMP_REG6 | s3k_proc.PMPREG7 => PMP_REG7
  end.

Definition pmpconf_M (c : s3k_proc.pmpconf_t) : pmpconf_t :=
  {| wpmp_conf := s3k_proc.wpmp_conf c; wpmp_addr := s3k_proc.wpmp_addr c |}.

Definition proc_M (p : s3k_proc.proc_t) : proc_t :=
  {| pregs := s3k_proc.pregs p; ppmp := pmpconf_M <$> s3k_proc.ppmp p;
     pstate := s3k_proc.pstate p |}.

Definition cap_M {A B} (f : A → B) (c : s3k_cap.cap_t A) : cap_t B :=
  {| cowner := s3k_cap.cowner c; cfree := s3k_cap.cfree c; csize := s3k_cap.csize c;
     cdata := f (s3k_cap.cdata c) |}.

Definition mon_M (m : s3k_cap.mon_t) : mon_t := {| mpid := s3k_cap.mpid m |}.

Definition tsl_M (d : s3k_cap.tsl_t) : tsl_t :=
  {| thart := s3k_cap.thart d; tbase := s3k_cap.tbase d; tsize := s3k_cap.tsize d;
     tfree := s3k_cap.tfree d |}.

Definition mem_M (d : s3k_cap.mem_t) : mem_t :=
  {| mbase := s3k_cap.mbase d; msize := s3k_cap.msize d;
     mslot := pmpreg_M <$> s3k_cap.mslot d; mperm := perms_M (s3k_cap.mperm d) |}.

Definition hsched_M (h : s3k_sched.hsched_t) : hsched_t :=
  match h with s3k_sched.HSched l => HSched l end.

Definition kernel_M (k : s3k_kernel.kernel_t) : kernel_t :=
  {| kptable := proc_M <$> s3k_kernel.kptable k;
     ktsl_tbl := fmap (M:=option) (cap_M tsl_M) <$> s3k_kernel.ktsl_tbl k;
     kmon_tbl := fmap (M:=option) (cap_M mon_M) <$> s3k_kernel.kmon_tbl k;
     kmem_tbl := fmap (M:=option) (cap_M mem_M) <$> s3k_kernel.kmem_tbl k;
     ksched := hsched_M <$> s3k_kernel.ksched k |}.

Lemma list_fmap_cancel {A B} (f : A → B) (g : B → A) (l : list B) :
  (∀ x, f (g x) = x) → f <$> (g <$> l) = l.
Proof. intros H. induction l; simpl; by f_equal. Qed.

Lemma option_fmap_cancel {A B} (f : A → B) (g : B → A) (o : option B) :
  (∀ x, f (g x) = x) → f <$> (g <$> o) = o.
Proof. intros H. destruct o; simpl; by f_equal. Qed.

Lemma perms_L_M r : perms_L (perms_M r) = r.
Proof.
  Transparent perms_L.
  destruct r as [[] [] []]; unfold perms_L, perms_M; simpl; f_equal;
    apply bool_decide_ext || idtac; set_solver.
  Opaque perms_L.
Qed.

Theorem kernel_L_M k : kernel_L (kernel_M k) = k.
Proof.
  destruct k as [pt tt mt et sc]. unfold kernel_L, kernel_M, ctbl_L; simpl. f_equal.
  - apply list_fmap_cancel. intros [r p s]. unfold proc_L, proc_M; simpl. f_equal.
    apply list_fmap_cancel. by intros [].
  - apply list_fmap_cancel. intros o. apply option_fmap_cancel. by intros [? ? ? []].
  - apply list_fmap_cancel. intros o. apply option_fmap_cancel. by intros [? ? ? []].
  - apply list_fmap_cancel. intros o. apply option_fmap_cancel.
    intros [? ? ? [? ? s pm]]. unfold cap_L, cap_M, mem_L, mem_M; simpl.
    rewrite perms_L_M. do 3 f_equal. apply option_fmap_cancel. by intros [].
  - apply list_fmap_cancel. by intros [].
Qed.

Theorem kernel_L_surj : Surj (=) kernel_L.
Proof. intros k. exists (kernel_M k). by apply kernel_L_M. Qed.
