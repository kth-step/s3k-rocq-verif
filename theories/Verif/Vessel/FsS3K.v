From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Intop.
From S3K.ExecSem Require Import util config cap proc sched kernel exec.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word Abs WordRel FsTactics.
From S3K.Verif Require Import ProcAbs KernelInv Config.
From S3K.Verif.Vessel Require Import Ops Vessel Abs Dabs FProc FCap FMon.

(* [S3K_ShallowR] opens [Z_scope]; the specification is stated in [nat]. *)
Local Open Scope nat_scope.

(** * The hooks of [fs_run] for S3K

Reduction of the abstract instance [ops_A] and of the specification's
records, facts of the tables and processes from the invariant [kinv_A], the
helper lemmas of [FProc.v], the access lemmas, and the finish for [op_A]. *)

(** ** Lemmas used by the hooks *)

Lemma aset_A_is_Some {A} (t : list A) i v : is_Some (t !! i) -> aset_A t i v = Some (<[i := v]> t).
Proof. intros Hs. unfold aset_A. rewrite decide_True; [done|]. by apply lookup_lt_is_Some. Qed.

Lemma mon_facts k i a :
  kinv_A k -> k.(ka_mon) !! i = Some a ->
  i + ma_csize a <= 32 /\ ma_cfree a <= ma_csize a /\ (ma_cfree a <> 0 -> ma_pid a <> 0) /\
  (ma_cfree a = 0 -> a = mk_mon_A 0 0 0 0).
Proof.
  intros Hinv Ha. pose proof (kinv_mon_wf_A _ Hinv) as Hwf.
  pose proof (dwf_range _ _ Hwf _ _ Ha) as H1. pose proof (dwf_free_le _ _ Hwf _ _ Ha) as H2.
  rewrite (dwf_len _ _ Hwf) in H1. cbn in *. split_and!; [lia | lia | |].
  - exact (Forall_lookup_1 _ _ _ _ (ra_mon_cap _ (proj1 Hinv)) Ha).
  - exact (Forall_lookup_1 _ _ _ _ (ra_mon _ (proj1 Hinv)) Ha).
Qed.

Lemma mon_child_facts k i a j b :
  kinv_A k -> k.(ka_mon) !! i = Some a -> ma_cfree a <> 0 -> ma_cfree a < ma_csize a ->
  j = i + ma_cfree a -> k.(ka_mon) !! j = Some b ->
  ma_cfree b <> 0 /\ ma_cfree a + ma_cfree b <= ma_csize a.
Proof.
  intros Hinv Ha Hnz Hlt -> Hb. exact (dwf_child _ _ (kinv_mon_wf_A _ Hinv) _ _ _ Ha Hnz Hlt Hb).
Qed.

Lemma procs_len k : kinv_A k -> length k.(ka_procs) = PROC_CNT.
Proof. intros Hinv. apply (ra_procs _ (proj1 Hinv)). Qed.

(** ** Reduction *)

(** Projections of the decoded records, for [fs_proj]. *)
Ltac fs_proj_hook ::=
  first [ fs_proj_at ka_procs
        | fs_proj_at ka_sched
        | fs_proj_at ka_tsl
        | fs_proj_at ka_mon
        | fs_proj_at ka_mem
        | fs_proj_at ka_timeout
        | fs_proj_at ka_active
        | fs_proj_at ka_reload
        | fs_proj_at ka_err
        | fs_proj_at ma_owner
        | fs_proj_at ma_cfree
        | fs_proj_at ma_csize
        | fs_proj_at ma_pid
        | fs_proj_at ta_owner
        | fs_proj_at ta_cfree
        | fs_proj_at ta_csize
        | fs_proj_at ta_hart
        | fs_proj_at ta_base
        | fs_proj_at ta_size
        | fs_proj_at ta_free
        | fs_proj_at ea_owner
        | fs_proj_at ea_cfree
        | fs_proj_at ea_csize
        | fs_proj_at ea_slot
        | fs_proj_at ea_rwx
        | fs_proj_at ea_base
        | fs_proj_at ea_size
        | fs_proj_at fa_pid
        | fs_proj_at fa_length ].


Ltac fs_tables :=
  match goal with
  | |- context [kmon_tbl (dabs ?k)] => change (kmon_tbl (dabs k)) with (dtable_abs k.(ka_mon))
  | |- context [ktsl_tbl (dabs ?k)] => change (ktsl_tbl (dabs k)) with (dtable_abs k.(ka_tsl))
  | |- context [kmem_tbl (dabs ?k)] => change (kmem_tbl (dabs k)) with (dtable_abs k.(ka_mem))
  | |- context [kptable (dabs ?k)] => change (kptable (dabs k)) with (array_abs proc_abs k.(ka_procs))
  | |- context [ctable_size (dtable_abs _)] => rewrite dtable_size
  | |- context [cap_get (dtable_abs _) _] => rewrite dtable_get
  | |- context [pregs (proc_abs _)] => rewrite proc_abs_pregs
  | |- context [dcap_abs ?d] =>
      first [ rewrite (dcap_abs_nonempty d) by (cbn; repeat fs_proj; fs_solve)
            | rewrite (dcap_abs_empty d) by (cbn; repeat fs_proj; fs_solve) ]
  end.

(** The operations of [ops_A]: the instance and its 116 projections. *)
Ltac fs_ops := progress cbn [ops_A
    aget aset ks_procs ks_set_procs ks_sched ks_set_sched ks_tsl ks_set_tsl ks_mon ks_set_mon
    ks_mem ks_set_mem ks_set_timeout ks_active ks_set_active ks_set_reload ks_err ks_set_err
    pr_state pr_set_state pr_regs pr_set_regs pr_pmp pr_set_pmp pr_trap pr_set_trap pmp_addr
    pmp_set_addr pmp_cfg pmp_set_cfg tr_tpc tr_tsp tr_epc tr_esp tr_ecause tr_eval tr_set_tpc
    tr_set_tsp tr_set_epc tr_set_esp tr_set_ecause tr_set_eval fr_pid fr_length fr_set_pid
    fr_set_length tc_owner tc_cfree tc_csize tc_hart tc_base tc_size tc_free tc_set_owner
    tc_set_cfree tc_set_csize tc_set_hart tc_set_base tc_set_size tc_set_free mc_owner
    mc_cfree mc_csize mc_pid mc_set_owner mc_set_cfree mc_set_csize mc_set_pid ec_owner
    ec_cfree ec_csize ec_slot ec_rwx ec_base ec_size ec_set_owner ec_set_cfree ec_set_csize
    ec_set_slot ec_set_rwx ec_set_base ec_set_size n_lit n_add n_sub n_mul n_ltu n_eq n_cmpu
    n_mod w_lit w_add w_and w_or w_xor w_not w_shl w_shru w_eq w_cmpu n2w w2N s_lit s_sub s_ne
    s2n n2s b_lit b2w w2b e_lit n2e e2w e_ne reg_idx sys_decode].

Ltac fs_reduce_hook ::=
  first [ fs_ops
        | progress cbn [cmp_n cowner cfree csize cdata mpid thart tbase tsize tfree mbase msize
                        mslot mperm dc_owner dc_free dc_size dc_data mon_dcap tsl_dcap mem_dcap]
        | fs_tables ].

(** ** Facts *)

Ltac fs_facts_hook ::=
  match goal with
  | Hk : kinv_A ?k |- _ =>
      lazymatch goal with _ : length k.(ka_mon) = 32 |- _ => fail | _ => idtac end;
      pose proof (dwf_len _ _ (kinv_mon_wf_A _ Hk)); pose proof (procs_len _ Hk);
      pose proof (proj1 Hk)
  | Hk : kinv_A ?k, H : ?k.(ka_mon) !! ?i = Some ?a |- _ =>
      lazymatch goal with _ : i + ma_csize a <= 32 |- _ => fail | _ => idtac end;
      destruct (mon_facts _ _ _ Hk H) as (? & ? & ? & ?)
  | Hk : kinv_A ?k, H : ?k.(ka_mon) !! ?i = Some ?a, Hnz : ma_cfree ?a <> 0 |- _ =>
      lazymatch goal with _ : id_of (ma_pid a) = _ |- _ => fail | _ => idtac end;
      destruct (kinv_mon_pid _ _ _ Hk H Hnz) as [? ?]
  | Hk : kinv_A ?k, H : ?k.(ka_mon) !! ?i = Some ?a, Hnz : ma_cfree ?a <> 0, Hlt : ma_cfree ?a < ma_csize ?a,
    Hb : ?k.(ka_mon) !! ?j = Some ?b |- _ =>
      lazymatch goal with _ : ma_cfree a + ma_cfree b <= _ |- _ => fail | _ => idtac end;
      destruct (mon_child_facts k i a j b Hk H Hnz Hlt ltac:(lia) Hb) as [? ?]
  | Hk : kinv_A ?k, H : ?k.(ka_procs) !! ?p = Some ?pr |- _ =>
      lazymatch goal with _ : length pr.(types_proc_t_regs) = _ |- _ => fail | _ => idtac end;
      destruct (proj2 (ra_procs _ (proj1 Hk)) _ _ H) as [? ?]
  (* an owner known: rewrite it *)
  | H : ?f ?a = ?o |- context [?f ?a] => is_var a; is_var o; rewrite H
  end.

(** ** Calls of process helpers

The process [pid] (one-based) of a call is a process [p] with a record [pr]
in the table of the state [k1] of the call. *)

Ltac fs_proc k1 pid cont :=
  match goal with
  | Hid : id_of pid = Some ?p, Hp : ?p < PROC_CNT |- _ =>
      let Hw := fresh "Hw" in
      assert (Hw : procs_wf k1.(ka_procs))
        by (repeat fs_proj; first [eassumption | apply ra_procs; eassumption]);
      first [ match goal with Hpr : _ !! p = Some ?pr |- _ => cont Hw Hid Hp pr Hpr end
            | let pr := fresh "pr" in let Hpr := fresh "Hpr" in
              destruct (proc_exists k1 p Hw Hp) as [pr Hpr];
              cont Hw Hid Hp pr Hpr ]
  end.

Ltac fs_call_hook ::=
  match goal with
  | |- context [Proc_is_busy_G ops_A ?k1 ?pid] =>
      fs_proc k1 pid ltac:(fun Hw Hid Hp pr Hpr => rewrite (Proc_is_busy_A k1 pid _ pr Hid Hp Hpr))
  | |- context [Proc_suspend_set_G ops_A ?k1 ?pid ?b] =>
      fs_proc k1 pid ltac:(fun Hw Hid Hp pr Hpr =>
        let P := fresh "P" in let E := fresh "E" in let U := fresh "U" in let W := fresh "W" in
        destruct (Proc_suspend_set_A k1 pid _ pr Hw Hid Hp Hpr b) as (P & E & U & W); rewrite E)
  | |- context [Proc_set_reg_idx_G ops_A ?k1 ?pid ?r ?v] =>
      fs_proc k1 pid ltac:(fun Hw Hid Hp pr Hpr =>
        let P := fresh "P" in let E := fresh "E" in let U := fresh "U" in let W := fresh "W" in
        destruct (Proc_set_reg_idx_A k1 pid _ pr Hw Hid Hp Hpr r v ltac:(fs_solve)) as (P & E & U & W);
        rewrite E)
  | |- context [aset_A ?t ?i ?v] =>
      rewrite (aset_A_is_Some t i v) by (apply lookup_lt_is_Some; rewrite ?length_insert; fs_solve)
  | H : ?l = Some _ |- context [?l] => rewrite H
  | |- context [ptable_get ?p (array_abs proc_abs ?t)] =>
      match goal with H : t !! p = Some ?pr |- _ => rewrite (ptable_get_abs _ _ _ H) end
  end.

(** ** Cases of the specification *)

Ltac fs_case_hook ::=
  match goal with
  | Hk : kinv_A ?k, Hob : id_of ?ob = Some ?oa |- context [cap_owner_get (dtable_abs (ka_mon ?k)) ?oa ?i] =>
      let Hacc := fresh "Hacc" in
      pose proof (mon_access k ob oa Hk Hob i) as Hacc;
      destruct (cap_owner_get (dtable_abs (ka_mon k)) oa i);
      [ let a := fresh "a" in let Ha := fresh "Ha" in let Hnz := fresh "Hnz" in let Ho := fresh "Ho" in
        destruct Hacc as [? (a & Ha & Hnz & Ho & ->)]
      | ]
  end.

(** ** The finish of an operation *)

Ltac fs_abs :=
  rewrite ?dabs_set_err, ?dabs_set_active, ?dabs_set_reload, ?dabs_set_timeout, ?dabs_set_mon,
    ?dabs_set_tsl, ?dabs_set_mem, ?dabs_set_sched, ?dabs_set_procs, ?dtable_insert;
  unfold cap_set;
  repeat first [ rewrite dcap_abs_empty by (cbn; repeat fs_proj; fs_solve)
               | rewrite dcap_abs_nonempty by (cbn; repeat fs_proj; fs_solve) ];
  repeat first [progress cbn [dc_owner dc_free dc_size dc_data mon_dcap tsl_dcap mem_dcap] | fs_proj];
  repeat match goal with H : ?f ?a = ?o |- context [?f ?a] => is_var a; is_var o; rewrite H end;
  repeat match goal with H : ?l = Some _ |- context [?l] => rewrite H end;
  repeat match goal with |- context [?a + (?b - ?c)] => rewrite (Nat.add_sub_assoc a b c) by fs_solve end;
  rewrite ?Nat.sub_add_distr;
  first [ reflexivity | repeat f_equal; fs_solve ].

Ltac fs_repr :=
  repeat first
    [ apply repr_A_set_err | apply repr_A_set_active | apply repr_A_set_reload
    | apply repr_A_set_timeout | apply repr_A_set_sched
    | apply repr_A_set_procs; [solve [eassumption]|]
    | apply repr_A_set_mon | apply repr_A_set_tsl | apply repr_A_set_mem
    | apply dtable_repr_insert | apply Forall_insert
    | solve [eassumption | apply ra_mon; eassumption | apply ra_mon_cap; eassumption
            | apply ra_tsl; eassumption | apply ra_mem; eassumption | apply ra_mem_cap; eassumption]
    | solve [unfold mon_repr_A; repeat (cbn || fs_proj); intros; first [fs_solve | reflexivity | exfalso; fs_solve]]
    | solve [intros; repeat match goal with |- context [@set _ _ _ _ _ ?r] => is_var r; destruct r end;
             reflexivity] ].

Ltac fs_finish_hook ::=
  lazymatch goal with |- op_A _ _ (Some _) => idtac end;
  eexists; split_and!; [reflexivity | fs_abs | fs_repr | reflexivity | reflexivity].
