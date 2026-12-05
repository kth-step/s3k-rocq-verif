From elpi.apps Require Import derive.param2.
From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Barray Intop.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require Handler.
From S3K.Verif.Lib Require Import Word Wp.
From S3K.Vessel.Lib Require Import Param WordRel.
From S3K.Vessel.Proofs Require Import Ops Vessel Conc Abs.

Import BarrayNotations.

(* [S3K_ShallowR] opens [Z_scope]. *)
Local Open Scope nat_scope.

(** * The data step

The Barocq data decodes to the abstract data ([ks_dec]): machine numbers to
their values. Every relation is the graph of a decoding, and every operation of
[ops_C] is related to the one of [ops_A] ([ops_R]). Parametricity then relates
every vessel at the two instances ([data]): the Barocq function, run on a
state, and the abstract function, run on its decoding, both fail or both
succeed, with decoded results. *)

(** ** Decoding *)

Definition frame_dec (f : Types_frame_t) : frame_A :=
  mk_frame_A (w2n f.(types_frame_t_pid)) (w2n f.(types_frame_t_length)).

Definition tsl_dec (c : Types_tsl_t) : tsl_A :=
  mk_tsl_A (w2n c.(types_tsl_t_owner)) (w2n c.(types_tsl_t_cfree)) (w2n c.(types_tsl_t_csize))
    (w2n c.(types_tsl_t_hart)) (w2n c.(types_tsl_t_base)) (w2n c.(types_tsl_t_size))
    (w2n c.(types_tsl_t_free)).

Definition mon_dec (c : Types_mon_t) : mon_A :=
  mk_mon_A (w2n c.(types_mon_t_owner)) (w2n c.(types_mon_t_cfree)) (w2n c.(types_mon_t_csize))
    (w2n c.(types_mon_t_pid)).

Definition mem_dec (c : Types_mem_t) : mem_A :=
  mk_mem_A (w2n c.(types_mem_t_owner)) (w2n c.(types_mem_t_cfree)) (w2n c.(types_mem_t_csize))
    (w2n32 c.(types_mem_t_slot)) c.(types_mem_t_rwx) (w2n c.(types_mem_t_base))
    (w2n c.(types_mem_t_size)).

Definition ks_dec (kb : Types_kstate) : kstate_A :=
  mk_kstate_A kb.(types_kstate_procs) ((fun l : list Types_frame_t => frame_dec <$> l) <$> kb.(types_kstate_sched))
    (tsl_dec <$> kb.(types_kstate_tsl_table)) (mon_dec <$> kb.(types_kstate_mon_table))
    (mem_dec <$> kb.(types_kstate_mem_table)) (w2n kb.(types_kstate_sched_timeout))
    (w2n kb.(types_kstate_active_pid)) kb.(types_kstate_reload) kb.(types_kstate_errcode).

(** ** Relations *)

Definition R_K (kb : Types_kstate) (k : kstate_A) : Type := ks_dec kb = k.
Definition R_F (f : Types_frame_t) (a : frame_A) : Type := frame_dec f = a.
Definition R_TC (c : Types_tsl_t) (a : tsl_A) : Type := tsl_dec c = a.
Definition R_MC (c : Types_mon_t) (a : mon_A) : Type := mon_dec c = a.
Definition R_EC (c : Types_mem_t) (a : mem_A) : Type := mem_dec c = a.

Lemma list_R_dec {A B} (f : A -> B) t τ :
  list_R _ _ (fun a b => f a = b) t τ -> τ = f <$> t.
Proof. apply list_R_graph_inv. by intros ? ? <-. Qed.

Lemma sched_R_dec s σ :
  list_R _ _ (list_R _ _ R_F) s σ -> σ = (fun l : list Types_frame_t => frame_dec <$> l) <$> s.
Proof. apply list_R_graph_inv. intros a b H. by apply (list_R_dec frame_dec). Qed.

(** ** The operations *)

Lemma aget_R A1 A2 (R : A1 -> A2 -> Type) t τ i n :
  list_R _ _ R t τ -> R_n64 i n -> option_R _ _ R (t.[i]) (τ !! n).
Proof.
  unfold R_n64. intros H <-. rewrite get_lookup, usize_to_nat_of_u64. by apply list_R_lookup.
Qed.

Lemma set_out_of_bounds {A} (t : list A) (i : usize) (v : A) :
  ~ usize_to_nat i < length t -> t.[i <- v] = None.
Proof.
  intros Hge. unfold set, valid_index, usize_to_nat, Barray.Zlength in *.
  rewrite Zlength_correct.
  replace (Intsize.unsigned i <? Z.of_nat (length t))%Z with false; [done|].
  symmetry. apply Z.ltb_ge. pose proof (Intsize.unsigned_range i). lia.
Qed.

Lemma aset_R A1 A2 (R : A1 -> A2 -> Type) t τ i n v w :
  list_R _ _ R t τ -> R_n64 i n -> R v w -> option_R _ _ (list_R _ _ R) (t.[i <- v]) (aset_A τ n w).
Proof.
  unfold R_n64, aset_A. intros H <- Hvw. pose proof (list_R_length _ _ _ H) as Hlen.
  case_decide.
  - rewrite set_insert, usize_to_nat_of_u64 by (rewrite usize_to_nat_of_u64; lia).
    constructor. by apply list_R_insert.
  - rewrite set_out_of_bounds by (rewrite usize_to_nat_of_u64; lia). constructor.
Qed.

Lemma reg_idx_R r r' :
  Types_reg_t_R r r' -> R_n64 (U64.of_Z (Types_reg_t_to_Z r)) (Z.to_nat (Types_reg_t_to_Z r')).
Proof. destruct 1; reflexivity. Qed.

Lemma sys_decode_R a b :
  a = b -> option_R _ _ Syscall_syscall_R (Syscall_syscall_of_Z (U64.to_Z a))
                                         (Syscall_syscall_of_Z (U64.to_Z b)).
Proof.
  intros <-. destruct (Syscall_syscall_of_Z _) as [[]|]; repeat constructor.
Qed.

Lemma n2w_R a n : R_n64 a n -> a = n2w_n n.
Proof. apply n2w_n_eq. Qed.

Lemma n2e_R a n : R_n64 a n -> I64.of_u64 a = n2w_n n.
Proof. intros H. rewrite I64_of_u64_id. by apply n2w_n_eq. Qed.

Lemma n2s_R a n : R_n64 a n -> R_n32 (U32.of_u64 a) (mod32 (Z.of_nat n)).
Proof. apply of_u64_n32_R. Qed.

Lemma list_R_eq_refl {A} (t : list A) : list_R _ _ eq t t.
Proof. induction t; by constructor. Qed.

(** Closes the relatedness of one operation: substitutes the decodings, then
applies the lemma of the operation, chosen by the shape of the goal, or
computes. *)
Local Ltac op_R :=
  intros;
  repeat match goal with
  | H : R_K _ _ |- _ => unfold R_K in H; subst
  | H : R_F _ _ |- _ => unfold R_F in H; subst
  | H : R_TC _ _ |- _ => unfold R_TC in H; subst
  | H : R_MC _ _ |- _ => unfold R_MC in H; subst
  | H : R_EC _ _ |- _ => unfold R_EC in H; subst
  | H : bool_R _ _ |- _ => apply bool_R_eq in H; subst
  | H : comparison_R _ _ |- _ => destruct H
  | H : @eq int64 _ _ |- _ => subst
  | H : @eq int _ _ |- _ => subst
  | H : @eq Types_proc_t _ _ |- _ => subst
  | H : @eq Types_pmp_t _ _ |- _ => subst
  | H : @eq Types_trap_t _ _ |- _ => subst
  | H : list_R _ _ (@eq int64) _ _ |- _ =>
      apply (list_R_dec (fun x => x)) in H; rewrite list_fmap_id in H; subst
  | H : list_R _ _ (@eq Types_proc_t) _ _ |- _ =>
      apply (list_R_dec (fun x => x)) in H; rewrite list_fmap_id in H; subst
  | H : list_R _ _ R_TC _ _ |- _ => apply (list_R_dec tsl_dec) in H; subst
  | H : list_R _ _ R_MC _ _ |- _ => apply (list_R_dec mon_dec) in H; subst
  | H : list_R _ _ R_EC _ _ |- _ => apply (list_R_dec mem_dec) in H; subst
  | H : list_R _ _ (list_R _ _ R_F) _ _ |- _ => apply sched_R_dec in H; subst
  end;
  lazymatch goal with
  | |- option_R _ _ _ (Barray.get _ _) _ => eapply aget_R; eassumption
  | |- option_R _ _ _ (Barray.set _ _ _) _ => eapply aset_R; eassumption
  | |- option_R _ _ _ (U64.mod _ _) _ => eapply mod_n_R; eassumption
  | |- option_R _ _ _ (Syscall_syscall_of_Z _) _ => eapply sys_decode_R; reflexivity
  | |- R_n64 (Int64.add _ _) _ => eapply add_n_R; eassumption
  | |- R_n64 (Int64.sub _ _) _ => eapply sub_n_R; eassumption
  | |- R_n64 (Int64.mul _ _) _ => eapply mul_n_R; eassumption
  | |- R_n64 (Int64.repr _) _ => eapply lit_n_R; eassumption
  | |- R_n64 (U64.of_u32 _) _ => eapply of_u32_n_R; eassumption
  | |- R_n64 (U64.of_Z (Types_reg_t_to_Z _)) _ => eapply reg_idx_R; eassumption
  | |- R_n32 (Int.repr _) _ => eapply lit_n32_R; eassumption
  | |- R_n32 (Int.sub _ _) _ => eapply sub_n32_R; eassumption
  | |- R_n32 (U32.of_u64 _) _ => eapply n2s_R; eassumption
  | |- bool_R (Int64.ltu _ _) _ => eapply ltu_n_R; eassumption
  | |- bool_R (Int64.eq _ _) (bool_decide _) => eapply eq_n_R; eassumption
  | |- bool_R (Int64.cmpu _ _ _) (cmp_n _ _ _) => eapply cmpu_n_R; [constructor | eassumption..]
  | |- bool_R (Int.cmpu _ _ _) _ => eapply ne_n32_R; eassumption
  | |- bool_R _ _ => apply bool_R_refl
  | |- ?a = n2w_n _ => first [eapply n2w_R; eassumption | eapply n2e_R; eassumption]
  | |- I64.of_u64 _ = n2w_n _ => eapply n2e_R; eassumption
  | |- Int64.repr ?z = Int64.repr ?z' =>
      match goal with H : Z_R _ _ |- _ => apply Z_R_eq in H; subst end; reflexivity
  | |- Int.repr ?z = Int.repr ?z' =>
      match goal with H : Z_R _ _ |- _ => apply Z_R_eq in H; subst end; reflexivity
  | |- list_R _ _ eq _ _ => apply list_R_eq_refl
  | |- list_R _ _ (list_R _ _ R_F) _ _ =>
      apply (list_R_graph (list_R _ _ R_F) (fun l : list Types_frame_t => frame_dec <$> l));
      intros; apply list_R_graph; intros; reflexivity
  | |- list_R _ _ _ _ _ => apply list_R_graph; intros; reflexivity
  | |- _ =>
      repeat match goal with
             | H : R_n64 _ _ |- _ => unfold R_n64 in H; subst
             | H : R_n32 _ _ |- _ => unfold R_n32 in H; subst
             end;
      unfold R_K, R_F, R_TC, R_MC, R_EC, R_n64, R_n32;
      first [ reflexivity | match goal with kb : Types_kstate |- _ => destruct kb; reflexivity end ]
  end.

Lemma ops_R :
  Ops_R _ _ R_K _ _ (@eq Types_proc_t) _ _ (@eq Types_pmp_t) _ _ (@eq Types_trap_t) _ _ R_F
    _ _ R_TC _ _ R_MC _ _ R_EC _ _ R_n64 _ _ (@eq int64) _ _ R_n32 _ _ (@eq int) _ _ (@eq int64)
    ops_C ops_A.
Proof. constructor; op_R. Qed.

(** ** The data refinement of the entry points *)

Theorem syscall_step_data kb :
  option_R _ _ R_K (Handler.syscall_step kb) (syscall_step_G ops_A (ks_dec kb)).
Proof.
  rewrite <- syscall_step_C.
  eapply (syscall_step_G_R _ _ R_K _ _ (@eq Types_proc_t) _ _ (@eq Types_pmp_t) _ _ (@eq Types_trap_t)
            _ _ R_F _ _ R_TC _ _ R_MC _ _ R_EC _ _ R_n64 _ _ (@eq int64) _ _ R_n32 _ _ (@eq int)
            _ _ (@eq int64) _ _ ops_R).
  reflexivity.
Qed.

Theorem Sched_sched_data kb h t :
  option_R _ _ R_K (Sched_sched kb h t) (Sched_sched_G ops_A (ks_dec kb) (w2n h) (w2n t)).
Proof.
  rewrite <- Sched_sched_C.
  eapply (Sched_sched_G_R _ _ R_K _ _ (@eq Types_proc_t) _ _ (@eq Types_pmp_t) _ _ (@eq Types_trap_t)
            _ _ R_F _ _ R_TC _ _ R_MC _ _ R_EC _ _ R_n64 _ _ (@eq int64) _ _ R_n32 _ _ (@eq int)
            _ _ (@eq int64) _ _ ops_R); reflexivity.
Qed.
