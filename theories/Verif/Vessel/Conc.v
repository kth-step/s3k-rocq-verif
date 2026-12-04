From Stdlib Require Import ZArith.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Barray Intop.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif Require TopRefine.
From S3K.Verif.Vessel Require Import Ops Vessel.

Import BarrayNotations.

(** * The concrete instance: the Barocq operations

At [ops_C], every vessel is the generated function: [F_G ops_C = F], by
[reflexivity]. These lemmas are the link to the generated code. When
[S3K_ShallowR.v] is regenerated from a changed [src/], a vessel that no longer
matches fails here. *)

Definition ops_C : Ops Types_kstate Types_proc_t Types_pmp_t Types_trap_t Types_frame_t
    Types_tsl_t Types_mon_t Types_mem_t u64 u64 u32 u32 i64 := {|
  aget := fun A (t : list A) (i : u64) => t.[i];
  aset := fun A (t : list A) (i : u64) (v : A) => t.[i <- v];
  ks_procs := types_kstate_procs;
  ks_set_procs := fun ks v => ks <| types_kstate_procs := v |>;
  ks_sched := types_kstate_sched;
  ks_set_sched := fun ks v => ks <| types_kstate_sched := v |>;
  ks_tsl := types_kstate_tsl_table;
  ks_set_tsl := fun ks v => ks <| types_kstate_tsl_table := v |>;
  ks_mon := types_kstate_mon_table;
  ks_set_mon := fun ks v => ks <| types_kstate_mon_table := v |>;
  ks_mem := types_kstate_mem_table;
  ks_set_mem := fun ks v => ks <| types_kstate_mem_table := v |>;
  ks_set_timeout := fun ks v => ks <| types_kstate_sched_timeout := v |>;
  ks_active := types_kstate_active_pid;
  ks_set_active := fun ks v => ks <| types_kstate_active_pid := v |>;
  ks_set_reload := fun ks v => ks <| types_kstate_reload := v |>;
  ks_err := types_kstate_errcode;
  ks_set_err := fun ks v => ks <| types_kstate_errcode := v |>;
  pr_state := types_proc_t_state;
  pr_set_state := fun p v => p <| types_proc_t_state := v |>;
  pr_regs := types_proc_t_regs;
  pr_set_regs := fun p v => p <| types_proc_t_regs := v |>;
  pr_pmp := types_proc_t_pmp;
  pr_set_pmp := fun p v => p <| types_proc_t_pmp := v |>;
  pr_trap := types_proc_t_trap;
  pr_set_trap := fun p v => p <| types_proc_t_trap := v |>;
  pmp_addr := types_pmp_t_addr;
  pmp_set_addr := fun p v => p <| types_pmp_t_addr := v |>;
  pmp_cfg := types_pmp_t_cfg;
  pmp_set_cfg := fun p v => p <| types_pmp_t_cfg := v |>;
  tr_tpc := types_trap_t_tpc;
  tr_tsp := types_trap_t_tsp;
  tr_epc := types_trap_t_epc;
  tr_esp := types_trap_t_esp;
  tr_ecause := types_trap_t_ecause;
  tr_eval := types_trap_t_eval;
  tr_set_tpc := fun t v => t <| types_trap_t_tpc := v |>;
  tr_set_tsp := fun t v => t <| types_trap_t_tsp := v |>;
  tr_set_epc := fun t v => t <| types_trap_t_epc := v |>;
  tr_set_esp := fun t v => t <| types_trap_t_esp := v |>;
  tr_set_ecause := fun t v => t <| types_trap_t_ecause := v |>;
  tr_set_eval := fun t v => t <| types_trap_t_eval := v |>;
  fr_pid := types_frame_t_pid;
  fr_length := types_frame_t_length;
  fr_set_pid := fun f v => f <| types_frame_t_pid := v |>;
  fr_set_length := fun f v => f <| types_frame_t_length := v |>;
  tc_owner := types_tsl_t_owner;
  tc_cfree := types_tsl_t_cfree;
  tc_csize := types_tsl_t_csize;
  tc_hart := types_tsl_t_hart;
  tc_base := types_tsl_t_base;
  tc_size := types_tsl_t_size;
  tc_free := types_tsl_t_free;
  tc_set_owner := fun c v => c <| types_tsl_t_owner := v |>;
  tc_set_cfree := fun c v => c <| types_tsl_t_cfree := v |>;
  tc_set_csize := fun c v => c <| types_tsl_t_csize := v |>;
  tc_set_hart := fun c v => c <| types_tsl_t_hart := v |>;
  tc_set_base := fun c v => c <| types_tsl_t_base := v |>;
  tc_set_size := fun c v => c <| types_tsl_t_size := v |>;
  tc_set_free := fun c v => c <| types_tsl_t_free := v |>;
  mc_owner := types_mon_t_owner;
  mc_cfree := types_mon_t_cfree;
  mc_csize := types_mon_t_csize;
  mc_pid := types_mon_t_pid;
  mc_set_owner := fun c v => c <| types_mon_t_owner := v |>;
  mc_set_cfree := fun c v => c <| types_mon_t_cfree := v |>;
  mc_set_csize := fun c v => c <| types_mon_t_csize := v |>;
  mc_set_pid := fun c v => c <| types_mon_t_pid := v |>;
  ec_owner := types_mem_t_owner;
  ec_cfree := types_mem_t_cfree;
  ec_csize := types_mem_t_csize;
  ec_slot := types_mem_t_slot;
  ec_rwx := types_mem_t_rwx;
  ec_base := types_mem_t_base;
  ec_size := types_mem_t_size;
  ec_set_owner := fun c v => c <| types_mem_t_owner := v |>;
  ec_set_cfree := fun c v => c <| types_mem_t_cfree := v |>;
  ec_set_csize := fun c v => c <| types_mem_t_csize := v |>;
  ec_set_slot := fun c v => c <| types_mem_t_slot := v |>;
  ec_set_rwx := fun c v => c <| types_mem_t_rwx := v |>;
  ec_set_base := fun c v => c <| types_mem_t_base := v |>;
  ec_set_size := fun c v => c <| types_mem_t_size := v |>;
  n_lit := Int64.repr;
  n_add := Int64.add;
  n_sub := Int64.sub;
  n_mul := Int64.mul;
  n_ltu := Int64.ltu;
  n_eq := Int64.eq;
  n_cmpu := Int64.cmpu;
  n_mod := U64.mod;
  w_lit := Int64.repr;
  w_add := Int64.add;
  w_and := Int64.and;
  w_or := Int64.or;
  w_xor := Int64.xor;
  w_not := Int64.not;
  w_shl := Int64.shl;
  w_shru := Int64.shru;
  w_eq := Int64.eq;
  w_cmpu := Int64.cmpu;
  n2w := fun x => x;
  w2N := fun x => x;
  s_lit := Int.repr;
  s_sub := Int.sub;
  s_ne := Int.cmpu Cne;
  s2n := U64.of_u32;
  n2s := U32.of_u64;
  b_lit := Int.repr;
  b2w := U64.of_u32;
  w2b := U32.of_u64;
  e_lit := Int64.repr;
  n2e := I64.of_u64;
  e2w := U64.of_i64;
  e_ne := Int64.cmp Cne;
  reg_idx := fun r => U64.of_Z (Types_reg_t_to_Z r);
  sys_decode := fun call => Syscall_syscall_of_Z (U64.to_Z call);
|}.

Lemma cap_header_pack_C : cap_header_pack_G ops_C = Types_cap_header_pack.
Proof. reflexivity. Qed.

Lemma Proc_set_reg_C : Proc_set_reg_G ops_C = Proc_set_reg.
Proof. reflexivity. Qed.

Lemma Proc_get_reg_C : Proc_get_reg_G ops_C = Proc_get_reg.
Proof. reflexivity. Qed.

Lemma Proc_set_reg_idx_C : Proc_set_reg_idx_G ops_C = Proc_set_reg_idx.
Proof. reflexivity. Qed.

Lemma Proc_get_reg_idx_C : Proc_get_reg_idx_G ops_C = Proc_get_reg_idx.
Proof. reflexivity. Qed.

Lemma Proc_get_state_C : Proc_get_state_G ops_C = Proc_get_state.
Proof. reflexivity. Qed.

Lemma Proc_set_state_C : Proc_set_state_G ops_C = Proc_set_state.
Proof. reflexivity. Qed.

Lemma Proc_is_busy_C : Proc_is_busy_G ops_C = Proc_is_busy.
Proof. reflexivity. Qed.

Lemma Proc_is_suspended_C : Proc_is_suspended_G ops_C = Proc_is_suspended.
Proof. reflexivity. Qed.

Lemma Proc_can_acquire_C : Proc_can_acquire_G ops_C = Proc_can_acquire.
Proof. reflexivity. Qed.

Lemma Proc_acquire_C : Proc_acquire_G ops_C = Proc_acquire.
Proof. reflexivity. Qed.

Lemma Proc_suspend_set_C : Proc_suspend_set_G ops_C = Proc_suspend_set.
Proof. reflexivity. Qed.

Lemma Proc_pmp_cfg_shift_C : Proc_pmp_cfg_shift_G ops_C = Proc_pmp_cfg_shift.
Proof. reflexivity. Qed.

Lemma Proc_pmp_set_C : Proc_pmp_set_G ops_C = Proc_pmp_set.
Proof. reflexivity. Qed.

Lemma Proc_pmp_clear_C : Proc_pmp_clear_G ops_C = Proc_pmp_clear.
Proof. reflexivity. Qed.

Lemma Proc_pmp_is_set_C : Proc_pmp_is_set_G ops_C = Proc_pmp_is_set.
Proof. reflexivity. Qed.

Lemma Proc_valid_vreg_C : Proc_valid_vreg_G ops_C = Proc_valid_vreg.
Proof. reflexivity. Qed.

Lemma Proc_get_vreg_C : Proc_get_vreg_G ops_C = Proc_get_vreg.
Proof. reflexivity. Qed.

Lemma Proc_set_vreg_C : Proc_set_vreg_G ops_C = Proc_set_vreg.
Proof. reflexivity. Qed.

Lemma Sched_set_C : Sched_set_G ops_C = Sched_set.
Proof. reflexivity. Qed.

Lemma Sched_sched_C : Sched_sched_G ops_C = Sched_sched.
Proof. reflexivity. Qed.

Lemma Tsl_valid_access_C : Tsl_valid_access_G ops_C = Tsl_valid_access.
Proof. reflexivity. Qed.

Lemma Tsl_not_derivable_C : Tsl_not_derivable_G ops_C = Tsl_not_derivable.
Proof. reflexivity. Qed.

Lemma Tsl_delete_C : Tsl_delete_G ops_C = Tsl_delete.
Proof. reflexivity. Qed.

Lemma Tsl_derive_C : Tsl_derive_G ops_C = Tsl_derive.
Proof. reflexivity. Qed.

Lemma Tsl_transfer_C : Tsl_transfer_G ops_C = Tsl_transfer.
Proof. reflexivity. Qed.

Lemma Tsl_revoke_once_C : Tsl_revoke_once_G ops_C = Tsl_revoke_once.
Proof. reflexivity. Qed.

Lemma Tsl_revoke_C : Tsl_revoke_G ops_C = Tsl_revoke.
Proof. reflexivity. Qed.

Lemma Tsl_introspect_check_C : Tsl_introspect_check_G ops_C = Tsl_introspect_check.
Proof. reflexivity. Qed.

Lemma Tsl_introspect_raw0_C : Tsl_introspect_raw0_G ops_C = Tsl_introspect_raw0.
Proof. reflexivity. Qed.

Lemma Tsl_introspect_raw1_C : Tsl_introspect_raw1_G ops_C = Tsl_introspect_raw1.
Proof. reflexivity. Qed.

Lemma Mon_valid_access_C : Mon_valid_access_G ops_C = Mon_valid_access.
Proof. reflexivity. Qed.

Lemma Mon_get_pid_C : Mon_get_pid_G ops_C = Mon_get_pid.
Proof. reflexivity. Qed.

Lemma Mon_delete_C : Mon_delete_G ops_C = Mon_delete.
Proof. reflexivity. Qed.

Lemma Mon_derive_C : Mon_derive_G ops_C = Mon_derive.
Proof. reflexivity. Qed.

Lemma Mon_transfer_C : Mon_transfer_G ops_C = Mon_transfer.
Proof. reflexivity. Qed.

Lemma Mon_revoke_once_C : Mon_revoke_once_G ops_C = Mon_revoke_once.
Proof. reflexivity. Qed.

Lemma Mon_revoke_C : Mon_revoke_G ops_C = Mon_revoke.
Proof. reflexivity. Qed.

Lemma Mon_suspend_C : Mon_suspend_G ops_C = Mon_suspend.
Proof. reflexivity. Qed.

Lemma Mon_yield_C : Mon_yield_G ops_C = Mon_yield.
Proof. reflexivity. Qed.

Lemma Mon_reg_get_check_C : Mon_reg_get_check_G ops_C = Mon_reg_get_check.
Proof. reflexivity. Qed.

Lemma Mon_reg_set_C : Mon_reg_set_G ops_C = Mon_reg_set.
Proof. reflexivity. Qed.

Lemma Mon_vreg_get_check_C : Mon_vreg_get_check_G ops_C = Mon_vreg_get_check.
Proof. reflexivity. Qed.

Lemma Mon_vreg_set_C : Mon_vreg_set_G ops_C = Mon_vreg_set.
Proof. reflexivity. Qed.

Lemma Mon_introspect_check_C : Mon_introspect_check_G ops_C = Mon_introspect_check.
Proof. reflexivity. Qed.

Lemma Mon_introspect_raw_C : Mon_introspect_raw_G ops_C = Mon_introspect_raw.
Proof. reflexivity. Qed.

Lemma Mem_valid_access_C : Mem_valid_access_G ops_C = Mem_valid_access.
Proof. reflexivity. Qed.

Lemma Mem_perm_subset_C : Mem_perm_subset_G ops_C = Mem_perm_subset.
Proof. reflexivity. Qed.

Lemma Mem_perm_valid_C : Mem_perm_valid_G ops_C = Mem_perm_valid.
Proof. reflexivity. Qed.

Lemma Mem_napot_decode_base_C : Mem_napot_decode_base_G ops_C = Mem_napot_decode_base.
Proof. reflexivity. Qed.

Lemma Mem_napot_decode_size_C : Mem_napot_decode_size_G ops_C = Mem_napot_decode_size.
Proof. reflexivity. Qed.

Lemma Mem_clear_slot_C : Mem_clear_slot_G ops_C = Mem_clear_slot.
Proof. reflexivity. Qed.

Lemma Mem_transfer_C : Mem_transfer_G ops_C = Mem_transfer.
Proof. reflexivity. Qed.

Lemma Mem_derivable_C : Mem_derivable_G ops_C = Mem_derivable.
Proof. reflexivity. Qed.

Lemma Mem_derive_C : Mem_derive_G ops_C = Mem_derive.
Proof. reflexivity. Qed.

Lemma Mem_revoke_once_C : Mem_revoke_once_G ops_C = Mem_revoke_once.
Proof. reflexivity. Qed.

Lemma Mem_revoke_C : Mem_revoke_G ops_C = Mem_revoke.
Proof. reflexivity. Qed.

Lemma Mem_delete_C : Mem_delete_G ops_C = Mem_delete.
Proof. reflexivity. Qed.

Lemma Mem_pmpconf_byte_C : Mem_pmpconf_byte_G ops_C = Mem_pmpconf_byte.
Proof. reflexivity. Qed.

Lemma Mem_pmpconf_addr_C : Mem_pmpconf_addr_G ops_C = Mem_pmpconf_addr.
Proof. reflexivity. Qed.

Lemma Mem_valid_pmpconf_C : Mem_valid_pmpconf_G ops_C = Mem_valid_pmpconf.
Proof. reflexivity. Qed.

Lemma Mem_pmp_set_C : Mem_pmp_set_G ops_C = Mem_pmp_set.
Proof. reflexivity. Qed.

Lemma Mem_introspect_check_C : Mem_introspect_check_G ops_C = Mem_introspect_check.
Proof. reflexivity. Qed.

Lemma Mem_introspect_raw_C : Mem_introspect_raw_G ops_C = Mem_introspect_raw.
Proof. reflexivity. Qed.

Lemma Mem_introspect_base_C : Mem_introspect_base_G ops_C = Mem_introspect_base.
Proof. reflexivity. Qed.

Lemma Mem_introspect_size_C : Mem_introspect_size_G ops_C = Mem_introspect_size.
Proof. reflexivity. Qed.

Lemma Syscall_pid_get_C : Syscall_pid_get_G ops_C = Syscall_pid_get.
Proof. reflexivity. Qed.

Lemma Syscall_yield_C : Syscall_yield_G ops_C = Syscall_yield.
Proof. reflexivity. Qed.

Lemma Syscall_sync_C : Syscall_sync_G ops_C = Syscall_sync.
Proof. reflexivity. Qed.

Lemma Syscall_mem_introspect_C : Syscall_mem_introspect_G ops_C = Syscall_mem_introspect.
Proof. reflexivity. Qed.

Lemma Syscall_tsl_introspect_C : Syscall_tsl_introspect_G ops_C = Syscall_tsl_introspect.
Proof. reflexivity. Qed.

Lemma Syscall_mon_introspect_C : Syscall_mon_introspect_G ops_C = Syscall_mon_introspect.
Proof. reflexivity. Qed.

Lemma Syscall_mem_derive_C : Syscall_mem_derive_G ops_C = Syscall_mem_derive.
Proof. reflexivity. Qed.

Lemma Syscall_mem_grant_C : Syscall_mem_grant_G ops_C = Syscall_mem_grant.
Proof. reflexivity. Qed.

Lemma Syscall_tsl_grant_C : Syscall_tsl_grant_G ops_C = Syscall_tsl_grant.
Proof. reflexivity. Qed.

Lemma Syscall_mon_grant_C : Syscall_mon_grant_G ops_C = Syscall_mon_grant.
Proof. reflexivity. Qed.

Lemma Syscall_mem_set_C : Syscall_mem_set_G ops_C = Syscall_mem_set.
Proof. reflexivity. Qed.

Lemma Syscall_mon_mem_set_C : Syscall_mon_mem_set_G ops_C = Syscall_mon_mem_set.
Proof. reflexivity. Qed.

Lemma Syscall_mon_reg_get_C : Syscall_mon_reg_get_G ops_C = Syscall_mon_reg_get.
Proof. reflexivity. Qed.

Lemma Syscall_mon_reg_set_C : Syscall_mon_reg_set_G ops_C = Syscall_mon_reg_set.
Proof. reflexivity. Qed.

Lemma Syscall_vreg_get_C : Syscall_vreg_get_G ops_C = Syscall_vreg_get.
Proof. reflexivity. Qed.

Lemma Syscall_vreg_set_C : Syscall_vreg_set_G ops_C = Syscall_vreg_set.
Proof. reflexivity. Qed.

Lemma Syscall_mon_vreg_get_C : Syscall_mon_vreg_get_G ops_C = Syscall_mon_vreg_get.
Proof. reflexivity. Qed.

Lemma Syscall_dispatch_C : Syscall_dispatch_G ops_C = Syscall_dispatch.
Proof. reflexivity. Qed.

Lemma Syscall_handler_C : Syscall_handler_G ops_C = Syscall_handler.
Proof. reflexivity. Qed.

Lemma proc_release_C : proc_release_G ops_C = TopRefine.proc_release.
Proof. reflexivity. Qed.

Lemma syscall_step_C : syscall_step_G ops_C = TopRefine.syscall_step.
Proof. reflexivity. Qed.
