From stdpp Require Import prelude.
From compcert Require Import Integers.
From RecordUpdate Require Import RecordUpdate.
From BarocqComp Require Import Option Barray Intop.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Verif.Lib Require Import Word WordRel.
From S3K.Verif.Vessel Require Import Ops.

(* [S3K_ShallowR] opens [Z_scope]. *)
Local Open Scope nat_scope.

(** * The abstract instance: decoded data

The kernel state with machine numbers read as natural numbers: table indices,
capability fields, process identifiers (still one-based, zero for none),
schedule frames and the timeout. Bit-level data is kept: processes (state word,
registers, PMP entries, trap state), permissions and error codes. Arithmetic is
modulo [2^64] ([WordRel]), so that every operation is related to its Barocq
counterpart without conditions ([Data.v]). *)

Record frame_A := mk_frame_A { fa_pid : nat; fa_length : nat }.

Record tsl_A := mk_tsl_A {
  ta_owner : nat; ta_cfree : nat; ta_csize : nat; ta_hart : nat;
  ta_base : nat; ta_size : nat; ta_free : nat;
}.

Record mon_A := mk_mon_A { ma_owner : nat; ma_cfree : nat; ma_csize : nat; ma_pid : nat }.

Record mem_A := mk_mem_A {
  ea_owner : nat; ea_cfree : nat; ea_csize : nat; ea_slot : nat; ea_rwx : int;
  ea_base : nat; ea_size : nat;
}.

Record kstate_A := mk_kstate_A {
  ka_procs : list Types_proc_t;
  ka_sched : list (list frame_A);
  ka_tsl : list tsl_A;
  ka_mon : list mon_A;
  ka_mem : list mem_A;
  ka_timeout : nat;
  ka_active : nat;
  ka_reload : bool;
  ka_err : int64;
}.

#[export] Instance frame_A_settable : Settable _ := settable! mk_frame_A <fa_pid; fa_length>.
#[export] Instance tsl_A_settable : Settable _ :=
  settable! mk_tsl_A <ta_owner; ta_cfree; ta_csize; ta_hart; ta_base; ta_size; ta_free>.
#[export] Instance mon_A_settable : Settable _ := settable! mk_mon_A <ma_owner; ma_cfree; ma_csize; ma_pid>.
#[export] Instance mem_A_settable : Settable _ :=
  settable! mk_mem_A <ea_owner; ea_cfree; ea_csize; ea_slot; ea_rwx; ea_base; ea_size>.
#[export] Instance kstate_A_settable : Settable _ :=
  settable! mk_kstate_A <ka_procs; ka_sched; ka_tsl; ka_mon; ka_mem; ka_timeout; ka_active; ka_reload; ka_err>.

(** Arrays: a write out of bounds fails, as in Barocq. *)
Definition aset_A {A} (t : list A) (n : nat) (v : A) : option (list A) :=
  if decide (n < length t) then Some (<[ n := v ]> t) else None.

Definition ops_A : Ops kstate_A Types_proc_t Types_pmp_t Types_trap_t frame_A
    tsl_A mon_A mem_A nat int64 nat int int64 := {|
  aget := fun A (t : list A) n => t !! n;
  aset := fun A (t : list A) n v => aset_A t n v;

  ks_procs := ka_procs;
  ks_set_procs := fun k v => k <| ka_procs := v |>;
  ks_sched := ka_sched;
  ks_set_sched := fun k v => k <| ka_sched := v |>;
  ks_tsl := ka_tsl;
  ks_set_tsl := fun k v => k <| ka_tsl := v |>;
  ks_mon := ka_mon;
  ks_set_mon := fun k v => k <| ka_mon := v |>;
  ks_mem := ka_mem;
  ks_set_mem := fun k v => k <| ka_mem := v |>;
  ks_set_timeout := fun k v => k <| ka_timeout := v |>;
  ks_active := ka_active;
  ks_set_active := fun k v => k <| ka_active := v |>;
  ks_set_reload := fun k v => k <| ka_reload := v |>;
  ks_err := ka_err;
  ks_set_err := fun k v => k <| ka_err := v |>;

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

  fr_pid := fa_pid;
  fr_length := fa_length;
  fr_set_pid := fun f v => f <| fa_pid := v |>;
  fr_set_length := fun f v => f <| fa_length := v |>;

  tc_owner := ta_owner;
  tc_cfree := ta_cfree;
  tc_csize := ta_csize;
  tc_hart := ta_hart;
  tc_base := ta_base;
  tc_size := ta_size;
  tc_free := ta_free;
  tc_set_owner := fun c v => c <| ta_owner := v |>;
  tc_set_cfree := fun c v => c <| ta_cfree := v |>;
  tc_set_csize := fun c v => c <| ta_csize := v |>;
  tc_set_hart := fun c v => c <| ta_hart := v |>;
  tc_set_base := fun c v => c <| ta_base := v |>;
  tc_set_size := fun c v => c <| ta_size := v |>;
  tc_set_free := fun c v => c <| ta_free := v |>;

  mc_owner := ma_owner;
  mc_cfree := ma_cfree;
  mc_csize := ma_csize;
  mc_pid := ma_pid;
  mc_set_owner := fun c v => c <| ma_owner := v |>;
  mc_set_cfree := fun c v => c <| ma_cfree := v |>;
  mc_set_csize := fun c v => c <| ma_csize := v |>;
  mc_set_pid := fun c v => c <| ma_pid := v |>;

  ec_owner := ea_owner;
  ec_cfree := ea_cfree;
  ec_csize := ea_csize;
  ec_slot := ea_slot;
  ec_rwx := ea_rwx;
  ec_base := ea_base;
  ec_size := ea_size;
  ec_set_owner := fun c v => c <| ea_owner := v |>;
  ec_set_cfree := fun c v => c <| ea_cfree := v |>;
  ec_set_csize := fun c v => c <| ea_csize := v |>;
  ec_set_slot := fun c v => c <| ea_slot := v |>;
  ec_set_rwx := fun c v => c <| ea_rwx := v |>;
  ec_set_base := fun c v => c <| ea_base := v |>;
  ec_set_size := fun c v => c <| ea_size := v |>;

  n_lit := lit_n;
  n_add := add_n;
  n_sub := sub_n;
  n_mul := mul_n;
  n_ltu := fun a b => bool_decide (a < b);
  n_eq := fun a b => bool_decide (a = b);
  n_cmpu := cmp_n;
  n_mod := mod_n;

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

  n2w := n2w_n;
  w2N := w2n;

  s_lit := lit_n32;
  s_sub := sub_n32;
  s_ne := fun a b => bool_decide (a <> b);
  s2n := fun n => n;
  n2s := fun n => mod32 (Z.of_nat n);
  b_lit := Int.repr;
  b2w := U64.of_u32;
  w2b := U32.of_u64;

  e_lit := Int64.repr;
  n2e := n2w_n;
  e2w := U64.of_i64;
  e_ne := Int64.cmp Cne;

  reg_idx := fun r => Z.to_nat (Types_reg_t_to_Z r);
  sys_decode := fun call => Syscall_syscall_of_Z (U64.to_Z call);
|}.
