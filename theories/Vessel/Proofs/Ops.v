From elpi.apps Require Import derive.param2.
From Stdlib Require Import ZArith.
From compcert Require Import Integers.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Vessel.Lib Require Import Param WordRel.

(** * The operations of the vessels

The generic versions of the Barocq functions ("vessels", in [Vessel.v]) are
written against this record of operations, with a type parameter for every kind
of data. They are instantiated twice: at the Barocq types ([Conc.v]), where they
are convertible to the generated code, and at the decoded types ([Abs.v]).
Parametricity relates the two instantiations whenever the operations are related
([Data.v]).

Type parameters:
- [K] kernel state, [P] process, [PM] PMP state of a process, [TR] trap state,
  [F] schedule frame, [TC]/[MC]/[EC] time slice, monitor and memory capability;
- [N] 64-bit number (index, extent, identifier, length), [W] 64-bit word
  (bit-level), [S] 32-bit number (PMP slot of a memory capability), [B] 32-bit
  word (permissions), [E] error code. *)

Elpi derive.param2 Types_reg_t.
Elpi derive.param2 Syscall_syscall.
Elpi derive.param2 Syscall_syscall_to_Z.
Elpi derive.param2 Types_reg_t_to_Z.

Set Implicit Arguments.

Record Ops (K P PM TR F TC MC EC N W S B E : Type) := mk_Ops {
  (** arrays *)
  aget : forall A, list A -> N -> option A;
  aset : forall A, list A -> N -> A -> option (list A);

  (** kernel state *)
  ks_procs : K -> list P;
  ks_set_procs : K -> list P -> K;
  ks_sched : K -> list (list F);
  ks_set_sched : K -> list (list F) -> K;
  ks_tsl : K -> list TC;
  ks_set_tsl : K -> list TC -> K;
  ks_mon : K -> list MC;
  ks_set_mon : K -> list MC -> K;
  ks_mem : K -> list EC;
  ks_set_mem : K -> list EC -> K;
  ks_set_timeout : K -> N -> K;
  ks_active : K -> N;
  ks_set_active : K -> N -> K;
  ks_set_reload : K -> bool -> K;
  ks_err : K -> E;
  ks_set_err : K -> E -> K;

  (** processes *)
  pr_state : P -> W;
  pr_set_state : P -> W -> P;
  pr_regs : P -> list W;
  pr_set_regs : P -> list W -> P;
  pr_pmp : P -> PM;
  pr_set_pmp : P -> PM -> P;
  pr_trap : P -> TR;
  pr_set_trap : P -> TR -> P;
  pmp_addr : PM -> list W;
  pmp_set_addr : PM -> list W -> PM;
  pmp_cfg : PM -> W;
  pmp_set_cfg : PM -> W -> PM;
  tr_tpc : TR -> W;
  tr_tsp : TR -> W;
  tr_epc : TR -> W;
  tr_esp : TR -> W;
  tr_ecause : TR -> W;
  tr_eval : TR -> W;
  tr_set_tpc : TR -> W -> TR;
  tr_set_tsp : TR -> W -> TR;
  tr_set_epc : TR -> W -> TR;
  tr_set_esp : TR -> W -> TR;
  tr_set_ecause : TR -> W -> TR;
  tr_set_eval : TR -> W -> TR;

  (** schedule frames *)
  fr_pid : F -> N;
  fr_length : F -> N;
  fr_set_pid : F -> N -> F;
  fr_set_length : F -> N -> F;

  (** time slice capabilities *)
  tc_owner : TC -> N;
  tc_cfree : TC -> N;
  tc_csize : TC -> N;
  tc_hart : TC -> N;
  tc_base : TC -> N;
  tc_size : TC -> N;
  tc_free : TC -> N;
  tc_set_owner : TC -> N -> TC;
  tc_set_cfree : TC -> N -> TC;
  tc_set_csize : TC -> N -> TC;
  tc_set_hart : TC -> N -> TC;
  tc_set_base : TC -> N -> TC;
  tc_set_size : TC -> N -> TC;
  tc_set_free : TC -> N -> TC;

  (** monitor capabilities *)
  mc_owner : MC -> N;
  mc_cfree : MC -> N;
  mc_csize : MC -> N;
  mc_pid : MC -> N;
  mc_set_owner : MC -> N -> MC;
  mc_set_cfree : MC -> N -> MC;
  mc_set_csize : MC -> N -> MC;
  mc_set_pid : MC -> N -> MC;

  (** memory capabilities *)
  ec_owner : EC -> N;
  ec_cfree : EC -> N;
  ec_csize : EC -> N;
  ec_slot : EC -> S;
  ec_rwx : EC -> B;
  ec_base : EC -> N;
  ec_size : EC -> N;
  ec_set_owner : EC -> N -> EC;
  ec_set_cfree : EC -> N -> EC;
  ec_set_csize : EC -> N -> EC;
  ec_set_slot : EC -> S -> EC;
  ec_set_rwx : EC -> B -> EC;
  ec_set_base : EC -> N -> EC;
  ec_set_size : EC -> N -> EC;

  (** 64-bit numbers *)
  n_lit : Z -> N;
  n_add : N -> N -> N;
  n_sub : N -> N -> N;
  n_mul : N -> N -> N;
  n_ltu : N -> N -> bool;
  n_eq : N -> N -> bool;
  n_cmpu : comparison -> N -> N -> bool;
  n_mod : N -> N -> option N;

  (** 64-bit words *)
  w_lit : Z -> W;
  w_add : W -> W -> W;
  w_and : W -> W -> W;
  w_or : W -> W -> W;
  w_xor : W -> W -> W;
  w_not : W -> W;
  w_shl : W -> W -> W;
  w_shru : W -> W -> W;
  w_eq : W -> W -> bool;
  w_cmpu : comparison -> W -> W -> bool;

  (** conversions between numbers and words *)
  n2w : N -> W;
  w2N : W -> N;

  (** 32-bit numbers and words *)
  s_lit : Z -> S;
  s_sub : S -> S -> S;
  s_ne : S -> S -> bool;
  s2n : S -> N;
  n2s : N -> S;
  b_lit : Z -> B;
  b2w : B -> W;
  w2b : W -> B;

  (** error codes *)
  e_lit : Z -> E;
  n2e : N -> E;
  e2w : E -> W;
  e_ne : E -> E -> bool;

  (** registers and syscall numbers *)
  reg_idx : Types_reg_t -> N;
  sys_decode : W -> option Syscall_syscall;
}.


Unset Implicit Arguments.

(** Parametricity of the record and of its projections. *)
Elpi derive.param2 Ops.
Elpi derive.param2 aget.
Elpi derive.param2 aset.
Elpi derive.param2 ks_procs.
Elpi derive.param2 ks_set_procs.
Elpi derive.param2 ks_sched.
Elpi derive.param2 ks_set_sched.
Elpi derive.param2 ks_tsl.
Elpi derive.param2 ks_set_tsl.
Elpi derive.param2 ks_mon.
Elpi derive.param2 ks_set_mon.
Elpi derive.param2 ks_mem.
Elpi derive.param2 ks_set_mem.
Elpi derive.param2 ks_set_timeout.
Elpi derive.param2 ks_active.
Elpi derive.param2 ks_set_active.
Elpi derive.param2 ks_set_reload.
Elpi derive.param2 ks_err.
Elpi derive.param2 ks_set_err.
Elpi derive.param2 pr_state.
Elpi derive.param2 pr_set_state.
Elpi derive.param2 pr_regs.
Elpi derive.param2 pr_set_regs.
Elpi derive.param2 pr_pmp.
Elpi derive.param2 pr_set_pmp.
Elpi derive.param2 pr_trap.
Elpi derive.param2 pr_set_trap.
Elpi derive.param2 pmp_addr.
Elpi derive.param2 pmp_set_addr.
Elpi derive.param2 pmp_cfg.
Elpi derive.param2 pmp_set_cfg.
Elpi derive.param2 tr_tpc.
Elpi derive.param2 tr_tsp.
Elpi derive.param2 tr_epc.
Elpi derive.param2 tr_esp.
Elpi derive.param2 tr_ecause.
Elpi derive.param2 tr_eval.
Elpi derive.param2 tr_set_tpc.
Elpi derive.param2 tr_set_tsp.
Elpi derive.param2 tr_set_epc.
Elpi derive.param2 tr_set_esp.
Elpi derive.param2 tr_set_ecause.
Elpi derive.param2 tr_set_eval.
Elpi derive.param2 fr_pid.
Elpi derive.param2 fr_length.
Elpi derive.param2 fr_set_pid.
Elpi derive.param2 fr_set_length.
Elpi derive.param2 tc_owner.
Elpi derive.param2 tc_cfree.
Elpi derive.param2 tc_csize.
Elpi derive.param2 tc_hart.
Elpi derive.param2 tc_base.
Elpi derive.param2 tc_size.
Elpi derive.param2 tc_free.
Elpi derive.param2 tc_set_owner.
Elpi derive.param2 tc_set_cfree.
Elpi derive.param2 tc_set_csize.
Elpi derive.param2 tc_set_hart.
Elpi derive.param2 tc_set_base.
Elpi derive.param2 tc_set_size.
Elpi derive.param2 tc_set_free.
Elpi derive.param2 mc_owner.
Elpi derive.param2 mc_cfree.
Elpi derive.param2 mc_csize.
Elpi derive.param2 mc_pid.
Elpi derive.param2 mc_set_owner.
Elpi derive.param2 mc_set_cfree.
Elpi derive.param2 mc_set_csize.
Elpi derive.param2 mc_set_pid.
Elpi derive.param2 ec_owner.
Elpi derive.param2 ec_cfree.
Elpi derive.param2 ec_csize.
Elpi derive.param2 ec_slot.
Elpi derive.param2 ec_rwx.
Elpi derive.param2 ec_base.
Elpi derive.param2 ec_size.
Elpi derive.param2 ec_set_owner.
Elpi derive.param2 ec_set_cfree.
Elpi derive.param2 ec_set_csize.
Elpi derive.param2 ec_set_slot.
Elpi derive.param2 ec_set_rwx.
Elpi derive.param2 ec_set_base.
Elpi derive.param2 ec_set_size.
Elpi derive.param2 n_lit.
Elpi derive.param2 n_add.
Elpi derive.param2 n_sub.
Elpi derive.param2 n_mul.
Elpi derive.param2 n_ltu.
Elpi derive.param2 n_eq.
Elpi derive.param2 n_cmpu.
Elpi derive.param2 n_mod.
Elpi derive.param2 w_lit.
Elpi derive.param2 w_add.
Elpi derive.param2 w_and.
Elpi derive.param2 w_or.
Elpi derive.param2 w_xor.
Elpi derive.param2 w_not.
Elpi derive.param2 w_shl.
Elpi derive.param2 w_shru.
Elpi derive.param2 w_eq.
Elpi derive.param2 w_cmpu.
Elpi derive.param2 n2w.
Elpi derive.param2 w2N.
Elpi derive.param2 s_lit.
Elpi derive.param2 s_sub.
Elpi derive.param2 s_ne.
Elpi derive.param2 s2n.
Elpi derive.param2 n2s.
Elpi derive.param2 b_lit.
Elpi derive.param2 b2w.
Elpi derive.param2 w2b.
Elpi derive.param2 e_lit.
Elpi derive.param2 n2e.
Elpi derive.param2 e2w.
Elpi derive.param2 e_ne.
Elpi derive.param2 reg_idx.
Elpi derive.param2 sys_decode.
