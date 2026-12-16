From BarocqComp Require Import ShallowLib.
Open Scope Z_scope.
Open Scope string_scope.
Open Scope option_monad_scope.

(** * Type definitions *)

Inductive Types_reg_t :=
  | Types_Reg_pc
  | Types_Reg_ra
  | Types_Reg_sp
  | Types_Reg_gp
  | Types_Reg_tp
  | Types_Reg_t0
  | Types_Reg_t1
  | Types_Reg_t2
  | Types_Reg_t3
  | Types_Reg_t4
  | Types_Reg_t5
  | Types_Reg_t6
  | Types_Reg_a0
  | Types_Reg_a1
  | Types_Reg_a2
  | Types_Reg_a3
  | Types_Reg_a4
  | Types_Reg_a5
  | Types_Reg_a6
  | Types_Reg_a7
  | Types_Reg_s0
  | Types_Reg_s1
  | Types_Reg_s2
  | Types_Reg_s3
  | Types_Reg_s4
  | Types_Reg_s5
  | Types_Reg_s6
  | Types_Reg_s7
  | Types_Reg_s8
  | Types_Reg_s9
  | Types_Reg_s10
  | Types_Reg_s11.

Record Types_pmp_t := mk_Types_pmp_t {
  types_pmp_t_addr: list u64;
  types_pmp_t_cfg: u64
}.

Record Types_trap_t := mk_Types_trap_t {
  types_trap_t_tpc: u64;
  types_trap_t_tsp: u64;
  types_trap_t_epc: u64;
  types_trap_t_esp: u64;
  types_trap_t_ecause: u64;
  types_trap_t_eval: u64
}.

Record Types_proc_t := mk_Types_proc_t {
  types_proc_t_state: u64;
  types_proc_t_regs: list u64;
  types_proc_t_pmp: Types_pmp_t;
  types_proc_t_trap: Types_trap_t;
  types_proc_t_pid: u64
}.

Record Types_tsl_t := mk_Types_tsl_t {
  types_tsl_t_owner: u64;
  types_tsl_t_cfree: u64;
  types_tsl_t_csize: u64;
  types_tsl_t_hart: u64;
  types_tsl_t_base: u64;
  types_tsl_t_size: u64;
  types_tsl_t_free: u64
}.

Record Types_mem_t := mk_Types_mem_t {
  types_mem_t_owner: u64;
  types_mem_t_cfree: u64;
  types_mem_t_csize: u64;
  types_mem_t_slot: u32;
  types_mem_t_rwx: u32;
  types_mem_t_base: u64;
  types_mem_t_size: u64
}.

Record Types_mon_t := mk_Types_mon_t {
  types_mon_t_owner: u64;
  types_mon_t_cfree: u64;
  types_mon_t_csize: u64;
  types_mon_t_pid: u64
}.

Record Types_frame_t := mk_Types_frame_t {
  types_frame_t_pid: u64;
  types_frame_t_length: u64
}.

Record Types_kstate := mk_Types_kstate {
  types_kstate_procs: list Types_proc_t;
  types_kstate_sched: list (list Types_frame_t);
  types_kstate_tsl_table: list Types_tsl_t;
  types_kstate_mon_table: list Types_mon_t;
  types_kstate_mem_table: list Types_mem_t;
  types_kstate_sched_timeout: u64;
  types_kstate_active_pid: u64;
  types_kstate_reload: bool;
  types_kstate_errcode: i64
}.

Inductive Syscall_syscall :=
  | Syscall_Syscall_pid_get
  | Syscall_Syscall_yield
  | Syscall_Syscall_sync
  | Syscall_Syscall_mem_introspect
  | Syscall_Syscall_mem_derive
  | Syscall_Syscall_mem_revoke
  | Syscall_Syscall_mem_delete
  | Syscall_Syscall_mem_grant
  | Syscall_Syscall_tsl_introspect
  | Syscall_Syscall_tsl_derive
  | Syscall_Syscall_tsl_revoke
  | Syscall_Syscall_tsl_delete
  | Syscall_Syscall_tsl_grant
  | Syscall_Syscall_mon_introspect
  | Syscall_Syscall_mon_derive
  | Syscall_Syscall_mon_revoke
  | Syscall_Syscall_mon_delete
  | Syscall_Syscall_mon_grant
  | Syscall_Syscall_mem_set
  | Syscall_Syscall_mon_suspend
  | Syscall_Syscall_mon_yield
  | Syscall_Syscall_mon_reg_get
  | Syscall_Syscall_mon_reg_set
  | Syscall_Syscall_mon_mem_set
  | Syscall_Syscall_vreg_get
  | Syscall_Syscall_vreg_set
  | Syscall_Syscall_mon_vreg_get
  | Syscall_Syscall_mon_vreg_set
  | Syscall_Syscall_max.

(** * Auxiliary functions *)

Lemma Types_reg_t_eq_dec :
  forall (x y: Types_reg_t), {x = y} + {x <> y}.
Proof.
  decide equality.
Defined.

Definition Types_reg_t_eq (x y: Types_reg_t) : bool :=
  if Types_reg_t_eq_dec x y then true else false.

Definition Types_reg_t_neq (x y: Types_reg_t) : bool :=
  negb (Types_reg_t_eq x y).

Lemma Syscall_syscall_eq_dec :
  forall (x y: Syscall_syscall), {x = y} + {x <> y}.
Proof.
  decide equality.
Defined.

Definition Syscall_syscall_eq (x y: Syscall_syscall) : bool :=
  if Syscall_syscall_eq_dec x y then true else false.

Definition Syscall_syscall_neq (x y: Syscall_syscall) : bool :=
  negb (Syscall_syscall_eq x y).

Definition Types_reg_t_to_Z (e: Types_reg_t) : Z :=
  match e with
  | Types_Reg_pc => 0
  | Types_Reg_ra => 1
  | Types_Reg_sp => 2
  | Types_Reg_gp => 3
  | Types_Reg_tp => 4
  | Types_Reg_t0 => 5
  | Types_Reg_t1 => 6
  | Types_Reg_t2 => 7
  | Types_Reg_t3 => 8
  | Types_Reg_t4 => 9
  | Types_Reg_t5 => 10
  | Types_Reg_t6 => 11
  | Types_Reg_a0 => 12
  | Types_Reg_a1 => 13
  | Types_Reg_a2 => 14
  | Types_Reg_a3 => 15
  | Types_Reg_a4 => 16
  | Types_Reg_a5 => 17
  | Types_Reg_a6 => 18
  | Types_Reg_a7 => 19
  | Types_Reg_s0 => 20
  | Types_Reg_s1 => 21
  | Types_Reg_s2 => 22
  | Types_Reg_s3 => 23
  | Types_Reg_s4 => 24
  | Types_Reg_s5 => 25
  | Types_Reg_s6 => 26
  | Types_Reg_s7 => 27
  | Types_Reg_s8 => 28
  | Types_Reg_s9 => 29
  | Types_Reg_s10 => 30
  | Types_Reg_s11 => 31
  end.

Definition Syscall_syscall_to_Z (e: Syscall_syscall) : Z :=
  match e with
  | Syscall_Syscall_pid_get => 0
  | Syscall_Syscall_yield => 1
  | Syscall_Syscall_sync => 2
  | Syscall_Syscall_mem_introspect => 3
  | Syscall_Syscall_mem_derive => 4
  | Syscall_Syscall_mem_revoke => 5
  | Syscall_Syscall_mem_delete => 6
  | Syscall_Syscall_mem_grant => 7
  | Syscall_Syscall_tsl_introspect => 8
  | Syscall_Syscall_tsl_derive => 9
  | Syscall_Syscall_tsl_revoke => 10
  | Syscall_Syscall_tsl_delete => 11
  | Syscall_Syscall_tsl_grant => 12
  | Syscall_Syscall_mon_introspect => 13
  | Syscall_Syscall_mon_derive => 14
  | Syscall_Syscall_mon_revoke => 15
  | Syscall_Syscall_mon_delete => 16
  | Syscall_Syscall_mon_grant => 17
  | Syscall_Syscall_mem_set => 18
  | Syscall_Syscall_mon_suspend => 19
  | Syscall_Syscall_mon_yield => 20
  | Syscall_Syscall_mon_reg_get => 21
  | Syscall_Syscall_mon_reg_set => 22
  | Syscall_Syscall_mon_mem_set => 23
  | Syscall_Syscall_vreg_get => 24
  | Syscall_Syscall_vreg_set => 25
  | Syscall_Syscall_mon_vreg_get => 26
  | Syscall_Syscall_mon_vreg_set => 27
  | Syscall_Syscall_max => 28
  end.

Definition Types_reg_t_of_Z (z: Z) : option Types_reg_t :=
  cast_enum [
    Types_Reg_pc;
    Types_Reg_ra;
    Types_Reg_sp;
    Types_Reg_gp;
    Types_Reg_tp;
    Types_Reg_t0;
    Types_Reg_t1;
    Types_Reg_t2;
    Types_Reg_t3;
    Types_Reg_t4;
    Types_Reg_t5;
    Types_Reg_t6;
    Types_Reg_a0;
    Types_Reg_a1;
    Types_Reg_a2;
    Types_Reg_a3;
    Types_Reg_a4;
    Types_Reg_a5;
    Types_Reg_a6;
    Types_Reg_a7;
    Types_Reg_s0;
    Types_Reg_s1;
    Types_Reg_s2;
    Types_Reg_s3;
    Types_Reg_s4;
    Types_Reg_s5;
    Types_Reg_s6;
    Types_Reg_s7;
    Types_Reg_s8;
    Types_Reg_s9;
    Types_Reg_s10;
    Types_Reg_s11
  ] z.

Definition Syscall_syscall_of_Z (z: Z) : option Syscall_syscall :=
  cast_enum [
    Syscall_Syscall_pid_get;
    Syscall_Syscall_yield;
    Syscall_Syscall_sync;
    Syscall_Syscall_mem_introspect;
    Syscall_Syscall_mem_derive;
    Syscall_Syscall_mem_revoke;
    Syscall_Syscall_mem_delete;
    Syscall_Syscall_mem_grant;
    Syscall_Syscall_tsl_introspect;
    Syscall_Syscall_tsl_derive;
    Syscall_Syscall_tsl_revoke;
    Syscall_Syscall_tsl_delete;
    Syscall_Syscall_tsl_grant;
    Syscall_Syscall_mon_introspect;
    Syscall_Syscall_mon_derive;
    Syscall_Syscall_mon_revoke;
    Syscall_Syscall_mon_delete;
    Syscall_Syscall_mon_grant;
    Syscall_Syscall_mem_set;
    Syscall_Syscall_mon_suspend;
    Syscall_Syscall_mon_yield;
    Syscall_Syscall_mon_reg_get;
    Syscall_Syscall_mon_reg_set;
    Syscall_Syscall_mon_mem_set;
    Syscall_Syscall_vreg_get;
    Syscall_Syscall_vreg_set;
    Syscall_Syscall_mon_vreg_get;
    Syscall_Syscall_mon_vreg_set;
    Syscall_Syscall_max
  ] z.

Definition neqb (b1 b2: bool) := negb (eqb b1 b2).

(** * Program *)

Parameter Kernel_ks : Types_kstate.

Definition Platform_num_harts : u64 := 1UL.

Definition Platform_rtchz : u64 := 10000000UL.

Definition Platform_num_mem_caps : u64 := 2UL.

Definition Config_uint64_max : u64 := 18446744073709551615UL.

Definition Config_max_pid : u64 := 4UL.

Definition Config_max_time_fuel : u64 := 32UL.

Definition Config_tsl_table_size : u64 := 32UL.

Definition Config_max_mon_fuel : u64 := 8UL.

Definition Config_mon_table_size : u64 := 32UL.

Definition Config_max_mem_fuel : u64 := 16UL.

Definition Config_mem_table_size : u64 := 32UL.

Definition Config_max_time_slot : u64 := 32UL.

Definition Config_time_slot_us : u64 := 1000UL.

Definition Config_time_slot_ticks : u64 := 10000UL.

Definition Config_max_pmp_slot : u64 := 8UL.

Definition Config_num_regs : u64 := 32UL.

Definition Error_success : i64 := 0L.

Definition Error_invalid_syscall : i64 := (-1)L.

Definition Error_invalid_access : i64 := (-2)L.

Definition Error_invalid_argument : i64 := (-3)L.

Definition Error_invalid_state : i64 := (-4)L.

Definition Types_invalid_pid : u64 := 0UL.

Definition Types_mem_PERM_NONE : u32 := 0U.

Definition Types_mem_PERM_R : u32 := 1U.

Definition Types_mem_PERM_RWX : u32 := 7U.

Definition Types_pmp_MODE_NAPOT : u64 := 24UL.

Definition Types_cap_header_pack (owner: u64) (cfree: u64) (csize: u64) : u64 :=
  (owner |₆₄ (cfree <<₆₄ 16UL)) |₆₄ (csize <<₆₄ 32UL).

Definition Proc_set_reg (ks: Types_kstate) (pid: u64) (regid: Types_reg_t) (value: u64) : option Types_kstate :=
  let pid := pid -₆₄ 1UL in
  let procs := ks.(types_kstate_procs) in
  let* proc := procs.[pid] in
  let* regs := proc.(types_proc_t_regs).[(U64.of_Z (Types_reg_t_to_Z regid)) <- value] in
  let proc := proc <| types_proc_t_regs := regs |> in
  let* procs := procs.[pid <- proc] in
  ret (ks <| types_kstate_procs := procs |>).

Definition Proc_get_reg (ks: Types_kstate) (pid: u64) (regid: Types_reg_t) : option u64 :=
  let* b1 := ks.(types_kstate_procs).[(pid -₆₄ 1UL)] in
  b1.(types_proc_t_regs).[(U64.of_Z (Types_reg_t_to_Z regid))].

Definition Proc_set_reg_idx (ks: Types_kstate) (pid: u64) (reg: u64) (value: u64) : option Types_kstate :=
  let pid := pid -₆₄ 1UL in
  let procs := ks.(types_kstate_procs) in
  let* proc := procs.[pid] in
  let* regs := proc.(types_proc_t_regs).[reg <- value] in
  let proc := proc <| types_proc_t_regs := regs |> in
  let* procs := procs.[pid <- proc] in
  ret (ks <| types_kstate_procs := procs |>).

Definition Proc_get_reg_idx (ks: Types_kstate) (pid: u64) (reg: u64) : option u64 :=
  let* b1 := ks.(types_kstate_procs).[(pid -₆₄ 1UL)] in
  b1.(types_proc_t_regs).[reg].

Definition Proc_get_state (ks: Types_kstate) (pid: u64) : option u64 :=
  let* b1 := ks.(types_kstate_procs).[(pid -₆₄ 1UL)] in
  ret b1.(types_proc_t_state).

Definition Proc_set_state (ks: Types_kstate) (pid: u64) (state: u64) : option Types_kstate :=
  let pid := pid -₆₄ 1UL in
  let procs := ks.(types_kstate_procs) in
  let* proc :=
    let* b1 := procs.[pid] in
    ret (b1 <| types_proc_t_state := state |>)
  in
  let* procs := procs.[pid <- proc] in
  ret (ks <| types_kstate_procs := procs |>).

Definition Proc_proc_STATE_READY : u64 := 0UL.

Definition Proc_proc_STATE_ACQUIRED : u64 := 1UL.

Definition Proc_proc_STATE_SUSPENDED : u64 := 2UL.

Definition Proc_is_busy (ks: Types_kstate) (pid: u64) : option bool :=
  let* b1 := Proc_get_state ks pid in
  ret (Int64.cmpu Cne (b1 &₆₄ Proc_proc_STATE_ACQUIRED) 0UL).

Definition Proc_is_suspended (ks: Types_kstate) (pid: u64) : option bool :=
  let* b1 := Proc_get_state ks pid in
  ret (Int64.cmpu Cne (b1 &₆₄ Proc_proc_STATE_SUSPENDED) 0UL).

Definition Proc_can_acquire (ks: Types_kstate) (pid: u64) : option bool :=
  let flags := Proc_proc_STATE_ACQUIRED |₆₄ Proc_proc_STATE_SUSPENDED in
  let* b1 := Proc_get_state ks pid in
  ret (Int64.eq (b1 &₆₄ flags) 0UL).

Definition Proc_acquire (ks: Types_kstate) (pid: u64) : option Types_kstate :=
  let* state := Proc_get_state ks pid in
  Proc_set_state ks pid (state |₆₄ Proc_proc_STATE_ACQUIRED).

Definition Proc_suspend_set (ks: Types_kstate) (pid: u64) (suspend: bool) : option Types_kstate :=
  let* state :=
    let* b1 := Proc_get_state ks pid in
    ret (b1 &₆₄ (Int64.not Proc_proc_STATE_SUSPENDED))
  in
  if suspend then
    Proc_set_state ks pid (state |₆₄ Proc_proc_STATE_SUSPENDED)
  else
    Proc_set_state ks pid state.

Definition Proc_pmp_cfg_shift (slot: u32) : u64 :=
  (U64.of_u32 slot) <<₆₄ 3UL.

Definition Proc_pmp_set (ks: Types_kstate) (pid: u64) (slot: u32) (conf: u64) (addr: u64) : option Types_kstate :=
  let pid := pid -₆₄ 1UL in
  let procs := ks.(types_kstate_procs) in
  let* proc := procs.[pid] in
  let pmp := proc.(types_proc_t_pmp) in
  let shift := Proc_pmp_cfg_shift slot in
  let byte := conf &₆₄ 255UL in
  let kept := pmp.(types_pmp_t_cfg) &₆₄ (Int64.not (255UL <<₆₄ shift)) in
  let cfg := kept |₆₄ (byte <<₆₄ shift) in
  let* addrs := pmp.(types_pmp_t_addr).[slot <- addr] in
  let pmp := pmp <| types_pmp_t_addr := addrs |> in
  let pmp := pmp <| types_pmp_t_cfg := cfg |> in
  let proc := proc <| types_proc_t_pmp := pmp |> in
  let* procs := procs.[pid <- proc] in
  ret (ks <| types_kstate_procs := procs |>).

Definition Proc_pmp_clear (ks: Types_kstate) (pid: u64) (slot: u32) : option Types_kstate :=
  let pid := pid -₆₄ 1UL in
  let procs := ks.(types_kstate_procs) in
  let* proc := procs.[pid] in
  let pmp := proc.(types_proc_t_pmp) in
  let cfg := pmp.(types_pmp_t_cfg) &₆₄ (Int64.not (255UL <<₆₄ (Proc_pmp_cfg_shift slot))) in
  let* addrs := pmp.(types_pmp_t_addr).[slot <- 0UL] in
  let pmp := pmp <| types_pmp_t_addr := addrs |> in
  let pmp := pmp <| types_pmp_t_cfg := cfg |> in
  let proc := proc <| types_proc_t_pmp := pmp |> in
  let* procs := procs.[pid <- proc] in
  ret (ks <| types_kstate_procs := procs |>).

Definition Proc_pmp_is_set (ks: Types_kstate) (pid: u64) (slot: u32) : option bool :=
  let* b1 := ks.(types_kstate_procs).[(pid -₆₄ 1UL)] in
  ret (Int64.cmpu Cne ((b1.(types_proc_t_pmp).(types_pmp_t_cfg) >>u₆₄ (Proc_pmp_cfg_shift slot)) &₆₄ 255UL) 0UL).

Definition Proc_vreg_TPC : u64 := 0UL.

Definition Proc_vreg_TSP : u64 := 1UL.

Definition Proc_vreg_ECAUSE : u64 := 2UL.

Definition Proc_vreg_EVAL : u64 := 3UL.

Definition Proc_vreg_EPC : u64 := 4UL.

Definition Proc_vreg_ESP : u64 := 5UL.

Definition Proc_valid_vreg (vreg: u64) : bool :=
  Int64.cmpu Cle vreg Proc_vreg_ESP.

Definition Proc_get_vreg (ks: Types_kstate) (pid: u64) (vreg: u64) : option u64 :=
  let* trap :=
    let* b1 := ks.(types_kstate_procs).[(pid -₆₄ 1UL)] in
    ret b1.(types_proc_t_trap)
  in
  if (Int64.eq vreg Proc_vreg_TPC) then
    ret trap.(types_trap_t_tpc)
  else if (Int64.eq vreg Proc_vreg_TSP) then
    ret trap.(types_trap_t_tsp)
  else if (Int64.eq vreg Proc_vreg_ECAUSE) then
    ret trap.(types_trap_t_ecause)
  else if (Int64.eq vreg Proc_vreg_EVAL) then
    ret trap.(types_trap_t_eval)
  else if (Int64.eq vreg Proc_vreg_EPC) then
    ret trap.(types_trap_t_epc)
  else if (Int64.eq vreg Proc_vreg_ESP) then
    ret trap.(types_trap_t_esp)
  else
    ret 0UL.

Definition Proc_set_vreg (ks: Types_kstate) (pid: u64) (vreg: u64) (value: u64) : option Types_kstate :=
  let pid := pid -₆₄ 1UL in
  let procs := ks.(types_kstate_procs) in
  let* proc := procs.[pid] in
  let trap := proc.(types_proc_t_trap) in
  let trap :=
    if (Int64.eq vreg Proc_vreg_TPC) then
      trap <| types_trap_t_tpc := value |>
    else if (Int64.eq vreg Proc_vreg_TSP) then
      trap <| types_trap_t_tsp := value |>
    else if (Int64.eq vreg Proc_vreg_ECAUSE) then
      trap <| types_trap_t_ecause := value |>
    else if (Int64.eq vreg Proc_vreg_EVAL) then
      trap <| types_trap_t_eval := value |>
    else if (Int64.eq vreg Proc_vreg_EPC) then
      trap <| types_trap_t_epc := value |>
    else if (Int64.eq vreg Proc_vreg_ESP) then
      trap <| types_trap_t_esp := value |>
    else
      trap
  in
  let proc := proc <| types_proc_t_trap := trap |> in
  let* procs := procs.[pid <- proc] in
  ret (ks <| types_kstate_procs := procs |>).

Definition Sched_set (sched: list (list Types_frame_t)) (hart: u64) (begin: u64) (pid: u64) (length: u64) : option (list (list Types_frame_t)) :=
  let* hsched := sched.[hart] in
  let* frame :=
    let* b1 := hsched.[begin] in
    ret ((b1 <| types_frame_t_pid := pid |>) <| types_frame_t_length := length |>)
  in
  let* hsched := hsched.[begin <- frame] in
  sched.[hart <- hsched].

Definition Sched_time_of_slot (t: u64) : u64 :=
  t *₆₄ Config_time_slot_ticks.

Definition Sched_sched (ks: Types_kstate) (hart: u64) (t: u64) : option Types_kstate :=
  let* tslot := t modu₆₄ Config_max_time_slot in
  let* pid :=
    let* b1 := ks.(types_kstate_sched).[hart] in
    let* b2 := b1.[tslot] in
    ret b2.(types_frame_t_pid)
  in
  let* length :=
    let* b3 := ks.(types_kstate_sched).[hart] in
    let* b4 := b3.[tslot] in
    ret b4.(types_frame_t_length)
  in
  if (Int64.eq pid Types_invalid_pid) then
    ret ((ks <| types_kstate_active_pid := Types_invalid_pid |>) <| types_kstate_sched_timeout := t +₆₄ 1UL |>)
  else
    let* b5 := Proc_can_acquire ks pid in
    if (negb b5) then
      ret ((ks <| types_kstate_active_pid := Types_invalid_pid |>) <| types_kstate_sched_timeout := t +₆₄ length |>)
    else
      let* ks := Proc_acquire ks pid in
      ret ((ks <| types_kstate_active_pid := pid |>) <| types_kstate_sched_timeout := t +₆₄ length |>).

Definition Exception_handle_mret (proc: Types_proc_t) : option Types_proc_t :=
  let trap := proc.(types_proc_t_trap) in
  let regs := proc.(types_proc_t_regs) in
  let* regs := regs.[(U64.of_Z (Types_reg_t_to_Z Types_Reg_pc)) <- trap.(types_trap_t_epc)] in
  let* regs := regs.[(U64.of_Z (Types_reg_t_to_Z Types_Reg_sp)) <- trap.(types_trap_t_esp)] in
  let proc := proc <| types_proc_t_regs := regs |> in
  let trap := (((trap <| types_trap_t_ecause := 0UL |>) <| types_trap_t_eval := 0UL |>) <| types_trap_t_epc := 0UL |>) <| types_trap_t_esp := 0UL |> in
  ret (proc <| types_proc_t_trap := trap |>).

Definition Exception_handle_delegate (proc: Types_proc_t) (cause: u64) (tval: u64) : option Types_proc_t :=
  let* trap :=
    let* b1 := proc.(types_proc_t_regs).[(U64.of_Z (Types_reg_t_to_Z Types_Reg_pc))] in
    let* b2 := proc.(types_proc_t_regs).[(U64.of_Z (Types_reg_t_to_Z Types_Reg_sp))] in
    ret ((((proc.(types_proc_t_trap) <| types_trap_t_ecause := cause |>) <| types_trap_t_eval := tval |>) <| types_trap_t_epc := b1 |>) <| types_trap_t_esp := b2 |>)
  in
  let proc := proc <| types_proc_t_trap := trap |> in
  let regs := proc.(types_proc_t_regs) in
  let* regs := regs.[(U64.of_Z (Types_reg_t_to_Z Types_Reg_pc)) <- trap.(types_trap_t_tpc)] in
  let* regs := regs.[(U64.of_Z (Types_reg_t_to_Z Types_Reg_sp)) <- trap.(types_trap_t_tsp)] in
  ret (proc <| types_proc_t_regs := regs |>).

Definition Exception_illegal_instruction : u64 := 2UL.

Definition Exception_mret : u64 := 807403635UL.

Definition Exception_handler (ks: Types_kstate) (pid: u64) (cause: u64) (tval: u64) : option Types_kstate :=
  let procs := ks.(types_kstate_procs) in
  let i := pid -₆₄ 1UL in
  let* proc := procs.[i] in
  let* proc :=
    if ((Int64.eq cause Exception_illegal_instruction) && (Int64.eq tval Exception_mret)) then
      Exception_handle_mret proc
    else
      Exception_handle_delegate proc cause tval
  in
  let* procs := procs.[i <- proc] in
  ret (ks <| types_kstate_procs := procs |>).

Definition Tsl_valid_access (ks: Types_kstate) (owner: u64) (i: u64) : option bool :=
  if (Int64.ltu i Config_tsl_table_size) then
    let* b1 := ks.(types_kstate_tsl_table).[i] in
    ret (Int64.eq b1.(types_tsl_t_owner) owner)
  else
    ret false.

Definition Tsl_not_derivable (parent: Types_tsl_t) (csize: u64) (size: u64) : bool :=
  (((Int64.cmpu Cle parent.(types_tsl_t_cfree) csize) || (Int64.cmpu Cgt size parent.(types_tsl_t_free))) || (Int64.eq csize 0UL)) || (Int64.eq size 0UL).

Definition Tsl_delete (ks: Types_kstate) (owner: u64) (i: u64) : option Types_kstate :=
  let* b1 := Tsl_valid_access ks owner i in
  if b1 then
    let tsl_table := ks.(types_kstate_tsl_table) in
    let* cap :=
      let* b2 := tsl_table.[i] in
      ret (b2 <| types_tsl_t_owner := 0UL |>)
    in
    let* tsl_table := tsl_table.[i <- cap] in
    let* sched :=
      if (Int64.cmpu Cgt cap.(types_tsl_t_free) 0UL) then
        Sched_set ks.(types_kstate_sched) cap.(types_tsl_t_hart) cap.(types_tsl_t_base) 0UL cap.(types_tsl_t_free)
      else
        ret ks.(types_kstate_sched)
    in
    ret (((ks <| types_kstate_tsl_table := tsl_table |>) <| types_kstate_sched := sched |>) <| types_kstate_errcode := Error_success |>)
  else
    ret (ks <| types_kstate_errcode := Error_invalid_access |>).

Definition Tsl_derive (ks: Types_kstate) (owner: u64) (i: u64) (csize: u64) (size: u64) : option Types_kstate :=
  let* b1 := Tsl_valid_access ks owner i in
  if b1 then
    let tsl_table := ks.(types_kstate_tsl_table) in
    let* cap_i := tsl_table.[i] in
    if (Tsl_not_derivable cap_i csize size) then
      ret (ks <| types_kstate_errcode := Error_invalid_argument |>)
    else
      let i_base := cap_i.(types_tsl_t_base) in
      let i_free := cap_i.(types_tsl_t_free) -₆₄ size in
      let i_owner := cap_i.(types_tsl_t_owner) in
      let hart := cap_i.(types_tsl_t_hart) in
      let cap_i := (cap_i <| types_tsl_t_cfree := cap_i.(types_tsl_t_cfree) -₆₄ csize |>) <| types_tsl_t_free := i_free |> in
      let* tsl_table := tsl_table.[i <- cap_i] in
      let j := i +₆₄ cap_i.(types_tsl_t_cfree) in
      let j_base := i_base +₆₄ i_free in
      let* cap_j :=
        let* b2 := tsl_table.[j] in
        ret (((((((b2 <| types_tsl_t_owner := i_owner |>) <| types_tsl_t_cfree := csize |>) <| types_tsl_t_csize := csize |>) <| types_tsl_t_hart := hart |>) <| types_tsl_t_base := j_base |>) <| types_tsl_t_size := size |>) <| types_tsl_t_free := size |>)
      in
      let* tsl_table := tsl_table.[j <- cap_j] in
      let* sched :=
        let* b3 := Sched_set ks.(types_kstate_sched) hart i_base i_owner i_free in
        Sched_set b3 hart j_base i_owner size
      in
      ret (((ks <| types_kstate_tsl_table := tsl_table |>) <| types_kstate_sched := sched |>) <| types_kstate_errcode := I64.of_u64 j |>)
  else
    ret (ks <| types_kstate_errcode := Error_invalid_access |>).

Definition Tsl_transfer (ks: Types_kstate) (owner: u64) (i: u64) (target: u64) : option Types_kstate :=
  let* b1 := Tsl_valid_access ks owner i in
  if b1 then
    let tsl_table := ks.(types_kstate_tsl_table) in
    let* cap :=
      let* b2 := tsl_table.[i] in
      ret (b2 <| types_tsl_t_owner := target |>)
    in
    let* sched :=
      if (Int64.cmpu Cgt cap.(types_tsl_t_free) 0UL) then
        Sched_set ks.(types_kstate_sched) cap.(types_tsl_t_hart) cap.(types_tsl_t_base) target cap.(types_tsl_t_free)
      else
        ret ks.(types_kstate_sched)
    in
    let* tsl_table := tsl_table.[i <- cap] in
    ret (((ks <| types_kstate_tsl_table := tsl_table |>) <| types_kstate_sched := sched |>) <| types_kstate_errcode := Error_success |>)
  else
    ret (ks <| types_kstate_errcode := Error_invalid_access |>).

Definition Tsl_revoke_once (ks: Types_kstate) (i: u64) : option Types_kstate :=
  let tsl_table := ks.(types_kstate_tsl_table) in
  let* b1 := tsl_table.[i] in
  let* b2 := tsl_table.[i] in
  if (Int64.ltu b1.(types_tsl_t_cfree) b2.(types_tsl_t_csize)) then
    let* j :=
      let* b3 := tsl_table.[i] in
      ret (i +₆₄ b3.(types_tsl_t_cfree))
    in
    let* j_cfree :=
      let* b4 := tsl_table.[j] in
      ret b4.(types_tsl_t_cfree)
    in
    let* j_free :=
      let* b5 := tsl_table.[j] in
      ret b5.(types_tsl_t_free)
    in
    let* j_hart :=
      let* b6 := tsl_table.[j] in
      ret b6.(types_tsl_t_hart)
    in
    let* j_base :=
      let* b7 := tsl_table.[j] in
      ret b7.(types_tsl_t_base)
    in
    let* cap_i := tsl_table.[i] in
    let i_hart := cap_i.(types_tsl_t_hart) in
    let i_base := cap_i.(types_tsl_t_base) in
    let i_owner := cap_i.(types_tsl_t_owner) in
    let i_free := cap_i.(types_tsl_t_free) +₆₄ j_free in
    let cap_i := (cap_i <| types_tsl_t_cfree := cap_i.(types_tsl_t_cfree) +₆₄ j_cfree |>) <| types_tsl_t_free := i_free |> in
    let errcode := cap_i.(types_tsl_t_csize) -₆₄ cap_i.(types_tsl_t_cfree) in
    let* tsl_table := tsl_table.[i <- cap_i] in
    let* tsl_table :=
      let* b8 := tsl_table.[j] in
      tsl_table.[j <- (((((((b8 <| types_tsl_t_owner := 0UL |>) <| types_tsl_t_cfree := 0UL |>) <| types_tsl_t_csize := 0UL |>) <| types_tsl_t_hart := 0UL |>) <| types_tsl_t_base := 0UL |>) <| types_tsl_t_size := 0UL |>) <| types_tsl_t_free := 0UL |>)]
    in
    let* sched :=
      if (Int64.cmpu Cgt j_free 0UL) then
        let* b9 := Sched_set ks.(types_kstate_sched) j_hart j_base 0UL 0UL in
        Sched_set b9 i_hart i_base i_owner i_free
      else
        ret ks.(types_kstate_sched)
    in
    ret (((ks <| types_kstate_tsl_table := tsl_table |>) <| types_kstate_errcode := I64.of_u64 errcode |>) <| types_kstate_sched := sched |>)
  else
    ret (ks <| types_kstate_errcode := Error_success |>).

Definition Tsl_revoke (ks: Types_kstate) (owner: u64) (i: u64) : option Types_kstate :=
  let* b1 := Tsl_valid_access ks owner i in
  if b1 then
    Tsl_revoke_once ks i
  else
    ret (ks <| types_kstate_errcode := Error_invalid_access |>).

Definition Tsl_introspect_check (ks: Types_kstate) (owner: u64) (i: u64) (j: u64) : option i64 :=
  let* b1 := Tsl_valid_access ks owner i in
  if (negb b1) then
    ret Error_invalid_access
  else
    let* b2 := ks.(types_kstate_tsl_table).[i] in
    if ((Int64.ltu j i) || (Int64.cmpu Cge j (i +₆₄ b2.(types_tsl_t_csize)))) then
      ret Error_invalid_access
    else
      ret Error_success.

Definition Tsl_introspect_raw0 (ks: Types_kstate) (j: u64) : option u64 :=
  let* cap := ks.(types_kstate_tsl_table).[j] in
  ret ((Types_cap_header_pack cap.(types_tsl_t_owner) cap.(types_tsl_t_cfree) cap.(types_tsl_t_csize)) |₆₄ (cap.(types_tsl_t_hart) <<₆₄ 48UL)).

Definition Tsl_introspect_raw1 (ks: Types_kstate) (j: u64) : option u64 :=
  let* cap := ks.(types_kstate_tsl_table).[j] in
  ret ((cap.(types_tsl_t_base) |₆₄ (cap.(types_tsl_t_free) <<₆₄ 16UL)) |₆₄ (cap.(types_tsl_t_size) <<₆₄ 32UL)).

Definition Mon_valid_access (ks: Types_kstate) (owner: u64) (i: u64) : option bool :=
  if (Int64.ltu i Config_mon_table_size) then
    let* b1 := ks.(types_kstate_mon_table).[i] in
    ret (Int64.eq b1.(types_mon_t_owner) owner)
  else
    ret false.

Definition Mon_get_pid (ks: Types_kstate) (owner: u64) (i: u64) : option u64 :=
  let* b1 := Mon_valid_access ks owner i in
  if b1 then
    let* b2 := ks.(types_kstate_mon_table).[i] in
    ret b2.(types_mon_t_pid)
  else
    ret 0UL.

Definition Mon_delete (ks: Types_kstate) (owner: u64) (i: u64) : option Types_kstate :=
  let* b1 := Mon_valid_access ks owner i in
  if b1 then
    let mon_table := ks.(types_kstate_mon_table) in
    let* cap :=
      let* b2 := mon_table.[i] in
      ret (b2 <| types_mon_t_owner := 0UL |>)
    in
    let* mon_table := mon_table.[i <- cap] in
    let ks := ks <| types_kstate_mon_table := mon_table |> in
    ret (ks <| types_kstate_errcode := Error_success |>)
  else
    ret (ks <| types_kstate_errcode := Error_invalid_access |>).

Definition Mon_derive (ks: Types_kstate) (owner: u64) (i: u64) (csize: u64) : option Types_kstate :=
  let* b1 := Mon_valid_access ks owner i in
  if b1 then
    let mon_table := ks.(types_kstate_mon_table) in
    let* cap_i := mon_table.[i] in
    if ((Int64.eq csize 0UL) || (Int64.cmpu Cle cap_i.(types_mon_t_cfree) csize)) then
      ret (ks <| types_kstate_errcode := Error_invalid_argument |>)
    else
      let cap_i := cap_i <| types_mon_t_cfree := cap_i.(types_mon_t_cfree) -₆₄ csize |> in
      let j := i +₆₄ cap_i.(types_mon_t_cfree) in
      let pid := cap_i.(types_mon_t_pid) in
      let i_owner := cap_i.(types_mon_t_owner) in
      let* mon_table := mon_table.[i <- cap_i] in
      let* cap_j :=
        let* b2 := mon_table.[j] in
        ret ((((b2 <| types_mon_t_owner := i_owner |>) <| types_mon_t_cfree := csize |>) <| types_mon_t_csize := csize |>) <| types_mon_t_pid := pid |>)
      in
      let* mon_table := mon_table.[j <- cap_j] in
      let ks := ks <| types_kstate_mon_table := mon_table |> in
      ret (ks <| types_kstate_errcode := I64.of_u64 j |>)
  else
    ret (ks <| types_kstate_errcode := Error_invalid_access |>).

Definition Mon_transfer (ks: Types_kstate) (owner: u64) (i: u64) (new_owner: u64) : option Types_kstate :=
  let* b1 := Mon_valid_access ks owner i in
  if b1 then
    let mon_table := ks.(types_kstate_mon_table) in
    let* cap :=
      let* b2 := mon_table.[i] in
      ret (b2 <| types_mon_t_owner := new_owner |>)
    in
    let* mon_table := mon_table.[i <- cap] in
    let ks := ks <| types_kstate_mon_table := mon_table |> in
    ret (ks <| types_kstate_errcode := Error_success |>)
  else
    ret (ks <| types_kstate_errcode := Error_invalid_access |>).

Definition Mon_revoke_once (ks: Types_kstate) (i: u64) : option Types_kstate :=
  let mon_table := ks.(types_kstate_mon_table) in
  let* b1 := mon_table.[i] in
  let* b2 := mon_table.[i] in
  if (Int64.ltu b1.(types_mon_t_cfree) b2.(types_mon_t_csize)) then
    let* j :=
      let* b3 := mon_table.[i] in
      ret (i +₆₄ b3.(types_mon_t_cfree))
    in
    let* j_cfree :=
      let* b4 := mon_table.[j] in
      ret b4.(types_mon_t_cfree)
    in
    let* cap_i := mon_table.[i] in
    let cap_i := cap_i <| types_mon_t_cfree := cap_i.(types_mon_t_cfree) +₆₄ j_cfree |> in
    let errcode := cap_i.(types_mon_t_csize) -₆₄ cap_i.(types_mon_t_cfree) in
    let* mon_table := mon_table.[i <- cap_i] in
    let* mon_table :=
      let* b5 := mon_table.[j] in
      mon_table.[j <- ((((b5 <| types_mon_t_owner := 0UL |>) <| types_mon_t_cfree := 0UL |>) <| types_mon_t_csize := 0UL |>) <| types_mon_t_pid := 0UL |>)]
    in
    ret ((ks <| types_kstate_mon_table := mon_table |>) <| types_kstate_errcode := I64.of_u64 errcode |>)
  else
    ret (ks <| types_kstate_errcode := Error_success |>).

Definition Mon_revoke (ks: Types_kstate) (owner: u64) (i: u64) : option Types_kstate :=
  let* b1 := Mon_valid_access ks owner i in
  if b1 then
    Mon_revoke_once ks i
  else
    ret (ks <| types_kstate_errcode := Error_invalid_access |>).

Definition Mon_suspend (ks: Types_kstate) (owner: u64) (i: u64) (suspend: bool) : option Types_kstate :=
  let* b1 := Mon_valid_access ks owner i in
  if b1 then
    let* ks :=
      let* b2 := ks.(types_kstate_mon_table).[i] in
      Proc_suspend_set ks b2.(types_mon_t_pid) suspend
    in
    ret (ks <| types_kstate_errcode := Error_success |>)
  else
    ret (ks <| types_kstate_errcode := Error_invalid_access |>).

Definition Mon_yield (ks: Types_kstate) (owner: u64) (i: u64) : option Types_kstate :=
  let* b1 := Mon_valid_access ks owner i in
  if (negb b1) then
    ret (ks <| types_kstate_errcode := Error_invalid_access |>)
  else
    let* target :=
      let* b2 := ks.(types_kstate_mon_table).[i] in
      ret b2.(types_mon_t_pid)
    in
    let* b3 := Proc_can_acquire ks target in
    if (negb b3) then
      ret (ks <| types_kstate_errcode := Error_invalid_state |>)
    else
      let* ks := Proc_acquire ks target in
      ret (((ks <| types_kstate_active_pid := target |>) <| types_kstate_reload := true |>) <| types_kstate_errcode := Error_success |>).

Definition Mon_reg_get_check (ks: Types_kstate) (owner: u64) (i: u64) : option i64 :=
  let* b1 := Mon_valid_access ks owner i in
  if (negb b1) then
    ret Error_invalid_access
  else
    let* b2 := ks.(types_kstate_mon_table).[i] in
    let* b3 := Proc_is_busy ks b2.(types_mon_t_pid) in
    if b3 then
      ret Error_invalid_state
    else
      ret Error_success.

Definition Mon_reg_set (ks: Types_kstate) (owner: u64) (i: u64) (reg: u64) (value: u64) : option Types_kstate :=
  let* b1 := Mon_valid_access ks owner i in
  if (negb b1) then
    ret (ks <| types_kstate_errcode := Error_invalid_access |>)
  else
    let* target :=
      let* b2 := ks.(types_kstate_mon_table).[i] in
      ret b2.(types_mon_t_pid)
    in
    let* b3 := Proc_is_busy ks target in
    if b3 then
      ret (ks <| types_kstate_errcode := Error_invalid_state |>)
    else
      let* ks := Proc_set_reg_idx ks target reg value in
      ret (ks <| types_kstate_errcode := Error_success |>).

Definition Mon_vreg_get_check (ks: Types_kstate) (owner: u64) (i: u64) (vreg: u64) : option i64 :=
  let* b1 := Mon_valid_access ks owner i in
  if (negb b1) then
    ret Error_invalid_access
  else if (negb (Proc_valid_vreg vreg)) then
    ret Error_invalid_argument
  else
    ret Error_success.

Definition Mon_vreg_set (ks: Types_kstate) (owner: u64) (i: u64) (vreg: u64) (value: u64) : option Types_kstate :=
  let* b1 := Mon_valid_access ks owner i in
  if (negb b1) then
    ret (ks <| types_kstate_errcode := Error_invalid_access |>)
  else if (negb (Proc_valid_vreg vreg)) then
    ret (ks <| types_kstate_errcode := Error_invalid_argument |>)
  else
    let* ks :=
      let* b2 := ks.(types_kstate_mon_table).[i] in
      Proc_set_vreg ks b2.(types_mon_t_pid) vreg value
    in
    ret (ks <| types_kstate_errcode := Error_success |>).

Definition Mon_introspect_check (ks: Types_kstate) (owner: u64) (i: u64) (j: u64) : option i64 :=
  let* b1 := Mon_valid_access ks owner i in
  if (negb b1) then
    ret Error_invalid_access
  else
    let* b2 := ks.(types_kstate_mon_table).[i] in
    if ((Int64.ltu j i) || (Int64.cmpu Cge j (i +₆₄ b2.(types_mon_t_csize)))) then
      ret Error_invalid_access
    else
      ret Error_success.

Definition Mon_introspect_raw (ks: Types_kstate) (j: u64) : option u64 :=
  let* cap := ks.(types_kstate_mon_table).[j] in
  ret ((Types_cap_header_pack cap.(types_mon_t_owner) cap.(types_mon_t_cfree) cap.(types_mon_t_csize)) |₆₄ (cap.(types_mon_t_pid) <<₆₄ 48UL)).

Definition Mem_valid_access (ks: Types_kstate) (owner: u64) (i: u64) : option bool :=
  if (Int64.ltu i Config_mem_table_size) then
    let* b1 := ks.(types_kstate_mem_table).[i] in
    ret (Int64.eq b1.(types_mem_t_owner) owner)
  else
    ret false.

Definition Mem_perm_subset (perm: u64) (parent: u32) : bool :=
  Int64.eq (perm &₆₄ (U64.of_u32 parent)) perm.

Definition Mem_perm_valid (perm: u64) : bool :=
  (Int64.eq (perm &₆₄ 6UL) 0UL) || (Int64.eq (perm &₆₄ 1UL) 1UL).

Definition Mem_napot_decode_base (addr: u64) : u64 :=
  ((addr +₆₄ 1UL) &₆₄ addr) <<₆₄ 2UL.

Definition Mem_napot_decode_size (addr: u64) : u64 :=
  (((addr +₆₄ 1UL) ^₆₄ addr) +₆₄ 1UL) <<₆₄ 2UL.

Definition Mem_clear_slot (ks: Types_kstate) (owner: u64) (slot: u32) : option Types_kstate :=
  if ((Int64.cmpu Cne owner Types_invalid_pid) && (Int.cmpu Cne slot 0U)) then
    Proc_pmp_clear ks owner (slot -₃₂ 1U)
  else
    ret ks.

Definition Mem_transfer (ks: Types_kstate) (owner: u64) (i: u64) (new_owner: u64) : option Types_kstate :=
  let* b1 := Mem_valid_access ks owner i in
  if b1 then
    let* ks :=
      let* b2 := ks.(types_kstate_mem_table).[i] in
      Mem_clear_slot ks owner b2.(types_mem_t_slot)
    in
    let mem_table := ks.(types_kstate_mem_table) in
    let* cap :=
      let* b3 := mem_table.[i] in
      ret ((b3 <| types_mem_t_slot := 0U |>) <| types_mem_t_owner := new_owner |>)
    in
    let* mem_table := mem_table.[i <- cap] in
    let ks := ks <| types_kstate_mem_table := mem_table |> in
    ret (ks <| types_kstate_errcode := Error_success |>)
  else
    ret (ks <| types_kstate_errcode := Error_invalid_access |>).

Definition Mem_derivable (parent: Types_mem_t) (csize: u64) (base: u64) (size: u64) (perm: u64) : bool :=
  let pend := parent.(types_mem_t_base) +₆₄ parent.(types_mem_t_size) in
  let cend := base +₆₄ size in
  ((((((Int64.cmpu Cge cend base) && (Int64.cmpu Cne csize 0UL)) && (Int64.ltu csize parent.(types_mem_t_cfree))) && (Int64.cmpu Cne size 0UL)) && (Int64.cmpu Cge base parent.(types_mem_t_base))) && (Int64.ltu cend pend)) && (Mem_perm_subset perm parent.(types_mem_t_rwx)).

Definition Mem_derive (ks: Types_kstate) (owner: u64) (i: u64) (csize: u64) (base: u64) (size: u64) (perm: u64) : option Types_kstate :=
  let* b1 := Mem_valid_access ks owner i in
  if b1 then
    let mem_table := ks.(types_kstate_mem_table) in
    let* cap_i := mem_table.[i] in
    if (negb (Mem_derivable cap_i csize base size perm)) then
      ret (ks <| types_kstate_errcode := Error_invalid_argument |>)
    else
      let cap_i := cap_i <| types_mem_t_cfree := cap_i.(types_mem_t_cfree) -₆₄ csize |> in
      let j := i +₆₄ cap_i.(types_mem_t_cfree) in
      let i_owner := cap_i.(types_mem_t_owner) in
      let* mem_table := mem_table.[i <- cap_i] in
      let* cap_j :=
        let* b2 := mem_table.[j] in
        ret (((((((b2 <| types_mem_t_owner := i_owner |>) <| types_mem_t_cfree := csize |>) <| types_mem_t_csize := csize |>) <| types_mem_t_slot := 0U |>) <| types_mem_t_rwx := U32.of_u64 perm |>) <| types_mem_t_base := base |>) <| types_mem_t_size := size |>)
      in
      let* mem_table := mem_table.[j <- cap_j] in
      let ks := ks <| types_kstate_mem_table := mem_table |> in
      ret (ks <| types_kstate_errcode := I64.of_u64 j |>)
  else
    ret (ks <| types_kstate_errcode := Error_invalid_access |>).

Definition Mem_revoke_once (ks: Types_kstate) (i: u64) : option Types_kstate :=
  let mem_table := ks.(types_kstate_mem_table) in
  let* b1 := mem_table.[i] in
  let* b2 := mem_table.[i] in
  if (Int64.ltu b1.(types_mem_t_cfree) b2.(types_mem_t_csize)) then
    let* j :=
      let* b3 := mem_table.[i] in
      ret (i +₆₄ b3.(types_mem_t_cfree))
    in
    let* j_cfree :=
      let* b4 := mem_table.[j] in
      ret b4.(types_mem_t_cfree)
    in
    let* j_owner :=
      let* b5 := mem_table.[j] in
      ret b5.(types_mem_t_owner)
    in
    let* j_slot :=
      let* b6 := mem_table.[j] in
      ret b6.(types_mem_t_slot)
    in
    let* cap_i := mem_table.[i] in
    let cap_i := cap_i <| types_mem_t_cfree := cap_i.(types_mem_t_cfree) +₆₄ j_cfree |> in
    let errcode := cap_i.(types_mem_t_csize) -₆₄ cap_i.(types_mem_t_cfree) in
    let* mem_table := mem_table.[i <- cap_i] in
    let* mem_table :=
      let* b7 := mem_table.[j] in
      mem_table.[j <- (((((((b7 <| types_mem_t_owner := 0UL |>) <| types_mem_t_cfree := 0UL |>) <| types_mem_t_csize := 0UL |>) <| types_mem_t_slot := 0U |>) <| types_mem_t_rwx := 0U |>) <| types_mem_t_base := 0UL |>) <| types_mem_t_size := 0UL |>)]
    in
    let ks := (ks <| types_kstate_mem_table := mem_table |>) <| types_kstate_errcode := I64.of_u64 errcode |> in
    Mem_clear_slot ks j_owner j_slot
  else
    ret (ks <| types_kstate_errcode := Error_success |>).

Definition Mem_revoke (ks: Types_kstate) (owner: u64) (i: u64) : option Types_kstate :=
  let* b1 := Mem_valid_access ks owner i in
  if b1 then
    Mem_revoke_once ks i
  else
    ret (ks <| types_kstate_errcode := Error_invalid_access |>).

Definition Mem_delete (ks: Types_kstate) (owner: u64) (i: u64) : option Types_kstate :=
  let* b1 := Mem_valid_access ks owner i in
  if b1 then
    let* ks :=
      let* b2 := ks.(types_kstate_mem_table).[i] in
      Mem_clear_slot ks owner b2.(types_mem_t_slot)
    in
    let mem_table := ks.(types_kstate_mem_table) in
    let* cap :=
      let* b3 := mem_table.[i] in
      ret (b3 <| types_mem_t_owner := 0UL |>)
    in
    let* mem_table := mem_table.[i <- cap] in
    let ks := ks <| types_kstate_mem_table := mem_table |> in
    ret (ks <| types_kstate_errcode := Error_success |>)
  else
    ret (ks <| types_kstate_errcode := Error_invalid_access |>).

Definition Mem_pmpconf_byte (raw: u64) : u64 :=
  let perm := (raw >>u₆₄ 56UL) &₆₄ 7UL in
  Types_pmp_MODE_NAPOT |₆₄ perm.

Definition Mem_pmpconf_addr (raw: u64) : u64 :=
  (raw <<₆₄ 8UL) >>u₆₄ 8UL.

Definition Mem_valid_pmpconf (cap: Types_mem_t) (raw: u64) : bool :=
  let perm := (Mem_pmpconf_byte raw) &₆₄ 7UL in
  let addr := Mem_pmpconf_addr raw in
  let base := Mem_napot_decode_base addr in
  let top := base +₆₄ (Mem_napot_decode_size addr) in
  ((((Int64.cmpu Cle cap.(types_mem_t_base) base) && (Int64.cmpu Cle base top)) && (Int64.cmpu Cle top (cap.(types_mem_t_base) +₆₄ cap.(types_mem_t_size)))) && (Mem_perm_subset perm cap.(types_mem_t_rwx))) && (Mem_perm_valid perm).

Definition Mem_pmp_set (ks: Types_kstate) (owner: u64) (i: u64) (reg: u64) (raw: u64) : option Types_kstate :=
  let* b1 := Mem_valid_access ks owner i in
  if (negb b1) then
    ret (ks <| types_kstate_errcode := Error_invalid_access |>)
  else if (Int64.eq reg 0UL) then
    let* ks :=
      let* b2 := ks.(types_kstate_mem_table).[i] in
      Mem_clear_slot ks owner b2.(types_mem_t_slot)
    in
    let mem_table := ks.(types_kstate_mem_table) in
    let* cap :=
      let* b3 := mem_table.[i] in
      ret (b3 <| types_mem_t_slot := 0U |>)
    in
    let* mem_table := mem_table.[i <- cap] in
    let ks := ks <| types_kstate_mem_table := mem_table |> in
    ret (ks <| types_kstate_errcode := Error_success |>)
  else
    let* b4 := ks.(types_kstate_mem_table).[i] in
    if (Int.cmpu Cne b4.(types_mem_t_slot) 0U) then
      ret (ks <| types_kstate_errcode := Error_invalid_state |>)
    else
      let* b5 := Proc_pmp_is_set ks owner (U32.of_u64 (reg -₆₄ 1UL)) in
      if b5 then
        ret (ks <| types_kstate_errcode := Error_invalid_state |>)
      else
        let* b6 := ks.(types_kstate_mem_table).[i] in
        if (negb (Mem_valid_pmpconf b6 raw)) then
          ret (ks <| types_kstate_errcode := Error_invalid_argument |>)
        else
          let* ks := Proc_pmp_set ks owner (U32.of_u64 (reg -₆₄ 1UL)) (Mem_pmpconf_byte raw) (Mem_pmpconf_addr raw) in
          let mem_table := ks.(types_kstate_mem_table) in
          let* cap :=
            let* b7 := mem_table.[i] in
            ret (b7 <| types_mem_t_slot := U32.of_u64 reg |>)
          in
          let* mem_table := mem_table.[i <- cap] in
          let ks := ks <| types_kstate_mem_table := mem_table |> in
          ret (ks <| types_kstate_errcode := Error_success |>).

Definition Mem_introspect_check (ks: Types_kstate) (owner: u64) (i: u64) (j: u64) : option i64 :=
  let* b1 := Mem_valid_access ks owner i in
  if (negb b1) then
    ret Error_invalid_access
  else
    let* b2 := ks.(types_kstate_mem_table).[i] in
    if ((Int64.ltu j i) || (Int64.cmpu Cge j (i +₆₄ b2.(types_mem_t_csize)))) then
      ret Error_invalid_access
    else
      ret Error_success.

Definition Mem_introspect_raw (ks: Types_kstate) (j: u64) : option u64 :=
  let* cap := ks.(types_kstate_mem_table).[j] in
  ret ((Types_cap_header_pack cap.(types_mem_t_owner) cap.(types_mem_t_cfree) cap.(types_mem_t_csize)) |₆₄ ((U64.of_u32 cap.(types_mem_t_rwx)) <<₆₄ 48UL)).

Definition Mem_introspect_base (ks: Types_kstate) (j: u64) : option u64 :=
  let* b1 := ks.(types_kstate_mem_table).[j] in
  ret b1.(types_mem_t_base).

Definition Mem_introspect_size (ks: Types_kstate) (j: u64) : option u64 :=
  let* b1 := ks.(types_kstate_mem_table).[j] in
  ret b1.(types_mem_t_size).

Definition Syscall_pid_get (ks: Types_kstate) (pid: u64) : Types_kstate :=
  ks <| types_kstate_errcode := I64.of_u64 pid |>.

Definition Syscall_keep (ks: Types_kstate) (pid: u64) : Types_kstate :=
  (ks <| types_kstate_active_pid := pid |>) <| types_kstate_reload := false |>.

Definition Syscall_yield (ks: Types_kstate) : Types_kstate :=
  ((ks <| types_kstate_active_pid := Types_invalid_pid |>) <| types_kstate_reload := false |>) <| types_kstate_errcode := Error_success |>.

Definition Syscall_sync (ks: Types_kstate) (pid: u64) : Types_kstate :=
  ((ks <| types_kstate_active_pid := pid |>) <| types_kstate_reload := true |>) <| types_kstate_errcode := Error_success |>.

Definition Syscall_mem_introspect (ks: Types_kstate) (pid: u64) (i: u64) (j: u64) : option Types_kstate :=
  let* err := Mem_introspect_check ks pid i j in
  if (Int64.cmp Cne err Error_success) then
    let* ks := Proc_set_reg ks pid Types_Reg_a1 0UL in
    let* ks := Proc_set_reg ks pid Types_Reg_a2 0UL in
    let* ks := Proc_set_reg ks pid Types_Reg_a3 0UL in
    ret (ks <| types_kstate_errcode := err |>)
  else
    let* raw := Mem_introspect_raw ks j in
    let* base := Mem_introspect_base ks j in
    let* size := Mem_introspect_size ks j in
    let* ks := Proc_set_reg ks pid Types_Reg_a1 raw in
    let* ks := Proc_set_reg ks pid Types_Reg_a2 base in
    let* ks := Proc_set_reg ks pid Types_Reg_a3 size in
    ret (ks <| types_kstate_errcode := Error_success |>).

Definition Syscall_tsl_introspect (ks: Types_kstate) (pid: u64) (i: u64) (j: u64) : option Types_kstate :=
  let* err := Tsl_introspect_check ks pid i j in
  if (Int64.cmp Cne err Error_success) then
    let* ks := Proc_set_reg ks pid Types_Reg_a1 0UL in
    let* ks := Proc_set_reg ks pid Types_Reg_a2 0UL in
    ret (ks <| types_kstate_errcode := err |>)
  else
    let* raw0 := Tsl_introspect_raw0 ks j in
    let* raw1 := Tsl_introspect_raw1 ks j in
    let* ks := Proc_set_reg ks pid Types_Reg_a1 raw0 in
    let* ks := Proc_set_reg ks pid Types_Reg_a2 raw1 in
    ret (ks <| types_kstate_errcode := Error_success |>).

Definition Syscall_mon_introspect (ks: Types_kstate) (pid: u64) (i: u64) (j: u64) : option Types_kstate :=
  let* err := Mon_introspect_check ks pid i j in
  if (Int64.cmp Cne err Error_success) then
    let* ks := Proc_set_reg ks pid Types_Reg_a1 0UL in
    ret (ks <| types_kstate_errcode := err |>)
  else
    let* raw := Mon_introspect_raw ks j in
    let* ks := Proc_set_reg ks pid Types_Reg_a1 raw in
    ret (ks <| types_kstate_errcode := Error_success |>).

Definition Syscall_mem_derive (ks: Types_kstate) (pid: u64) (i: u64) (csize: u64) (base: u64) (size: u64) (perm: u64) : option Types_kstate :=
  let perm := perm &₆₄ 255UL in
  if (Int64.cmpu Cne (perm &₆₄ 7UL) perm) then
    ret (ks <| types_kstate_errcode := Error_invalid_argument |>)
  else
    Mem_derive ks pid i csize base size perm.

Definition Syscall_mem_grant (ks: Types_kstate) (pid: u64) (i: u64) (j: u64) : option Types_kstate :=
  let* target := Mon_get_pid ks pid i in
  if (Int64.eq target Types_invalid_pid) then
    ret (ks <| types_kstate_errcode := Error_invalid_access |>)
  else
    Mem_transfer ks pid j target.

Definition Syscall_tsl_grant (ks: Types_kstate) (pid: u64) (i: u64) (j: u64) : option Types_kstate :=
  let* target := Mon_get_pid ks pid i in
  if (Int64.eq target Types_invalid_pid) then
    ret (ks <| types_kstate_errcode := Error_invalid_access |>)
  else
    Tsl_transfer ks pid j target.

Definition Syscall_mon_grant (ks: Types_kstate) (pid: u64) (i: u64) (j: u64) : option Types_kstate :=
  let* target := Mon_get_pid ks pid i in
  if (Int64.eq target Types_invalid_pid) then
    ret (ks <| types_kstate_errcode := Error_invalid_access |>)
  else
    Mon_transfer ks pid j target.

Definition Syscall_mem_set (ks: Types_kstate) (pid: u64) (i: u64) (reg: u64) (conf: u64) : option Types_kstate :=
  if (Int64.cmpu Cgt reg Config_max_pmp_slot) then
    ret (ks <| types_kstate_errcode := Error_invalid_argument |>)
  else
    Mem_pmp_set ks pid i reg conf.

Definition Syscall_mon_mem_set (ks: Types_kstate) (pid: u64) (i: u64) (j: u64) (reg: u64) (conf: u64) : option Types_kstate :=
  let* target := Mon_get_pid ks pid i in
  if (Int64.eq target Types_invalid_pid) then
    ret (ks <| types_kstate_errcode := Error_invalid_access |>)
  else if (Int64.cmpu Cgt reg Config_max_pmp_slot) then
    ret (ks <| types_kstate_errcode := Error_invalid_argument |>)
  else
    Mem_pmp_set ks target j reg conf.

Definition Syscall_mon_reg_get (ks: Types_kstate) (pid: u64) (i: u64) (reg: u64) : option Types_kstate :=
  if (Int64.cmpu Cge reg Config_num_regs) then
    ret (ks <| types_kstate_errcode := Error_invalid_argument |>)
  else
    let* err := Mon_reg_get_check ks pid i in
    if (Int64.cmp Cne err Error_success) then
      let* ks := Proc_set_reg ks pid Types_Reg_a1 0UL in
      ret (ks <| types_kstate_errcode := err |>)
    else
      let* value :=
        let* b1 := ks.(types_kstate_mon_table).[i] in
        Proc_get_reg_idx ks b1.(types_mon_t_pid) reg
      in
      let* ks := Proc_set_reg ks pid Types_Reg_a1 value in
      ret (ks <| types_kstate_errcode := Error_success |>).

Definition Syscall_mon_reg_set (ks: Types_kstate) (pid: u64) (i: u64) (reg: u64) (value: u64) : option Types_kstate :=
  if (Int64.cmpu Cge reg Config_num_regs) then
    ret (ks <| types_kstate_errcode := Error_invalid_argument |>)
  else
    Mon_reg_set ks pid i reg value.

Definition Syscall_vreg_get (ks: Types_kstate) (pid: u64) (vreg: u64) : option Types_kstate :=
  let* b1 := Proc_get_vreg ks pid vreg in
  ret (ks <| types_kstate_errcode := I64.of_u64 b1 |>).

Definition Syscall_vreg_set (ks: Types_kstate) (pid: u64) (vreg: u64) (value: u64) : option Types_kstate :=
  let* ks := Proc_set_vreg ks pid vreg value in
  ret (ks <| types_kstate_errcode := Error_success |>).

Definition Syscall_mon_vreg_get (ks: Types_kstate) (pid: u64) (i: u64) (vreg: u64) : option Types_kstate :=
  let* err := Mon_vreg_get_check ks pid i vreg in
  if (Int64.cmp Cne err Error_success) then
    ret (ks <| types_kstate_errcode := err |>)
  else
    let* value :=
      let* b1 := ks.(types_kstate_mon_table).[i] in
      Proc_get_vreg ks b1.(types_mon_t_pid) vreg
    in
    let* ks := Proc_set_reg ks pid Types_Reg_a1 value in
    ret (ks <| types_kstate_errcode := Error_success |>).

Definition Syscall_get_ret (ks: Types_kstate) : u64 :=
  U64.of_i64 ks.(types_kstate_errcode).

Definition Syscall_mon_yield (ks: Types_kstate) (pid: u64) (i: u64) : option Types_kstate :=
  let* ks := Mon_yield ks pid i in
  if (Int64.cmp Cne ks.(types_kstate_errcode) Error_success) then
    ret (Syscall_keep ks pid)
  else
    ret ks.

Definition Syscall_dispatch (ks: Types_kstate) (pid: u64) (call: Syscall_syscall) : option Types_kstate :=
  let* a0 := Proc_get_reg ks pid Types_Reg_a0 in
  let* a1 := Proc_get_reg ks pid Types_Reg_a1 in
  let* a2 := Proc_get_reg ks pid Types_Reg_a2 in
  let* a3 := Proc_get_reg ks pid Types_Reg_a3 in
  let* a4 := Proc_get_reg ks pid Types_Reg_a4 in
  match call with
  | Syscall_Syscall_pid_get =>
      let b1 := Syscall_pid_get ks pid in
      ret (Syscall_keep b1 pid)
  | Syscall_Syscall_yield =>
      ret (Syscall_yield ks)
  | Syscall_Syscall_sync =>
      ret (Syscall_sync ks pid)
  | Syscall_Syscall_mem_introspect =>
      let* b2 := Syscall_mem_introspect ks pid a0 a1 in
      ret (Syscall_keep b2 pid)
  | Syscall_Syscall_mem_derive =>
      let* b3 := Syscall_mem_derive ks pid a0 a1 a2 a3 a4 in
      ret (Syscall_keep b3 pid)
  | Syscall_Syscall_mem_revoke =>
      let* b4 := Mem_revoke ks pid a0 in
      ret (Syscall_keep b4 pid)
  | Syscall_Syscall_mem_delete =>
      let* b5 := Mem_delete ks pid a0 in
      ret (Syscall_keep b5 pid)
  | Syscall_Syscall_mem_grant =>
      let* b6 := Syscall_mem_grant ks pid a0 a1 in
      ret (Syscall_keep b6 pid)
  | Syscall_Syscall_tsl_introspect =>
      let* b7 := Syscall_tsl_introspect ks pid a0 a1 in
      ret (Syscall_keep b7 pid)
  | Syscall_Syscall_tsl_derive =>
      let* b8 := Tsl_derive ks pid a0 a1 a2 in
      ret (Syscall_keep b8 pid)
  | Syscall_Syscall_tsl_revoke =>
      let* b9 := Tsl_revoke ks pid a0 in
      ret (Syscall_keep b9 pid)
  | Syscall_Syscall_tsl_delete =>
      let* b10 := Tsl_delete ks pid a0 in
      ret (Syscall_keep b10 pid)
  | Syscall_Syscall_tsl_grant =>
      let* b11 := Syscall_tsl_grant ks pid a0 a1 in
      ret (Syscall_keep b11 pid)
  | Syscall_Syscall_mon_introspect =>
      let* b12 := Syscall_mon_introspect ks pid a0 a1 in
      ret (Syscall_keep b12 pid)
  | Syscall_Syscall_mon_derive =>
      let* b13 := Mon_derive ks pid a0 a1 in
      ret (Syscall_keep b13 pid)
  | Syscall_Syscall_mon_revoke =>
      let* b14 := Mon_revoke ks pid a0 in
      ret (Syscall_keep b14 pid)
  | Syscall_Syscall_mon_delete =>
      let* b15 := Mon_delete ks pid a0 in
      ret (Syscall_keep b15 pid)
  | Syscall_Syscall_mon_grant =>
      let* b16 := Syscall_mon_grant ks pid a0 a1 in
      ret (Syscall_keep b16 pid)
  | Syscall_Syscall_mem_set =>
      let* b17 := Syscall_mem_set ks pid a0 a1 a2 in
      ret (Syscall_keep b17 pid)
  | Syscall_Syscall_mon_suspend =>
      let* b18 := Mon_suspend ks pid a0 (Int64.cmpu Cne a1 0UL) in
      ret (Syscall_keep b18 pid)
  | Syscall_Syscall_mon_yield =>
      Syscall_mon_yield ks pid a0
  | Syscall_Syscall_mon_reg_get =>
      let* b19 := Syscall_mon_reg_get ks pid a0 a1 in
      ret (Syscall_keep b19 pid)
  | Syscall_Syscall_mon_reg_set =>
      let* b20 := Syscall_mon_reg_set ks pid a0 a1 a2 in
      ret (Syscall_keep b20 pid)
  | Syscall_Syscall_mon_mem_set =>
      let* b21 := Syscall_mon_mem_set ks pid a0 a1 a2 a3 in
      ret (Syscall_keep b21 pid)
  | Syscall_Syscall_vreg_get =>
      let* b22 := Syscall_vreg_get ks pid a0 in
      ret (Syscall_keep b22 pid)
  | Syscall_Syscall_vreg_set =>
      let* b23 := Syscall_vreg_set ks pid a0 a1 in
      ret (Syscall_keep b23 pid)
  | Syscall_Syscall_mon_vreg_get =>
      let* b24 := Syscall_mon_vreg_get ks pid a0 a1 in
      ret (Syscall_keep b24 pid)
  | Syscall_Syscall_mon_vreg_set =>
      let* b25 := Mon_vreg_set ks pid a0 a1 a2 in
      ret (Syscall_keep b25 pid)
  | _ =>
      ret (Syscall_keep (ks <| types_kstate_errcode := Error_invalid_syscall |>) pid)
  end.

Definition Syscall_handler (ks: Types_kstate) (pid: u64) : option Types_kstate :=
  let* call := Proc_get_reg ks pid Types_Reg_a7 in
  let* ks :=
    if (Int64.cmpu Cge call (U64.of_Z (Syscall_syscall_to_Z Syscall_Syscall_max))) then
      ret (Syscall_keep (ks <| types_kstate_errcode := Error_invalid_syscall |>) pid)
    else
      let* b1 := Syscall_syscall_of_Z (U64.to_Z call) in
      Syscall_dispatch ks pid b1
  in
  let* pc := Proc_get_reg ks pid Types_Reg_pc in
  let* ks := Proc_set_reg ks pid Types_Reg_pc (pc +₆₄ 4UL) in
  Proc_set_reg ks pid Types_Reg_a0 (U64.of_i64 ks.(types_kstate_errcode)).
