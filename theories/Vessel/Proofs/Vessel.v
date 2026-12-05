From elpi.apps Require Import derive.param2.
From Stdlib Require Import ZArith.
From compcert Require Import Integers.
From BarocqComp Require Import Option.
From S3K.Barocq Require Import S3K_ShallowR.
From S3K.Vessel.Lib Require Import Param WordRel.
From S3K.Vessel.Proofs Require Import Ops.

Local Open Scope option_monad_scope.
Local Open Scope Z_scope.

(** * Vessels: generic versions of the Barocq functions

One definition per Barocq function of the syscall handler and the scheduler
(the exception handler is not covered), with the same structure, written
against the operations [o]. At the Barocq operations ([Conc.ops_C]) each is
convertible to the generated function ([Conc.v]). Values used as numbers
(indices, extents, identifiers, lengths) have type [N], bit-level words have
type [W]; a register read as a number goes through [w2N].

[syscall_step] and [proc_release] are the model of the glue code of
[TopRefine.v]. *)

Section Vessel.

Context {K P PM TR F TC MC EC N W S B E : Type}.
Context (o : Ops K P PM TR F TC MC EC N W S B E).

Definition cap_header_pack_G (owner cfree csize : N) : W :=
  w_or o (w_or o (n2w o owner) (w_shl o (n2w o cfree) (w_lit o 16)))
         (w_shl o (n2w o csize) (w_lit o 32)).

(** ** Processes *)

Definition Proc_set_reg_G (ks : K) (pid : N) (regid : Types_reg_t) (value : W) : option K :=
  let pid := n_sub o pid (n_lit o 1) in
  let procs := ks_procs o ks in
  let* proc := aget o procs pid in
  let* regs := aset o (pr_regs o proc) (reg_idx o regid) value in
  let proc := pr_set_regs o proc regs in
  let* procs := aset o procs pid proc in
  ret (ks_set_procs o ks procs).

Definition Proc_get_reg_G (ks : K) (pid : N) (regid : Types_reg_t) : option W :=
  let* b1 := aget o (ks_procs o ks) (n_sub o pid (n_lit o 1)) in
  aget o (pr_regs o b1) (reg_idx o regid).

Definition Proc_set_reg_idx_G (ks : K) (pid : N) (reg : N) (value : W) : option K :=
  let pid := n_sub o pid (n_lit o 1) in
  let procs := ks_procs o ks in
  let* proc := aget o procs pid in
  let* regs := aset o (pr_regs o proc) reg value in
  let proc := pr_set_regs o proc regs in
  let* procs := aset o procs pid proc in
  ret (ks_set_procs o ks procs).

Definition Proc_get_reg_idx_G (ks : K) (pid : N) (reg : N) : option W :=
  let* b1 := aget o (ks_procs o ks) (n_sub o pid (n_lit o 1)) in
  aget o (pr_regs o b1) reg.

Definition Proc_get_state_G (ks : K) (pid : N) : option W :=
  let* b1 := aget o (ks_procs o ks) (n_sub o pid (n_lit o 1)) in
  ret (pr_state o b1).

Definition Proc_set_state_G (ks : K) (pid : N) (state : W) : option K :=
  let pid := n_sub o pid (n_lit o 1) in
  let procs := ks_procs o ks in
  let* proc :=
    let* b1 := aget o procs pid in
    ret (pr_set_state o b1 state)
  in
  let* procs := aset o procs pid proc in
  ret (ks_set_procs o ks procs).

Definition Proc_is_busy_G (ks : K) (pid : N) : option bool :=
  let* b1 := Proc_get_state_G ks pid in
  ret (w_cmpu o Cne (w_and o b1 (w_lit o 1)) (w_lit o 0)).

Definition Proc_is_suspended_G (ks : K) (pid : N) : option bool :=
  let* b1 := Proc_get_state_G ks pid in
  ret (w_cmpu o Cne (w_and o b1 (w_lit o 2)) (w_lit o 0)).

Definition Proc_can_acquire_G (ks : K) (pid : N) : option bool :=
  let flags := w_or o (w_lit o 1) (w_lit o 2) in
  let* b1 := Proc_get_state_G ks pid in
  ret (w_eq o (w_and o b1 flags) (w_lit o 0)).

Definition Proc_acquire_G (ks : K) (pid : N) : option K :=
  let* state := Proc_get_state_G ks pid in
  Proc_set_state_G ks pid (w_or o state (w_lit o 1)).

Definition Proc_suspend_set_G (ks : K) (pid : N) (suspend : bool) : option K :=
  let* state :=
    let* b1 := Proc_get_state_G ks pid in
    ret (w_and o b1 (w_not o (w_lit o 2)))
  in
  if suspend then
    Proc_set_state_G ks pid (w_or o state (w_lit o 2))
  else
    Proc_set_state_G ks pid state.

Definition Proc_pmp_cfg_shift_G (slot : N) : W :=
  w_shl o (n2w o slot) (w_lit o 3).

Definition Proc_pmp_set_G (ks : K) (pid : N) (slot : N) (conf : W) (addr : W) : option K :=
  let pid := n_sub o pid (n_lit o 1) in
  let procs := ks_procs o ks in
  let* proc := aget o procs pid in
  let pmp := pr_pmp o proc in
  let shift := Proc_pmp_cfg_shift_G slot in
  let byte := w_and o conf (w_lit o 255) in
  let kept := w_and o (pmp_cfg o pmp) (w_not o (w_shl o (w_lit o 255) shift)) in
  let cfg := w_or o kept (w_shl o byte shift) in
  let* addrs := aset o (pmp_addr o pmp) slot addr in
  let pmp := pmp_set_addr o pmp addrs in
  let pmp := pmp_set_cfg o pmp cfg in
  let proc := pr_set_pmp o proc pmp in
  let* procs := aset o procs pid proc in
  ret (ks_set_procs o ks procs).

Definition Proc_pmp_clear_G (ks : K) (pid : N) (slot : N) : option K :=
  let pid := n_sub o pid (n_lit o 1) in
  let procs := ks_procs o ks in
  let* proc := aget o procs pid in
  let pmp := pr_pmp o proc in
  let cfg := w_and o (pmp_cfg o pmp) (w_not o (w_shl o (w_lit o 255) (Proc_pmp_cfg_shift_G slot))) in
  let* addrs := aset o (pmp_addr o pmp) slot (w_lit o 0) in
  let pmp := pmp_set_addr o pmp addrs in
  let pmp := pmp_set_cfg o pmp cfg in
  let proc := pr_set_pmp o proc pmp in
  let* procs := aset o procs pid proc in
  ret (ks_set_procs o ks procs).

Definition Proc_pmp_is_set_G (ks : K) (pid : N) (slot : N) : option bool :=
  let* b1 := aget o (ks_procs o ks) (n_sub o pid (n_lit o 1)) in
  ret (w_cmpu o Cne (w_and o (w_shru o (pmp_cfg o (pr_pmp o b1)) (Proc_pmp_cfg_shift_G slot)) (w_lit o 255)) (w_lit o 0)).

Definition Proc_valid_vreg_G (vreg : W) : bool :=
  w_cmpu o Cle vreg (w_lit o 5).

Definition Proc_get_vreg_G (ks : K) (pid : N) (vreg : W) : option W :=
  let* trap :=
    let* b1 := aget o (ks_procs o ks) (n_sub o pid (n_lit o 1)) in
    ret (pr_trap o b1)
  in
  if w_eq o vreg (w_lit o 0) then ret (tr_tpc o trap)
  else if w_eq o vreg (w_lit o 1) then ret (tr_tsp o trap)
  else if w_eq o vreg (w_lit o 2) then ret (tr_ecause o trap)
  else if w_eq o vreg (w_lit o 3) then ret (tr_eval o trap)
  else if w_eq o vreg (w_lit o 4) then ret (tr_epc o trap)
  else if w_eq o vreg (w_lit o 5) then ret (tr_esp o trap)
  else ret (w_lit o 0).

Definition Proc_set_vreg_G (ks : K) (pid : N) (vreg : W) (value : W) : option K :=
  let pid := n_sub o pid (n_lit o 1) in
  let procs := ks_procs o ks in
  let* proc := aget o procs pid in
  let trap := pr_trap o proc in
  let trap :=
    if w_eq o vreg (w_lit o 0) then tr_set_tpc o trap value
    else if w_eq o vreg (w_lit o 1) then tr_set_tsp o trap value
    else if w_eq o vreg (w_lit o 2) then tr_set_ecause o trap value
    else if w_eq o vreg (w_lit o 3) then tr_set_eval o trap value
    else if w_eq o vreg (w_lit o 4) then tr_set_epc o trap value
    else if w_eq o vreg (w_lit o 5) then tr_set_esp o trap value
    else trap
  in
  let proc := pr_set_trap o proc trap in
  let* procs := aset o procs pid proc in
  ret (ks_set_procs o ks procs).

(** ** Scheduler *)

Definition Sched_set_G (sched : list (list F)) (hart begin pid length : N) : option (list (list F)) :=
  let* hsched := aget o sched hart in
  let* frame :=
    let* b1 := aget o hsched begin in
    ret (fr_set_length o (fr_set_pid o b1 pid) length)
  in
  let* hsched := aset o hsched begin frame in
  aset o sched hart hsched.

Definition Sched_sched_G (ks : K) (hart : N) (t : N) : option K :=
  let* tslot := n_mod o t (n_lit o 32) in
  let* pid :=
    let* b1 := aget o (ks_sched o ks) hart in
    let* b2 := aget o b1 tslot in
    ret (fr_pid o b2)
  in
  let* length :=
    let* b3 := aget o (ks_sched o ks) hart in
    let* b4 := aget o b3 tslot in
    ret (fr_length o b4)
  in
  if n_eq o pid (n_lit o 0) then
    ret (ks_set_timeout o (ks_set_active o ks (n_lit o 0)) (n_add o t (n_lit o 1)))
  else
    let* b5 := Proc_can_acquire_G ks pid in
    if negb b5 then
      ret (ks_set_timeout o (ks_set_active o ks (n_lit o 0)) (n_add o t length))
    else
      let* ks := Proc_acquire_G ks pid in
      ret (ks_set_timeout o (ks_set_active o ks pid) (n_add o t length)).

(** ** Time slice capabilities *)

Definition Tsl_valid_access_G (ks : K) (owner : N) (i : N) : option bool :=
  if n_ltu o i (n_lit o 32) then
    let* b1 := aget o (ks_tsl o ks) i in
    ret (n_eq o (tc_owner o b1) owner)
  else
    ret false.

Definition Tsl_not_derivable_G (parent : TC) (csize : N) (size : N) : bool :=
  orb (orb (orb (n_cmpu o Cle (tc_cfree o parent) csize) (n_cmpu o Cgt size (tc_free o parent)))
           (n_eq o csize (n_lit o 0)))
      (n_eq o size (n_lit o 0)).

Definition Tsl_delete_G (ks : K) (owner : N) (i : N) : option K :=
  let* b1 := Tsl_valid_access_G ks owner i in
  if b1 then
    let tsl_table := ks_tsl o ks in
    let* cap :=
      let* b2 := aget o tsl_table i in
      ret (tc_set_owner o b2 (n_lit o 0))
    in
    let* tsl_table := aset o tsl_table i cap in
    let* sched :=
      if n_cmpu o Cgt (tc_free o cap) (n_lit o 0) then
        Sched_set_G (ks_sched o ks) (tc_hart o cap) (tc_base o cap) (n_lit o 0) (tc_free o cap)
      else
        ret (ks_sched o ks)
    in
    ret (ks_set_err o (ks_set_sched o (ks_set_tsl o ks tsl_table) sched) (e_lit o 0))
  else
    ret (ks_set_err o ks (e_lit o (-2))).

Definition Tsl_derive_G (ks : K) (owner : N) (i : N) (csize : N) (size : N) : option K :=
  let* b1 := Tsl_valid_access_G ks owner i in
  if b1 then
    let tsl_table := ks_tsl o ks in
    let* cap_i := aget o tsl_table i in
    if Tsl_not_derivable_G cap_i csize size then
      ret (ks_set_err o ks (e_lit o (-3)))
    else
      let i_base := tc_base o cap_i in
      let i_free := n_sub o (tc_free o cap_i) size in
      let i_owner := tc_owner o cap_i in
      let hart := tc_hart o cap_i in
      let cap_i := tc_set_free o (tc_set_cfree o cap_i (n_sub o (tc_cfree o cap_i) csize)) i_free in
      let* tsl_table := aset o tsl_table i cap_i in
      let j := n_add o i (tc_cfree o cap_i) in
      let j_base := n_add o i_base i_free in
      let* cap_j :=
        let* b2 := aget o tsl_table j in
        ret (tc_set_free o (tc_set_size o (tc_set_base o (tc_set_hart o (tc_set_csize o
              (tc_set_cfree o (tc_set_owner o b2 i_owner) csize) csize) hart) j_base) size) size)
      in
      let* tsl_table := aset o tsl_table j cap_j in
      let* sched :=
        let* b3 := Sched_set_G (ks_sched o ks) hart i_base i_owner i_free in
        Sched_set_G b3 hart j_base i_owner size
      in
      ret (ks_set_err o (ks_set_sched o (ks_set_tsl o ks tsl_table) sched) (n2e o j))
  else
    ret (ks_set_err o ks (e_lit o (-2))).

Definition Tsl_transfer_G (ks : K) (owner : N) (i : N) (target : N) : option K :=
  let* b1 := Tsl_valid_access_G ks owner i in
  if b1 then
    let tsl_table := ks_tsl o ks in
    let* cap :=
      let* b2 := aget o tsl_table i in
      ret (tc_set_owner o b2 target)
    in
    let* sched :=
      if n_cmpu o Cgt (tc_free o cap) (n_lit o 0) then
        Sched_set_G (ks_sched o ks) (tc_hart o cap) (tc_base o cap) target (tc_free o cap)
      else
        ret (ks_sched o ks)
    in
    let* tsl_table := aset o tsl_table i cap in
    ret (ks_set_err o (ks_set_sched o (ks_set_tsl o ks tsl_table) sched) (e_lit o 0))
  else
    ret (ks_set_err o ks (e_lit o (-2))).

Definition Tsl_revoke_once_G (ks : K) (i : N) : option K :=
  let tsl_table := ks_tsl o ks in
  let* b1 := aget o tsl_table i in
  let* b2 := aget o tsl_table i in
  if n_ltu o (tc_cfree o b1) (tc_csize o b2) then
    let* j :=
      let* b3 := aget o tsl_table i in
      ret (n_add o i (tc_cfree o b3))
    in
    let* j_cfree :=
      let* b4 := aget o tsl_table j in
      ret (tc_cfree o b4)
    in
    let* j_free :=
      let* b5 := aget o tsl_table j in
      ret (tc_free o b5)
    in
    let* j_hart :=
      let* b6 := aget o tsl_table j in
      ret (tc_hart o b6)
    in
    let* j_base :=
      let* b7 := aget o tsl_table j in
      ret (tc_base o b7)
    in
    let* cap_i := aget o tsl_table i in
    let i_hart := tc_hart o cap_i in
    let i_base := tc_base o cap_i in
    let i_owner := tc_owner o cap_i in
    let i_free := n_add o (tc_free o cap_i) j_free in
    let cap_i := tc_set_free o (tc_set_cfree o cap_i (n_add o (tc_cfree o cap_i) j_cfree)) i_free in
    let errcode := n_sub o (tc_csize o cap_i) (tc_cfree o cap_i) in
    let* tsl_table := aset o tsl_table i cap_i in
    let* tsl_table :=
      let* b8 := aget o tsl_table j in
      aset o tsl_table j
        (tc_set_free o (tc_set_size o (tc_set_base o (tc_set_hart o (tc_set_csize o
           (tc_set_cfree o (tc_set_owner o b8 (n_lit o 0)) (n_lit o 0)) (n_lit o 0)) (n_lit o 0))
           (n_lit o 0)) (n_lit o 0)) (n_lit o 0))
    in
    let* sched :=
      if n_cmpu o Cgt j_free (n_lit o 0) then
        let* b9 := Sched_set_G (ks_sched o ks) j_hart j_base (n_lit o 0) (n_lit o 0) in
        Sched_set_G b9 i_hart i_base i_owner i_free
      else
        ret (ks_sched o ks)
    in
    ret (ks_set_sched o (ks_set_err o (ks_set_tsl o ks tsl_table) (n2e o errcode)) sched)
  else
    ret (ks_set_err o ks (e_lit o 0)).

Definition Tsl_revoke_G (ks : K) (owner : N) (i : N) : option K :=
  let* b1 := Tsl_valid_access_G ks owner i in
  if b1 then Tsl_revoke_once_G ks i
  else ret (ks_set_err o ks (e_lit o (-2))).

Definition Tsl_introspect_check_G (ks : K) (owner : N) (i : N) (j : N) : option E :=
  let* b1 := Tsl_valid_access_G ks owner i in
  if negb b1 then
    ret (e_lit o (-2))
  else
    let* b2 := aget o (ks_tsl o ks) i in
    if orb (n_ltu o j i) (n_cmpu o Cge j (n_add o i (tc_csize o b2))) then
      ret (e_lit o (-2))
    else
      ret (e_lit o 0).

Definition Tsl_introspect_raw0_G (ks : K) (j : N) : option W :=
  let* cap := aget o (ks_tsl o ks) j in
  ret (w_or o (cap_header_pack_G (tc_owner o cap) (tc_cfree o cap) (tc_csize o cap))
              (w_shl o (n2w o (tc_hart o cap)) (w_lit o 48))).

Definition Tsl_introspect_raw1_G (ks : K) (j : N) : option W :=
  let* cap := aget o (ks_tsl o ks) j in
  ret (w_or o (w_or o (n2w o (tc_base o cap)) (w_shl o (n2w o (tc_free o cap)) (w_lit o 16)))
              (w_shl o (n2w o (tc_size o cap)) (w_lit o 32))).

(** ** Monitor capabilities *)

Definition Mon_valid_access_G (ks : K) (owner : N) (i : N) : option bool :=
  if n_ltu o i (n_lit o 32) then
    let* b1 := aget o (ks_mon o ks) i in
    ret (n_eq o (mc_owner o b1) owner)
  else
    ret false.

Definition Mon_get_pid_G (ks : K) (owner : N) (i : N) : option N :=
  let* b1 := Mon_valid_access_G ks owner i in
  if b1 then
    let* b2 := aget o (ks_mon o ks) i in
    ret (mc_pid o b2)
  else
    ret (n_lit o 0).

Definition Mon_delete_G (ks : K) (owner : N) (i : N) : option K :=
  let* b1 := Mon_valid_access_G ks owner i in
  if b1 then
    let mon_table := ks_mon o ks in
    let* cap :=
      let* b2 := aget o mon_table i in
      ret (mc_set_owner o b2 (n_lit o 0))
    in
    let* mon_table := aset o mon_table i cap in
    let ks := ks_set_mon o ks mon_table in
    ret (ks_set_err o ks (e_lit o 0))
  else
    ret (ks_set_err o ks (e_lit o (-2))).

Definition Mon_derive_G (ks : K) (owner : N) (i : N) (csize : N) : option K :=
  let* b1 := Mon_valid_access_G ks owner i in
  if b1 then
    let mon_table := ks_mon o ks in
    let* cap_i := aget o mon_table i in
    if orb (n_eq o csize (n_lit o 0)) (n_cmpu o Cle (mc_cfree o cap_i) csize) then
      ret (ks_set_err o ks (e_lit o (-3)))
    else
      let cap_i := mc_set_cfree o cap_i (n_sub o (mc_cfree o cap_i) csize) in
      let j := n_add o i (mc_cfree o cap_i) in
      let pid := mc_pid o cap_i in
      let i_owner := mc_owner o cap_i in
      let* mon_table := aset o mon_table i cap_i in
      let* cap_j :=
        let* b2 := aget o mon_table j in
        ret (mc_set_pid o (mc_set_csize o (mc_set_cfree o (mc_set_owner o b2 i_owner) csize) csize) pid)
      in
      let* mon_table := aset o mon_table j cap_j in
      let ks := ks_set_mon o ks mon_table in
      ret (ks_set_err o ks (n2e o j))
  else
    ret (ks_set_err o ks (e_lit o (-2))).

Definition Mon_transfer_G (ks : K) (owner : N) (i : N) (new_owner : N) : option K :=
  let* b1 := Mon_valid_access_G ks owner i in
  if b1 then
    let mon_table := ks_mon o ks in
    let* cap :=
      let* b2 := aget o mon_table i in
      ret (mc_set_owner o b2 new_owner)
    in
    let* mon_table := aset o mon_table i cap in
    let ks := ks_set_mon o ks mon_table in
    ret (ks_set_err o ks (e_lit o 0))
  else
    ret (ks_set_err o ks (e_lit o (-2))).

Definition Mon_revoke_once_G (ks : K) (i : N) : option K :=
  let mon_table := ks_mon o ks in
  let* b1 := aget o mon_table i in
  let* b2 := aget o mon_table i in
  if n_ltu o (mc_cfree o b1) (mc_csize o b2) then
    let* j :=
      let* b3 := aget o mon_table i in
      ret (n_add o i (mc_cfree o b3))
    in
    let* j_cfree :=
      let* b4 := aget o mon_table j in
      ret (mc_cfree o b4)
    in
    let* cap_i := aget o mon_table i in
    let cap_i := mc_set_cfree o cap_i (n_add o (mc_cfree o cap_i) j_cfree) in
    let errcode := n_sub o (mc_csize o cap_i) (mc_cfree o cap_i) in
    let* mon_table := aset o mon_table i cap_i in
    let* mon_table :=
      let* b5 := aget o mon_table j in
      aset o mon_table j (mc_set_pid o (mc_set_csize o (mc_set_cfree o (mc_set_owner o b5
        (n_lit o 0)) (n_lit o 0)) (n_lit o 0)) (n_lit o 0))
    in
    ret (ks_set_err o (ks_set_mon o ks mon_table) (n2e o errcode))
  else
    ret (ks_set_err o ks (e_lit o 0)).

Definition Mon_revoke_G (ks : K) (owner : N) (i : N) : option K :=
  let* b1 := Mon_valid_access_G ks owner i in
  if b1 then Mon_revoke_once_G ks i
  else ret (ks_set_err o ks (e_lit o (-2))).

Definition Mon_suspend_G (ks : K) (owner : N) (i : N) (suspend : bool) : option K :=
  let* b1 := Mon_valid_access_G ks owner i in
  if b1 then
    let* ks :=
      let* b2 := aget o (ks_mon o ks) i in
      Proc_suspend_set_G ks (mc_pid o b2) suspend
    in
    ret (ks_set_err o ks (e_lit o 0))
  else
    ret (ks_set_err o ks (e_lit o (-2))).

Definition Mon_yield_G (ks : K) (owner : N) (i : N) : option K :=
  let* b1 := Mon_valid_access_G ks owner i in
  if negb b1 then
    ret (ks_set_err o ks (e_lit o (-2)))
  else
    let* target :=
      let* b2 := aget o (ks_mon o ks) i in
      ret (mc_pid o b2)
    in
    let* b3 := Proc_can_acquire_G ks target in
    if negb b3 then
      ret (ks_set_err o ks (e_lit o (-4)))
    else
      let* ks := Proc_acquire_G ks target in
      ret (ks_set_err o (ks_set_reload o (ks_set_active o ks target) true) (e_lit o 0)).

Definition Mon_reg_get_check_G (ks : K) (owner : N) (i : N) : option E :=
  let* b1 := Mon_valid_access_G ks owner i in
  if negb b1 then
    ret (e_lit o (-2))
  else
    let* b2 := aget o (ks_mon o ks) i in
    let* b3 := Proc_is_busy_G ks (mc_pid o b2) in
    if b3 then ret (e_lit o (-4)) else ret (e_lit o 0).

Definition Mon_reg_set_G (ks : K) (owner : N) (i : N) (reg : N) (value : W) : option K :=
  let* b1 := Mon_valid_access_G ks owner i in
  if negb b1 then
    ret (ks_set_err o ks (e_lit o (-2)))
  else
    let* target :=
      let* b2 := aget o (ks_mon o ks) i in
      ret (mc_pid o b2)
    in
    let* b3 := Proc_is_busy_G ks target in
    if b3 then
      ret (ks_set_err o ks (e_lit o (-4)))
    else
      let* ks := Proc_set_reg_idx_G ks target reg value in
      ret (ks_set_err o ks (e_lit o 0)).

Definition Mon_vreg_get_check_G (ks : K) (owner : N) (i : N) (vreg : W) : option E :=
  let* b1 := Mon_valid_access_G ks owner i in
  if negb b1 then ret (e_lit o (-2))
  else if negb (Proc_valid_vreg_G vreg) then ret (e_lit o (-3))
  else ret (e_lit o 0).

Definition Mon_vreg_set_G (ks : K) (owner : N) (i : N) (vreg : W) (value : W) : option K :=
  let* b1 := Mon_valid_access_G ks owner i in
  if negb b1 then
    ret (ks_set_err o ks (e_lit o (-2)))
  else if negb (Proc_valid_vreg_G vreg) then
    ret (ks_set_err o ks (e_lit o (-3)))
  else
    let* ks :=
      let* b2 := aget o (ks_mon o ks) i in
      Proc_set_vreg_G ks (mc_pid o b2) vreg value
    in
    ret (ks_set_err o ks (e_lit o 0)).

Definition Mon_introspect_check_G (ks : K) (owner : N) (i : N) (j : N) : option E :=
  let* b1 := Mon_valid_access_G ks owner i in
  if negb b1 then
    ret (e_lit o (-2))
  else
    let* b2 := aget o (ks_mon o ks) i in
    if orb (n_ltu o j i) (n_cmpu o Cge j (n_add o i (mc_csize o b2))) then
      ret (e_lit o (-2))
    else
      ret (e_lit o 0).

Definition Mon_introspect_raw_G (ks : K) (j : N) : option W :=
  let* cap := aget o (ks_mon o ks) j in
  ret (w_or o (cap_header_pack_G (mc_owner o cap) (mc_cfree o cap) (mc_csize o cap))
              (w_shl o (n2w o (mc_pid o cap)) (w_lit o 48))).

(** ** Memory capabilities *)

Definition Mem_valid_access_G (ks : K) (owner : N) (i : N) : option bool :=
  if n_ltu o i (n_lit o 32) then
    let* b1 := aget o (ks_mem o ks) i in
    ret (n_eq o (ec_owner o b1) owner)
  else
    ret false.

Definition Mem_perm_subset_G (perm : W) (parent : B) : bool :=
  w_eq o (w_and o perm (b2w o parent)) perm.

Definition Mem_perm_valid_G (perm : W) : bool :=
  orb (w_eq o (w_and o perm (w_lit o 6)) (w_lit o 0)) (w_eq o (w_and o perm (w_lit o 1)) (w_lit o 1)).

Definition Mem_napot_decode_base_G (addr : W) : W :=
  w_shl o (w_and o (w_add o addr (w_lit o 1)) addr) (w_lit o 2).

Definition Mem_napot_decode_size_G (addr : W) : W :=
  w_shl o (w_add o (w_xor o (w_add o addr (w_lit o 1)) addr) (w_lit o 1)) (w_lit o 2).

Definition Mem_clear_slot_G (ks : K) (owner : N) (slot : S) : option K :=
  if andb (n_cmpu o Cne owner (n_lit o 0)) (s_ne o slot (s_lit o 0)) then
    Proc_pmp_clear_G ks owner (s2n o (s_sub o slot (s_lit o 1)))
  else
    ret ks.

Definition Mem_transfer_G (ks : K) (owner : N) (i : N) (new_owner : N) : option K :=
  let* b1 := Mem_valid_access_G ks owner i in
  if b1 then
    let* ks :=
      let* b2 := aget o (ks_mem o ks) i in
      Mem_clear_slot_G ks owner (ec_slot o b2)
    in
    let mem_table := ks_mem o ks in
    let* cap :=
      let* b3 := aget o mem_table i in
      ret (ec_set_owner o (ec_set_slot o b3 (s_lit o 0)) new_owner)
    in
    let* mem_table := aset o mem_table i cap in
    let ks := ks_set_mem o ks mem_table in
    ret (ks_set_err o ks (e_lit o 0))
  else
    ret (ks_set_err o ks (e_lit o (-2))).

Definition Mem_derivable_G (parent : EC) (csize : N) (base : N) (size : N) (perm : W) : bool :=
  let pend := n_add o (ec_base o parent) (ec_size o parent) in
  let cend := n_add o base size in
  andb (andb (andb (andb (andb (andb (n_cmpu o Cge cend base) (n_cmpu o Cne csize (n_lit o 0)))
    (n_ltu o csize (ec_cfree o parent))) (n_cmpu o Cne size (n_lit o 0)))
    (n_cmpu o Cge base (ec_base o parent))) (n_ltu o cend pend))
    (Mem_perm_subset_G perm (ec_rwx o parent)).

Definition Mem_derive_G (ks : K) (owner : N) (i : N) (csize : N) (base : N) (size : N) (perm : W) : option K :=
  let* b1 := Mem_valid_access_G ks owner i in
  if b1 then
    let mem_table := ks_mem o ks in
    let* cap_i := aget o mem_table i in
    if negb (Mem_derivable_G cap_i csize base size perm) then
      ret (ks_set_err o ks (e_lit o (-3)))
    else
      let cap_i := ec_set_cfree o cap_i (n_sub o (ec_cfree o cap_i) csize) in
      let j := n_add o i (ec_cfree o cap_i) in
      let i_owner := ec_owner o cap_i in
      let* mem_table := aset o mem_table i cap_i in
      let* cap_j :=
        let* b2 := aget o mem_table j in
        ret (ec_set_size o (ec_set_base o (ec_set_rwx o (ec_set_slot o (ec_set_csize o
              (ec_set_cfree o (ec_set_owner o b2 i_owner) csize) csize) (s_lit o 0)) (w2b o perm))
              base) size)
      in
      let* mem_table := aset o mem_table j cap_j in
      let ks := ks_set_mem o ks mem_table in
      ret (ks_set_err o ks (n2e o j))
  else
    ret (ks_set_err o ks (e_lit o (-2))).

Definition Mem_revoke_once_G (ks : K) (i : N) : option K :=
  let mem_table := ks_mem o ks in
  let* b1 := aget o mem_table i in
  let* b2 := aget o mem_table i in
  if n_ltu o (ec_cfree o b1) (ec_csize o b2) then
    let* j :=
      let* b3 := aget o mem_table i in
      ret (n_add o i (ec_cfree o b3))
    in
    let* j_cfree :=
      let* b4 := aget o mem_table j in
      ret (ec_cfree o b4)
    in
    let* j_owner :=
      let* b5 := aget o mem_table j in
      ret (ec_owner o b5)
    in
    let* j_slot :=
      let* b6 := aget o mem_table j in
      ret (ec_slot o b6)
    in
    let* cap_i := aget o mem_table i in
    let cap_i := ec_set_cfree o cap_i (n_add o (ec_cfree o cap_i) j_cfree) in
    let errcode := n_sub o (ec_csize o cap_i) (ec_cfree o cap_i) in
    let* mem_table := aset o mem_table i cap_i in
    let* mem_table :=
      let* b7 := aget o mem_table j in
      aset o mem_table j
        (ec_set_size o (ec_set_base o (ec_set_rwx o (ec_set_slot o (ec_set_csize o (ec_set_cfree o
           (ec_set_owner o b7 (n_lit o 0)) (n_lit o 0)) (n_lit o 0)) (s_lit o 0)) (b_lit o 0))
           (n_lit o 0)) (n_lit o 0))
    in
    let ks := ks_set_err o (ks_set_mem o ks mem_table) (n2e o errcode) in
    Mem_clear_slot_G ks j_owner j_slot
  else
    ret (ks_set_err o ks (e_lit o 0)).

Definition Mem_revoke_G (ks : K) (owner : N) (i : N) : option K :=
  let* b1 := Mem_valid_access_G ks owner i in
  if b1 then Mem_revoke_once_G ks i
  else ret (ks_set_err o ks (e_lit o (-2))).

Definition Mem_delete_G (ks : K) (owner : N) (i : N) : option K :=
  let* b1 := Mem_valid_access_G ks owner i in
  if b1 then
    let* ks :=
      let* b2 := aget o (ks_mem o ks) i in
      Mem_clear_slot_G ks owner (ec_slot o b2)
    in
    let mem_table := ks_mem o ks in
    let* cap :=
      let* b3 := aget o mem_table i in
      ret (ec_set_owner o b3 (n_lit o 0))
    in
    let* mem_table := aset o mem_table i cap in
    let ks := ks_set_mem o ks mem_table in
    ret (ks_set_err o ks (e_lit o 0))
  else
    ret (ks_set_err o ks (e_lit o (-2))).

Definition Mem_pmpconf_byte_G (raw : W) : W :=
  let perm := w_and o (w_shru o raw (w_lit o 56)) (w_lit o 7) in
  w_or o (w_lit o 24) perm.

Definition Mem_pmpconf_addr_G (raw : W) : W :=
  w_shru o (w_shl o raw (w_lit o 8)) (w_lit o 8).

Definition Mem_valid_pmpconf_G (cap : EC) (raw : W) : bool :=
  let perm := w_and o (Mem_pmpconf_byte_G raw) (w_lit o 7) in
  let addr := Mem_pmpconf_addr_G raw in
  let base := Mem_napot_decode_base_G addr in
  let top := w_add o base (Mem_napot_decode_size_G addr) in
  andb (andb (andb (andb (n_cmpu o Cle (ec_base o cap) (w2N o base)) (w_cmpu o Cle base top))
    (n_cmpu o Cle (w2N o top) (n_add o (ec_base o cap) (ec_size o cap))))
    (Mem_perm_subset_G perm (ec_rwx o cap))) (Mem_perm_valid_G perm).

Definition Mem_pmp_set_G (ks : K) (owner : N) (i : N) (reg : N) (raw : W) : option K :=
  let* b1 := Mem_valid_access_G ks owner i in
  if negb b1 then
    ret (ks_set_err o ks (e_lit o (-2)))
  else if n_eq o reg (n_lit o 0) then
    let* ks :=
      let* b2 := aget o (ks_mem o ks) i in
      Mem_clear_slot_G ks owner (ec_slot o b2)
    in
    let mem_table := ks_mem o ks in
    let* cap :=
      let* b3 := aget o mem_table i in
      ret (ec_set_slot o b3 (s_lit o 0))
    in
    let* mem_table := aset o mem_table i cap in
    let ks := ks_set_mem o ks mem_table in
    ret (ks_set_err o ks (e_lit o 0))
  else
    let* b4 := aget o (ks_mem o ks) i in
    if s_ne o (ec_slot o b4) (s_lit o 0) then
      ret (ks_set_err o ks (e_lit o (-4)))
    else
      let* b5 := Proc_pmp_is_set_G ks owner (n_sub o reg (n_lit o 1)) in
      if b5 then
        ret (ks_set_err o ks (e_lit o (-4)))
      else
        let* b6 := aget o (ks_mem o ks) i in
        if negb (Mem_valid_pmpconf_G b6 raw) then
          ret (ks_set_err o ks (e_lit o (-3)))
        else
          let* ks := Proc_pmp_set_G ks owner (n_sub o reg (n_lit o 1)) (Mem_pmpconf_byte_G raw)
                       (Mem_pmpconf_addr_G raw) in
          let mem_table := ks_mem o ks in
          let* cap :=
            let* b7 := aget o mem_table i in
            ret (ec_set_slot o b7 (n2s o reg))
          in
          let* mem_table := aset o mem_table i cap in
          let ks := ks_set_mem o ks mem_table in
          ret (ks_set_err o ks (e_lit o 0)).

Definition Mem_introspect_check_G (ks : K) (owner : N) (i : N) (j : N) : option E :=
  let* b1 := Mem_valid_access_G ks owner i in
  if negb b1 then
    ret (e_lit o (-2))
  else
    let* b2 := aget o (ks_mem o ks) i in
    if orb (n_ltu o j i) (n_cmpu o Cge j (n_add o i (ec_csize o b2))) then
      ret (e_lit o (-2))
    else
      ret (e_lit o 0).

Definition Mem_introspect_raw_G (ks : K) (j : N) : option W :=
  let* cap := aget o (ks_mem o ks) j in
  ret (w_or o (cap_header_pack_G (ec_owner o cap) (ec_cfree o cap) (ec_csize o cap))
              (w_shl o (b2w o (ec_rwx o cap)) (w_lit o 48))).

Definition Mem_introspect_base_G (ks : K) (j : N) : option W :=
  let* b1 := aget o (ks_mem o ks) j in
  ret (n2w o (ec_base o b1)).

Definition Mem_introspect_size_G (ks : K) (j : N) : option W :=
  let* b1 := aget o (ks_mem o ks) j in
  ret (n2w o (ec_size o b1)).

(** ** Syscalls *)

Definition Syscall_pid_get_G (ks : K) (pid : N) : K :=
  ks_set_err o ks (n2e o pid).

Definition Syscall_yield_G (ks : K) : K :=
  ks_set_err o (ks_set_active o ks (n_lit o 0)) (e_lit o 0).

Definition Syscall_sync_G (ks : K) : K :=
  ks_set_err o (ks_set_reload o ks true) (e_lit o 0).

Definition Syscall_mem_introspect_G (ks : K) (pid : N) (i : N) (j : N) : option K :=
  let* err := Mem_introspect_check_G ks pid i j in
  if e_ne o err (e_lit o 0) then
    let* ks := Proc_set_reg_G ks pid Types_Reg_a1 (w_lit o 0) in
    let* ks := Proc_set_reg_G ks pid Types_Reg_a2 (w_lit o 0) in
    let* ks := Proc_set_reg_G ks pid Types_Reg_a3 (w_lit o 0) in
    ret (ks_set_err o ks err)
  else
    let* raw := Mem_introspect_raw_G ks j in
    let* base := Mem_introspect_base_G ks j in
    let* size := Mem_introspect_size_G ks j in
    let* ks := Proc_set_reg_G ks pid Types_Reg_a1 raw in
    let* ks := Proc_set_reg_G ks pid Types_Reg_a2 base in
    let* ks := Proc_set_reg_G ks pid Types_Reg_a3 size in
    ret (ks_set_err o ks (e_lit o 0)).

Definition Syscall_tsl_introspect_G (ks : K) (pid : N) (i : N) (j : N) : option K :=
  let* err := Tsl_introspect_check_G ks pid i j in
  if e_ne o err (e_lit o 0) then
    let* ks := Proc_set_reg_G ks pid Types_Reg_a1 (w_lit o 0) in
    let* ks := Proc_set_reg_G ks pid Types_Reg_a2 (w_lit o 0) in
    ret (ks_set_err o ks err)
  else
    let* raw0 := Tsl_introspect_raw0_G ks j in
    let* raw1 := Tsl_introspect_raw1_G ks j in
    let* ks := Proc_set_reg_G ks pid Types_Reg_a1 raw0 in
    let* ks := Proc_set_reg_G ks pid Types_Reg_a2 raw1 in
    ret (ks_set_err o ks (e_lit o 0)).

Definition Syscall_mon_introspect_G (ks : K) (pid : N) (i : N) (j : N) : option K :=
  let* err := Mon_introspect_check_G ks pid i j in
  if e_ne o err (e_lit o 0) then
    let* ks := Proc_set_reg_G ks pid Types_Reg_a1 (w_lit o 0) in
    ret (ks_set_err o ks err)
  else
    let* raw := Mon_introspect_raw_G ks j in
    let* ks := Proc_set_reg_G ks pid Types_Reg_a1 raw in
    ret (ks_set_err o ks (e_lit o 0)).

Definition Syscall_mem_derive_G (ks : K) (pid : N) (i : N) (csize : N) (base : N) (size : N) (perm : W) : option K :=
  let perm := w_and o perm (w_lit o 255) in
  if w_cmpu o Cne (w_and o perm (w_lit o 7)) perm then
    ret (ks_set_err o ks (e_lit o (-3)))
  else
    Mem_derive_G ks pid i csize base size perm.

Definition Syscall_mem_grant_G (ks : K) (pid : N) (i : N) (j : N) : option K :=
  let* target := Mon_get_pid_G ks pid i in
  if n_eq o target (n_lit o 0) then
    ret (ks_set_err o ks (e_lit o (-2)))
  else
    Mem_transfer_G ks pid j target.

Definition Syscall_tsl_grant_G (ks : K) (pid : N) (i : N) (j : N) : option K :=
  let* target := Mon_get_pid_G ks pid i in
  if n_eq o target (n_lit o 0) then
    ret (ks_set_err o ks (e_lit o (-2)))
  else
    Tsl_transfer_G ks pid j target.

Definition Syscall_mon_grant_G (ks : K) (pid : N) (i : N) (j : N) : option K :=
  let* target := Mon_get_pid_G ks pid i in
  if n_eq o target (n_lit o 0) then
    ret (ks_set_err o ks (e_lit o (-2)))
  else
    Mon_transfer_G ks pid j target.

Definition Syscall_mem_set_G (ks : K) (pid : N) (i : N) (reg : N) (conf : W) : option K :=
  if n_cmpu o Cgt reg (n_lit o 8) then
    ret (ks_set_err o ks (e_lit o (-3)))
  else
    Mem_pmp_set_G ks pid i reg conf.

Definition Syscall_mon_mem_set_G (ks : K) (pid : N) (i : N) (j : N) (reg : N) (conf : W) : option K :=
  let* target := Mon_get_pid_G ks pid i in
  if n_eq o target (n_lit o 0) then
    ret (ks_set_err o ks (e_lit o (-2)))
  else if n_cmpu o Cgt reg (n_lit o 8) then
    ret (ks_set_err o ks (e_lit o (-3)))
  else
    Mem_pmp_set_G ks target j reg conf.

Definition Syscall_mon_reg_get_G (ks : K) (pid : N) (i : N) (reg : N) : option K :=
  if n_cmpu o Cge reg (n_lit o 32) then
    ret (ks_set_err o ks (e_lit o (-3)))
  else
    let* err := Mon_reg_get_check_G ks pid i in
    if e_ne o err (e_lit o 0) then
      let* ks := Proc_set_reg_G ks pid Types_Reg_a1 (w_lit o 0) in
      ret (ks_set_err o ks err)
    else
      let* value :=
        let* b1 := aget o (ks_mon o ks) i in
        Proc_get_reg_idx_G ks (mc_pid o b1) reg
      in
      let* ks := Proc_set_reg_G ks pid Types_Reg_a1 value in
      ret (ks_set_err o ks (e_lit o 0)).

Definition Syscall_mon_reg_set_G (ks : K) (pid : N) (i : N) (reg : N) (value : W) : option K :=
  if n_cmpu o Cge reg (n_lit o 32) then
    ret (ks_set_err o ks (e_lit o (-3)))
  else
    Mon_reg_set_G ks pid i reg value.

Definition Syscall_vreg_get_G (ks : K) (pid : N) (vreg : W) : option K :=
  let* b1 := Proc_get_vreg_G ks pid vreg in
  ret (ks_set_err o ks (n2e o (w2N o b1))).

Definition Syscall_vreg_set_G (ks : K) (pid : N) (vreg : W) (value : W) : option K :=
  let* ks := Proc_set_vreg_G ks pid vreg value in
  ret (ks_set_err o ks (e_lit o 0)).

Definition Syscall_mon_vreg_get_G (ks : K) (pid : N) (i : N) (vreg : W) : option K :=
  let* err := Mon_vreg_get_check_G ks pid i vreg in
  if e_ne o err (e_lit o 0) then
    ret (ks_set_err o ks err)
  else
    let* value :=
      let* b1 := aget o (ks_mon o ks) i in
      Proc_get_vreg_G ks (mc_pid o b1) vreg
    in
    let* ks := Proc_set_reg_G ks pid Types_Reg_a1 value in
    ret (ks_set_err o ks (e_lit o 0)).

Definition Syscall_dispatch_G (ks : K) (pid : N) (call : Syscall_syscall) : option K :=
  let* a0 := Proc_get_reg_G ks pid Types_Reg_a0 in
  let* a1 := Proc_get_reg_G ks pid Types_Reg_a1 in
  let* a2 := Proc_get_reg_G ks pid Types_Reg_a2 in
  let* a3 := Proc_get_reg_G ks pid Types_Reg_a3 in
  let* a4 := Proc_get_reg_G ks pid Types_Reg_a4 in
  match call with
  | Syscall_Syscall_pid_get => ret (Syscall_pid_get_G ks pid)
  | Syscall_Syscall_yield => ret (Syscall_yield_G ks)
  | Syscall_Syscall_sync => ret (Syscall_sync_G ks)
  | Syscall_Syscall_mem_introspect => Syscall_mem_introspect_G ks pid (w2N o a0) (w2N o a1)
  | Syscall_Syscall_mem_derive =>
      Syscall_mem_derive_G ks pid (w2N o a0) (w2N o a1) (w2N o a2) (w2N o a3) a4
  | Syscall_Syscall_mem_revoke => Mem_revoke_G ks pid (w2N o a0)
  | Syscall_Syscall_mem_delete => Mem_delete_G ks pid (w2N o a0)
  | Syscall_Syscall_mem_grant => Syscall_mem_grant_G ks pid (w2N o a0) (w2N o a1)
  | Syscall_Syscall_tsl_introspect => Syscall_tsl_introspect_G ks pid (w2N o a0) (w2N o a1)
  | Syscall_Syscall_tsl_derive => Tsl_derive_G ks pid (w2N o a0) (w2N o a1) (w2N o a2)
  | Syscall_Syscall_tsl_revoke => Tsl_revoke_G ks pid (w2N o a0)
  | Syscall_Syscall_tsl_delete => Tsl_delete_G ks pid (w2N o a0)
  | Syscall_Syscall_tsl_grant => Syscall_tsl_grant_G ks pid (w2N o a0) (w2N o a1)
  | Syscall_Syscall_mon_introspect => Syscall_mon_introspect_G ks pid (w2N o a0) (w2N o a1)
  | Syscall_Syscall_mon_derive => Mon_derive_G ks pid (w2N o a0) (w2N o a1)
  | Syscall_Syscall_mon_revoke => Mon_revoke_G ks pid (w2N o a0)
  | Syscall_Syscall_mon_delete => Mon_delete_G ks pid (w2N o a0)
  | Syscall_Syscall_mon_grant => Syscall_mon_grant_G ks pid (w2N o a0) (w2N o a1)
  | Syscall_Syscall_mem_set => Syscall_mem_set_G ks pid (w2N o a0) (w2N o a1) a2
  | Syscall_Syscall_mon_suspend => Mon_suspend_G ks pid (w2N o a0) (w_cmpu o Cne a1 (w_lit o 0))
  | Syscall_Syscall_mon_yield => Mon_yield_G ks pid (w2N o a0)
  | Syscall_Syscall_mon_reg_get => Syscall_mon_reg_get_G ks pid (w2N o a0) (w2N o a1)
  | Syscall_Syscall_mon_reg_set => Syscall_mon_reg_set_G ks pid (w2N o a0) (w2N o a1) a2
  | Syscall_Syscall_mon_mem_set => Syscall_mon_mem_set_G ks pid (w2N o a0) (w2N o a1) (w2N o a2) a3
  | Syscall_Syscall_vreg_get => Syscall_vreg_get_G ks pid a0
  | Syscall_Syscall_vreg_set => Syscall_vreg_set_G ks pid a0 a1
  | Syscall_Syscall_mon_vreg_get => Syscall_mon_vreg_get_G ks pid (w2N o a0) a1
  | Syscall_Syscall_mon_vreg_set => Mon_vreg_set_G ks pid (w2N o a0) a1 a2
  | _ => ret (ks_set_err o ks (e_lit o (-1)))
  end.

Definition Syscall_handler_G (ks : K) : option K :=
  let pid := ks_active o ks in
  let ks := ks_set_reload o ks false in
  let* call := Proc_get_reg_G ks pid Types_Reg_a7 in
  let* ks :=
    if w_cmpu o Cge call (w_lit o (Syscall_syscall_to_Z Syscall_Syscall_max)) then
      ret (ks_set_err o ks (e_lit o (-1)))
    else
      let* b1 := sys_decode o call in
      Syscall_dispatch_G ks pid b1
  in
  let* pc := Proc_get_reg_G ks pid Types_Reg_pc in
  let* ks := Proc_set_reg_G ks pid Types_Reg_pc (w_add o pc (w_lit o 4)) in
  Proc_set_reg_G ks pid Types_Reg_a0 (e2w o (ks_err o ks)).

(** ** The model of the glue code ([TopRefine.v]) *)

Definition proc_release_G (ks : K) (pid : N) : option K :=
  let* st := Proc_get_state_G ks pid in
  Proc_set_state_G ks pid (w_and o st (w_not o (w_lit o 1))).

Definition syscall_step_G (ks : K) : option K :=
  let p := ks_active o ks in
  let* ks' := Syscall_handler_G ks in
  if n_eq o (ks_active o ks') p then ret ks' else proc_release_G ks' p.

End Vessel.

(** Parametricity of the vessels: [F_G_R] relates [F_G] at two related
instantiations of the operations. *)
Elpi derive.param2 cap_header_pack_G.
Elpi derive.param2 Proc_set_reg_G.
Elpi derive.param2 Proc_get_reg_G.
Elpi derive.param2 Proc_set_reg_idx_G.
Elpi derive.param2 Proc_get_reg_idx_G.
Elpi derive.param2 Proc_get_state_G.
Elpi derive.param2 Proc_set_state_G.
Elpi derive.param2 Proc_is_busy_G.
Elpi derive.param2 Proc_is_suspended_G.
Elpi derive.param2 Proc_can_acquire_G.
Elpi derive.param2 Proc_acquire_G.
Elpi derive.param2 Proc_suspend_set_G.
Elpi derive.param2 Proc_pmp_cfg_shift_G.
Elpi derive.param2 Proc_pmp_set_G.
Elpi derive.param2 Proc_pmp_clear_G.
Elpi derive.param2 Proc_pmp_is_set_G.
Elpi derive.param2 Proc_valid_vreg_G.
Elpi derive.param2 Proc_get_vreg_G.
Elpi derive.param2 Proc_set_vreg_G.
Elpi derive.param2 Sched_set_G.
Elpi derive.param2 Sched_sched_G.
Elpi derive.param2 Tsl_valid_access_G.
Elpi derive.param2 Tsl_not_derivable_G.
Elpi derive.param2 Tsl_delete_G.
Elpi derive.param2 Tsl_derive_G.
Elpi derive.param2 Tsl_transfer_G.
Elpi derive.param2 Tsl_revoke_once_G.
Elpi derive.param2 Tsl_revoke_G.
Elpi derive.param2 Tsl_introspect_check_G.
Elpi derive.param2 Tsl_introspect_raw0_G.
Elpi derive.param2 Tsl_introspect_raw1_G.
Elpi derive.param2 Mon_valid_access_G.
Elpi derive.param2 Mon_get_pid_G.
Elpi derive.param2 Mon_delete_G.
Elpi derive.param2 Mon_derive_G.
Elpi derive.param2 Mon_transfer_G.
Elpi derive.param2 Mon_revoke_once_G.
Elpi derive.param2 Mon_revoke_G.
Elpi derive.param2 Mon_suspend_G.
Elpi derive.param2 Mon_yield_G.
Elpi derive.param2 Mon_reg_get_check_G.
Elpi derive.param2 Mon_reg_set_G.
Elpi derive.param2 Mon_vreg_get_check_G.
Elpi derive.param2 Mon_vreg_set_G.
Elpi derive.param2 Mon_introspect_check_G.
Elpi derive.param2 Mon_introspect_raw_G.
Elpi derive.param2 Mem_valid_access_G.
Elpi derive.param2 Mem_perm_subset_G.
Elpi derive.param2 Mem_perm_valid_G.
Elpi derive.param2 Mem_napot_decode_base_G.
Elpi derive.param2 Mem_napot_decode_size_G.
Elpi derive.param2 Mem_clear_slot_G.
Elpi derive.param2 Mem_transfer_G.
Elpi derive.param2 Mem_derivable_G.
Elpi derive.param2 Mem_derive_G.
Elpi derive.param2 Mem_revoke_once_G.
Elpi derive.param2 Mem_revoke_G.
Elpi derive.param2 Mem_delete_G.
Elpi derive.param2 Mem_pmpconf_byte_G.
Elpi derive.param2 Mem_pmpconf_addr_G.
Elpi derive.param2 Mem_valid_pmpconf_G.
Elpi derive.param2 Mem_pmp_set_G.
Elpi derive.param2 Mem_introspect_check_G.
Elpi derive.param2 Mem_introspect_raw_G.
Elpi derive.param2 Mem_introspect_base_G.
Elpi derive.param2 Mem_introspect_size_G.
Elpi derive.param2 Syscall_pid_get_G.
Elpi derive.param2 Syscall_yield_G.
Elpi derive.param2 Syscall_sync_G.
Elpi derive.param2 Syscall_mem_introspect_G.
Elpi derive.param2 Syscall_tsl_introspect_G.
Elpi derive.param2 Syscall_mon_introspect_G.
Elpi derive.param2 Syscall_mem_derive_G.
Elpi derive.param2 Syscall_mem_grant_G.
Elpi derive.param2 Syscall_tsl_grant_G.
Elpi derive.param2 Syscall_mon_grant_G.
Elpi derive.param2 Syscall_mem_set_G.
Elpi derive.param2 Syscall_mon_mem_set_G.
Elpi derive.param2 Syscall_mon_reg_get_G.
Elpi derive.param2 Syscall_mon_reg_set_G.
Elpi derive.param2 Syscall_vreg_get_G.
Elpi derive.param2 Syscall_vreg_set_G.
Elpi derive.param2 Syscall_mon_vreg_get_G.
Elpi derive.param2 Syscall_dispatch_G.
Elpi derive.param2 Syscall_handler_G.
Elpi derive.param2 proc_release_G.
Elpi derive.param2 syscall_step_G.
