# Plan: top-level refinement theorems

Goal: prove that the Barocq implementation (`theories/Barocq/S3K_ShallowR.v`,
generated from `src/`) refines the executable semantics (`theories/ExecSem`):

- the Barocq syscall handler implements `exec_syscall_handler`;
- the Barocq scheduler implements `exec_sched`.

The work lives in `theories/Verif` (the weakest-precondition framework, formerly
`theories/Verif2`; see step 1).

The template is the HOL4 word-level model of `s3k-verif`: `wkernel_abs` and
`wkernel_wf` (`src/word/wordAbstractScript.sml`), and the theorems
`wexec_syscall_handler_bisim_wf` and `wexec_sched_bisim_wf`
(`src/word/wordBisimScript.sml`).

## Interface gaps between Barocq and the spec

How the C/assembly glue of `s3k-v2-barocq` calls Barocq (`kern/src/syscall.c`,
`kern/src/sched.c`, `kern/src/trap.S`) determines what the theorems can say.

| | Spec | Barocq |
|---|---|---|
| Caller of a syscall | argument `p` (zero-based) | `active_pid` (one-based), set by the glue |
| Result of a syscall | `(kernel_t, option nat, bool)` | `active_pid` (next process, `0` = idle) and `reload` |
| Release of the caller on `YIELD`, `MON_YIELD` | inside the handler (`exec_release`) | in `trap.S`, after the handler, when the next process differs from the caller |
| Trap entry (`exec_trap_entry`) | function | register save in `trap.S` |
| Timeout release (`exec_sched_yield`) | function | `trap.S`, when `lock_acquire` fails in `syscall.c` |
| Scheduler time | `nat`, result `t + len` | `u64`, `sched_timeout` wraps |
| Syscalls 24-27 (virtual registers) | `invalid_syscall` | extensions |
| Non-`ecall` exceptions (`Exception_handler`) | do not exist | delegated to the process |
| `proc_t.trap`, `proc_t.pid` | do not exist | fields of `proc_t` |
| `Sched::set` | out-of-range writes are no-ops | out-of-range writes fail |
| Configuration (`HART_CNT`, `PROC_CNT`, `*_TBL_SZ`, `TSLOT_CNT`) | opaque `Parameter`s | constants in `Config`/`Platform` |

These deviations are also listed in `s3k-v2-barocq/LIMITATIONS.md`.

Resolved: revoke used to clear only the owner and free extent of the revoked
child, so introspecting a revoked slot returned stale data where the spec
returns zeros. `revoke_once` now writes an all-zero record in all three tables
(commit `9c3c20f`), as the word spec does.

## Top-level theorems

### Syscall

The release of the caller by `trap.S` is modelled in Rocq (decision 2 below):

```coq
Definition syscall_step (kb : Types_kstate) : option Types_kstate :=
  let p := kb.(types_kstate_active_pid) in
  let* kb' := Syscall_handler kb in
  if Int64.eq kb'.(types_kstate_active_pid) p then Some kb'
  else proc_release kb' p.          (* clears the busy bit of p *)

Theorem syscall_refine kb p :
  kinv kb ->                                   (* repr_wf kb /\ kernel_wf (kabs kb) *)
  pid_abs kb.(types_kstate_active_pid) = Some p ->
  ptable_busy_get p (kabs kb).(kptable) = Some true ->
  (forall proc, ptable_get p (kabs kb).(kptable) = Some proc ->
     ~ (24 <= w2n (proc_reg_get proc reg_a7) < 28)) ->   (* a7 ∉ [24, 28) *)
  wp (syscall_step kb) (fun kb' => repr_wf kb' /\
    exec_syscall_handler (kabs kb) p =
      Some (kabs kb', pid_abs kb'.(types_kstate_active_pid),
            kb'.(types_kstate_reload))).
```

### Scheduler

As in HOL4, the timeout is the word of the abstract result
(`n2w finish`), so no overflow hypothesis on `t` is needed:

```coq
Theorem sched_refine kb h t :
  kinv kb -> w2n h < HART_CNT ->
  wp (Sched_sched kb h t) (fun kb' => repr_wf kb' /\ exists fin,
    exec_sched (kabs kb) (w2n h) (w2n t) =
      Some (kabs kb', pid_abs kb'.(types_kstate_active_pid), fin) /\
    kb'.(types_kstate_sched_timeout) = nat_to_int64 fin).
```

### Notes

- `wp` is total correctness, so both theorems also say that the Barocq code does
  not fail, e.g. on an out-of-bounds array access.
- The postconditions require the spec to return `Some`. Per-operation lemmas of
  the form "if the spec returns `Some`, the results correspond"
  (`Rks_err_opt`, currently in `MonAbs.v`) are not enough for a refinement:
  every concrete step must be matched by an abstract one. The `None` branches
  of the spec (inconsistent tables) are excluded by the invariant.
- `errcode` is not abstracted: by the end of the handler it has been written
  to `a0` of the caller.

## Design of the abstraction layer

### Abstraction function

`kabs : Types_kstate -> kernel_t` is a total function, defined field by field,
as `wkernel_abs` in HOL4. It replaces the relation `Rks` with its parameter
`Rrest` and the class `MonFrame`.

| Concrete | Abstract |
|---|---|
| `procs` | `kptable`, by `proc_abs`: `regs` and `state` unchanged, `pmp` (one `cfg` word, 8 addresses) to 8 `pmpconf_t` (byte `i` of `cfg`, address `i`); `trap` and `pid` dropped |
| `tsl_table`, `mon_table`, `mem_table` | `ktsl_tbl`, `kmon_tbl`, `kmem_tbl`, by `cap_table_abs` with a `CapRepr` instance per kind; memory slot `0 ↦ None`, `k ↦ num2pmpreg (k - 1)`; memory permissions by `rwx_decode` of the low byte |
| `sched` | `ksched`, frame `(pid, length) ↦ (pid_abs pid, w2n length)` |
| `sched_timeout`, `active_pid`, `reload`, `errcode` | not abstracted (outputs) |

A slot is empty iff its free extent is zero (`cap_abs`, as now). The invariant
says that an empty slot is the all-zero record (see below).

Where the spec keeps words (`pregs`, `pstate`, PMP addresses), the abstraction
keeps them too, so that there is nothing to prove.

### Generated update lemmas

For every concrete field `g`, `kabs` commutes with an update of `g`: either it
updates the corresponding abstract field, or `g` is not abstracted and `kabs`
is unchanged. Same one level down (`proc_abs`, the `CapRepr` instances).

```coq
kabs (kb <| types_kstate_mon_table := t |>) = kabs kb <| kmon_tbl := mon_table_abs t |>
kabs (kb <| types_kstate_errcode := e |>)   = kabs kb
```

Each is proved by `reflexivity`. An Elpi command next to `Barocq.record`
(`Gen.v`) generates them from a declaration of which concrete field maps to
which abstract field through which function, and registers them in
`barocq.db` under an `"abs"` tag. A refinement goal is then an equation
`kabs kb' = exec_op (kabs kb) ...`, proved by rewriting.

### Combinators

Each combinator comes with its lookup, insert and length lemmas, proved once
(`Abs.v`):

- `id_abs` (one-based identifiers, `0` = none), and a variant with an offset
  for the one-based `u32` PMP slot;
- `array_abs`, and its nesting for the schedule;
- byte fields of a word, for the PMP `cfg`: reading byte `i` after setting byte
  `j` gives the new byte if `i = j`, the old one otherwise. This proves both
  `Proc_pmp_set` and `Proc_pmp_clear`;
- `CapRepr`, extended with a zero record `cr_zero`.

### Helper specifications in terms of the spec's primitives

The spec builds every operation from a few primitives. Each Barocq helper is
specified as "`kabs` of the result is the primitive applied to `kabs` of the
argument", so that operation proofs never unfold a helper:

| Barocq | Spec primitive |
|---|---|
| `Proc_set_reg`, `Proc_set_reg_idx` | `ptable_reg_upd` / `proc_reg_set` |
| `Proc_acquire` | `ptable_busy_upd p true` |
| `Proc_suspend_set` | `ptable_suspend_upd` |
| `Proc_pmp_set`, `Proc_pmp_clear` | `ptable_pmp_upd` |
| `Mem_clear_slot` | `ptable_pmp_try_clear` |
| `Sched_set` | `sched_set` |
| `Mon_valid_access`, `Tsl_valid_access`, `Mem_valid_access` | `cap_owner_get` (done for monitors) |

### Uniform lemma shape, applied automatically

Every operation specification has the same form:

```coq
Definition refines (m : option Types_kstate) (a : option (kernel_t * int64)) :=
  wp m (fun kb' => a = Some (kabs kb', kb'.(types_kstate_errcode)) /\ repr_wf kb').
```

A database maps each Barocq constant to its specification, and `wp_hook`
applies it when `wp_run` meets a call. Adding a specification then needs no
change to the proofs that use it.

### Invariant, in two parts

As `wkernel_wf = kernel_wf (abs ks) ∧ wkernel_repr_wf ks` in HOL4:

- `repr_wf kb`: facts about the encoding only, each local to one field: array
  lengths (`procs`, `regs`, PMP addresses, schedule, tables), empty slots are
  the all-zero record, `cfree ≤ csize` as words. Its preservation follows from
  the update lemmas.
- `kernel_wf (kabs kb)`: the cross-table facts (time slice harts and bases in
  range, owners and monitored processes below `PROC_CNT`, children in range
  are non-empty, schedule entries consistent with time slices). Ported from
  HOL4 (`core/kernelScript.sml`, `capScript.sml`, `schedScript.sml`) into
  `ExecSem`. Refinement proofs only assume it; its preservation by each
  `exec_*` is a property of the spec alone, independent of Barocq.

`cap_wf` (`CapAbs.v`) is no longer an invariant of its own: it collects the
facts about a concrete table that the proofs use, derived from the two parts.

### Robustness to source changes

- Generate the record and enumeration lemmas for every type of the module, as
  `Barocq.words` does for constants, instead of the hand-written list in
  `S3KGen.v` (which still names `Types_ipc_t` and `Types_capty_t`, removed
  from the sources).
- Make the hooks additive (hint databases, or Elpi clauses tagged by record).
  `Ltac ... ::=` (as `wp_side_hook` in `MonAbs.v`) is last-writer-wins: a
  second abstraction file would silently replace the first one's hook. A
  generic `cap_repr_simpl` replaces the per-kind `mon_repr_simpl`.
- Make `w2n` and `ExecSem`'s `int64_to_nat` the same constant, or keep a single
  rewrite for it, instead of a `change` inside a hook.

### Arithmetic: one normal form, eager normalization, one solver

Today several representations are mixed (`w2n`, `Int64.unsigned`,
`Z.to_nat (Int.unsigned _)`, `usize_to_nat`, `int64_to_nat`, large `nat`
constants), normalization is late and piecemeal (`idx_norm`, `w2n_arith`,
`small_word_facts`, asserts by hand), and `wp_side` tries a cascade of six
solvers, so failing goals are slow and the representation in use is hidden.
Symptoms: the 22 s failing side condition of time slice derive, and the
non-terminating `apply` of `repr_mem_slot` (unifying `PMP_CNT` with
`MEM_ADDR_LIMIT = 2 ^ 56` in unary `nat`).

Rule: `Z` appears only inside word lemmas (`Arith.v`, `Bits.v`, the `*_abs`
lemmas of `MemAbs.v`), where `rep_lia` and `repr_elim` do the work.
Refinement proofs and side conditions are in `nat`, over atoms.

- **Normal form.**
  - 64-bit words: atoms `w2n w`; `int64_to_nat` and
    `usize_to_nat (USIZE.of_u64 _)` become `w2n`.
  - 32-bit words: atoms `w2n32 s := Z.to_nat (Int.unsigned s)` (new),
    replacing the raw form and the `U32.of_u64` lemmas.
  - Operations: `w2n (add a b) = w2n a + w2n b`, `w2n (sub a b) = w2n a - w2n b`,
    `w2n (repr n) = n`. The no-wrap side conditions are proved by plain `lia`
    from the smallness bounds posted from the invariant (`cap_bounds`,
    `tsl_slot_facts`, `mem_cap_facts`).
  - Comparisons: `ltu`, `cmpu`, `eq` become `bool_decide` on `nat` (now in
    `wp_norm`), in the same database.
  - Constants: word constants by value ("words"), configuration parameters
    ("config"). Large spec constants (`MEM_ADDR_LIMIT`, `PMP_CNT`, `REG_CNT`)
    are opaque to unification and reach only `lia`, through equations. To
    check: whether `Opaque`/`Strategy` can be exported from `Config.v`.
- **Eager.** One tactic, `arith_norm`, rewrites the goal and the newest
  hypotheses only. It is called by `wp_run` after each step, by `abs_step`, and
  at the start of `wp_side`. It replaces `idx_norm`/`w2n_arith` (about 25 call
  sites), `small_word_facts` and asserts by hand (e.g. `Hsub` in PMP set).
- **One solver.** `wp_side`/`wp_cond`: `done | assumption | lia`, plus
  `congruence` for word equalities that are not arithmetic (owners). The
  cascade and `wp_w2n_facts` are removed. A failing `lia` means a missing
  pattern: add it to the database, not a fallback.
- **Unchanged.** Wrap-around reasoning stays in `Mem_derivable_abs` and
  `Mem_valid_pmpconf_abs` only (guarded user input). Bit operations (PMP
  configuration shifts, `shl_3`) stay local lemmas in `Bits.v`.

Steps, one commit each:
1. Inventory: log the goal shape of every `wp_side`/`wp_cond` call and the
   branch that solves it, over one build.
2. Normal form: `w2n32`, the rewrite database with its side-condition solver,
   `arith_norm`, opaque constants.
3. Switch: the new solver first, the old cascade as a logged fallback; add
   patterns until no proof uses the fallback.
4. Clean up: remove the fallback and the old tactics, migrate the call sites,
   and update the guards of the fact-posting tactics (`cap_bounds`,
   `tsl_slot_facts`, `mem_cap_facts`) to the normalized forms.
5. Measure build times against the current ones (`MonRefine.v` about 57 s,
   `TslRefine.v` about 85 s).
6. Document in the headers of `Arith.v` and `WpTactics.v`.

Risks: rewriting hypotheses eagerly changes their shape, which the fact-posting
tactics and the specification database (preconditions by `eassumption`) must
match (step 4); each rewrite costs a `lia` call, bounded by rewriting only the
goal and new hypotheses (step 5).

## Steps

1. **Housekeeping** (done). Remove `theories/Verif` (it imports `S3K.ExecSem.kstate`
   and `ctx`, which no longer exist). Make `Verif2` the `rocq-s3k-verif`
   package, renamed to `Verif`. Update `_RocqProject`, the `Make` files and
   `theories/dune`.
2. **Generators** (done). Fix `S3KGen.v` for the current embedding, generate lemmas
   for all records and enumerations of the module, make the hooks additive.
3. **Abstraction function** (done). `kabs` (`KernelAbs.v`, with `ProcAbs.v`,
   `TslAbs.v`, `MemAbs.v`, `SchedAbs.v`), and its projection and update lemmas,
   generated by `Barocq.abs` (`Gen.v`). The monitor proofs (`MonRefine.v`) are
   stated on `kabs`: `wp (Mon_op kb ...) (Rks_err (exec_mon_op (kabs kb) ...))`.
4. **Configuration** (done). `Config.v`: axioms equating the `ExecSem`
   parameters with the Barocq constants (decision 3), and a lemma that the
   Barocq values satisfy the axioms of `ExecSem/config.v`. The timing
   parameters are left unlinked until step 11.
5. **Invariant** (done). `kernel_wf` and its parts ported from HOL4 into
   `ExecSem` (`cap.v`, `proc.v`, `sched.v`, `kernel.v`). `KernelInv.v`:
   `repr_wf` and `kinv kb := repr_wf kb ∧ kernel_wf (kabs kb)`. The facts
   about concrete tables that the proofs use (`cap_wf`) are derived from them
   (`cap_wf_of_ctable_wf`, `kinv_mon_wf`); that a child in range is non-empty,
   needed in step 8 for the `None` branches of revoke, also follows from
   `ctable_wf`.
6. **Combinators** (done, § Combinators).
   - `Bits.v`: flags, the low byte, bytes of a word (`byte_at`, set and clear
     of a byte), the PMP shift `j << 3`.
   - `Abs.v`: the index `pid - 1` of a present identifier (`id_abs_index`).
   - `ProcAbs.v`: PMP entries set, cleared and tested (`pmp_abs_set`,
     `pmp_abs_clear`, `pmp_abs_is_set`); the state flags as word operations
     (`proc_busy_set_true_word`, `proc_can_acquire_word`, ...); registers
     (`reg_abs`, `reg_abs_index`).
   - `MemAbs.v`: PMP slots (`word2pmpreg_opt_slot`, `pmp_slot_abs_index`), the
     PMP word of the syscall ABI (`pmpconf_byte_abs`), permissions
     (`perm_subset_abs`, `perm_valid_abs`, `perm_encode_abs`).
   - `SchedAbs.v`: `Sched_set` as `sched_set` (`sched_abs_set`).
   - `KernelAbs.v`: `kabs_eq` also proves updated process tables and
     schedules. When an operation updates several fields, the abstract and
     concrete updates must come in the same order; a commutation lemma may be
     needed in step 9.
   The syscall enumeration is left to step 10.
7. **Helper specifications** (done, § Helper specifications). Each helper gets a
   concrete specification with an exact postcondition (the result state as a
   concrete update of the argument), and the spec primitive it corresponds to
   a commutation lemma (the primitive applied to the abstraction is the
   abstraction of the concrete update). Files per Barocq module: `ProcSpec.v`,
   `SchedSpec.v`, `CapSpec.v`, `MonSpec.v`, `TslSpec.v`, `MemSpec.v`.
   - Infrastructure: a generic process-update lemma, authorization generic
     over `CapRepr`, facts from `kinv` for the preconditions, frame lemmas for
     `repr_wf`.
   - 7.1 registers, 7.2 state flags, 7.3 PMP entries and `Mem_clear_slot`,
     7.4 `Sched_set`, 7.5 `*_valid_access`, 7.6 the checks of derive and PMP
     set (word comparisons against `nat` ones, under the bounds of `repr_wf`),
     7.7 introspection, 7.8 frame lemmas of the virtual-register extensions.
   - The specifications take the concrete slot or process as an argument (its
     lookup as hypothesis), so that the operation proofs choose how to obtain
     it: from `kinv` (`kinv_proc`, `kinv_hsched`, `kinv_mon_wf`, ...) or from a
     previous step.
8. **Uniform lemma shape and specification database** (done).
   - `refines m a` (`Refine.v`): `m` succeeds, `a` is `Some` of the
     abstraction of its result, and `repr_wf` is preserved. Operation theorems
     assume `kinv`. `ks_finish` proves final states, including `repr_wf`
     (`repr_finish`).
   - `cap_wf` has `cap_wf_child_nonempty`, from `ctable_wf`: the `None`
     branches of the specification's revoke are excluded.
   - Specification database (`Gen.v`): `Barocq.spec L` records a
     specification; `wp_run` applies it to calls (`wp_hook`), with its
     preconditions from the context.
   - `abs_step` (`CapTactics.v`): `abs_sync`, owners of authorized
     capabilities, and the decisions of the specification that the side
     condition solver decides.
   - `barocq_simpl` matches the skeleton of left-hand sides before rewriting
     (indexed by head constant); `wp_side` first tries a goal-only `word_lia`.
   - Delete and transfer are now `wp_run; abs_step; ks_finish`. Remaining cost:
     `MonRefine.v` takes about 35 s, mostly in `wp_run` and `ks_finish`.
   - Not done: named postconditions, alias-agnostic rewriting.
9. **Operations** (done). Monitor: delete, transfer, derive, revoke,
   suspend, `reg_set` refined; `Mon_reg_get_check` gives the error code of
   `exec_mon_reg_get`; the virtual register helpers leave `kabs` unchanged.
   `Mon_yield`, introspection and grant are refined with their syscall
   wrappers: their counterparts are `exec_syscall_*`. `MonRefine.v`
   takes about 57 s: a performance round is due before time slices and memory.
   Time slice (`TslRefine.v`): delete, transfer, derive and revoke refined;
   revoke is split into `Tsl_valid_access` and `Tsl_revoke_once`
   (`exec_tsl_revoke_found`). `Sched_set_spec` is stated on `sched_abs`, and
   the facts about slots come from the invariant (`tsl_slot_facts`).
   Arithmetic on table- and slot-bounded words is exact by smallness
   (`small_word_facts`), without wrap reasoning. `TslRefine.v` takes about
   85 s (the `ks_finish` in revoke takes 17 s).
   Memory (`MemRefine.v`): delete, transfer, derive, revoke and PMP set
   refined; revoke is split like time slices (`exec_mem_revoke_found`).
   `Mem_clear_slot` gets the owner's process from the invariant
   (`mem_slots_wf`), and PMP set gets the caller's (`kinv_mem_owner_proc`).
   The checks of derive and PMP set are stated on the abstraction
   (`Mem_derivable_abs`, `Mem_valid_pmpconf_abs`).
   Syscall wrappers (`SyscallRefine.v`): every arm of `Syscall_dispatch` except
   the virtual register extensions, one theorem per arm, stated as
   `sys_refines ob p arm (exec_syscall_* (kabs kb) p ...)`. `sys_finish` is the
   abstract epilogue of the state an arm reaches, with the release of the
   caller when another process was selected. `refines` now also says that the
   operation leaves `active_pid` and `reload` unchanged (`ctl_same`). Result
   registers are written through `kset_reg`.
   The arms assume `kinv kb`, `pid_abs ob = Some p`, `active_pid = ob` and
   `reload = false`; those writing result registers also the caller's process
   with all its registers, and `Mon_yield` that the caller is busy.
10. **Top level** (done, `TopRefine.v`). `syscall_refine`: case analysis on
    `Syscall_syscall` (`dispatch_refine`), matched with `exec_syscall_decode`,
    using the theorems of `SyscallRefine.v`; the concrete epilogue (`pc + 4`,
    `a0`, the release in `syscall_step`) against `sys_finish` (`epilogue`).
    `sched_refine`: a scheduled process exists, by `sched_wf` and the owners
    of time slices (`kinv_sched_proc`). `repr_wf` now records the length of
    the process table and the registers of each process, which the epilogue
    reads after the operation.
11. **Optional.**
    - Models of the glue's trap entry and timeout release, with refinement of
      `exec_trap_entry` and `exec_sched_yield`; then one refinement lemma per
      rule of `hart_step` (HOL4 `src/semantics/sstepScript.sml`).
    - Frame lemma for the extensions (virtual register syscalls and
      `Exception_handler`): they change only the `trap` field and the caller's
      registers.
    - Preservation of `kernel_wf` by the spec's operations: taken as axioms
      from the abstract model in HOL4 (`ExecSem/preservation.v`, from
      `src/proofs/wf/wfExecScript.sml`), used by `syscall_step_kinv` and
      `sched_kinv`. Proving them in Rocq would discharge the axioms.

## Open decisions

1. ~~Revoke~~: resolved, see above.
2. **Releasing the caller.** Either keep it in `trap.S` and model it as
   `syscall_step`, with the model's faithfulness to `trap.S` as a trusted
   assumption (recommended for now), or move it into Barocq, so that the
   theorem covers it. The latter requires that releasing the caller before
   `lock_release` is safe on several harts.
3. ~~Configuration link~~: axioms in `Config.v` (step 4).
