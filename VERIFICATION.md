# Verification of S3K

For engineers working on `theories/Verif`: what is proved and trusted, how the
proofs are organized, and which tactics and commands to use. Details are in the
comments of the `.v` files.

## 1. What is proved

The Barocq implementation (`theories/Barocq/S3K_ShallowR.v`, generated from
`src/`) refines the executable semantics in `theories/ExecSem`, a port of the
HOL4 model of `s3k-verif`. The top-level theorems are in `TopRefine.v`:

| Theorem | Statement, informally |
|---|---|
| `syscall_refine` | If the state satisfies the invariant, the caller is busy, and the syscall number is not 24–27, then `syscall_step` succeeds, its result abstracts to that of `exec_syscall_handler` (state, next process, reload flag), and `repr_wf` is preserved. |
| `sched_refine` | For a hart `h < HART_CNT`, `Sched_sched kb h t` succeeds, its result abstracts to that of `exec_sched`, and `repr_wf` is preserved. The concrete timeout is the abstract one as a 64-bit word. |
| `syscall_step_kinv`, `sched_kinv` | The same, preserving the full invariant `kinv`. |

These are total: the code never fails (no out-of-bounds access), and neither
does the specification.

### Trusted base

`Print Assumptions` on a theorem lists the axioms it uses.

- **Configuration link** (`Config.v`). Six axioms equate the specification's
  dimensions (`HART_CNT`, `PROC_CNT`, `*_TBL_SZ`, `TSLOT_CNT`) with the
  constants of the implementation. `config_values_ok` checks that these values
  satisfy the constraints that the specification assumes
  (`kernel_config` in `ExecSem/config.v`). The timing parameters are not linked.
- **Preservation of `kernel_wf`** (`ExecSem/preservation.v`).
  `exec_syscall_handler_wf` and `exec_sched_wf` are proved in HOL4 and are
  axioms here. Only the `*_kinv` theorems use them.
- **The model of the glue code.** `syscall_step` models `trap.S`, which releases
  the caller after the handler if another process is next.

### Differences between Barocq and the specification

| | Specification | Barocq |
|---|---|---|
| Process identifiers | zero-based, `option` | one-based, `0` for none |
| Next process and reload flag | returned by the handler | fields `active_pid` and `reload` of the state |
| Error code of an operation | returned | field `errcode` of the state |
| Release of the caller when it yields | in the handler (`exec_release`) | in `trap.S`, modelled by `syscall_step` |
| Trap entry, timeout release | `exec_trap_entry`, `exec_sched_yield` | glue code, not covered |
| Scheduler time | `nat` | `u64`, the timeout can wrap around |
| Syscalls 24–27 (virtual registers) | invalid | extensions, excluded by hypothesis |
| `trap` and `pid` of a process | absent | dropped by the abstraction |

## 2. Organization

`Verif/Lib` is generic: it knows Barocq's option monad, arrays and machine
words, but not S3K. The rest of `Verif` configures it through **hooks** (Ltac
definitions that are redefined) and **databases** (filled by commands).

| Files | Content |
|---|---|
| `Lib/` | weakest preconditions, symbolic execution, word arithmetic, generators |
| `*Abs.v` | abstraction functions |
| `CapInv.v`, `KernelInv.v` | invariants |
| `CapTactics.v`, `KernelTactics.v` | S3K-specific tactics |
| `*Spec.v` | specifications of helpers, operations and syscalls |
| `TopRefine.v` | top-level theorems |

## 3. The proof method

### Weakest preconditions

`wp m Q` (`Lib/Wp.v`) says that the option computation `m` returns a value that
satisfies `Q`. In particular, `m` is not `None`.

### Abstraction

`kabs : Types_kstate -> kernel_t` (`KernelAbs.v`) maps concrete states to
abstract ones field by field:

| Concrete | Abstract | Via |
|---|---|---|
| `procs` | `kptable` | `proc_abs` |
| `mon_table`, `tsl_table`, `mem_table` | `kmon_tbl`, `ktsl_tbl`, `kmem_tbl` | `cap_table_abs` |
| `sched` | `ksched` | `sched_abs` |

The other fields are outputs of the kernel and have no abstract counterpart. A
capability slot is empty iff its `cfree` is zero. `id_abs` (also written
`pid_abs`) decodes one-based identifiers.

The three kinds of capabilities implement the class `CapRepr` (`CapAbs.v`). The
abstraction, invariants, read specification and tactics are written once for it.

### Invariant

`kinv kb := repr_wf kb /\ kernel_wf (kabs kb)` (`KernelInv.v`):

- `repr_wf` holds what the abstraction forgets, such as array lengths and empty
  slots being zeroed. Every refinement proof shows that it is preserved.
- `kernel_wf` is the specification's well-formedness. Refinement proofs only
  assume it.

Helpers do not take `kinv`, but the invariants of the components they use, which
follow from it: `procs_wf` for processes, `mon_inv`, `tsl_inv` and `mem_inv`
(instances of `ctable_inv`) for capability tables, and `sched_shape` for the
schedule. They therefore also apply to intermediate states, as in revoke.

### Shapes of specifications

- **Helpers** are specified on the abstraction, so that callers never unfold
  them. A read returns the abstract element; an update returns the updated state
  and the specification's equation for it:

  ```coq
  Lemma Proc_acquire_spec :     (* p is w2n pid - 1 *)
    wp (Proc_acquire kb pid) (fun kb' => exists procs',
      kb' = kb <| types_kstate_procs := procs' |> /\
      ptable_busy_upd p true (array_abs proc_abs kb.(types_kstate_procs)) =
        Some (array_abs proc_abs procs') /\
      procs_wf procs').
  ```

- **Authorization checks** (`{Mon,Tsl,Mem}_valid_access_spec`) are instances of
  `cap_read_spec` (`CapSpec.v`).
- **Operations** have the shape `cap_op_spec kb m a`: `m` succeeds, `a` returns
  the abstraction of its result, and `repr_wf` is preserved.
- **Syscalls** (`SyscallSpec.v`) have the shape `sys_op_spec pid m a`, where `a`
  also includes the epilogue of the specification (`sys_finish`).
  `sys_op_of_cap_op` derives them from operations.

`TopRefine.v` combines the syscalls (`dispatch_refine`) and proves the epilogue
once for all of them (`epilogue`).

## 4. Tactics and commands

### Running code

| Tactic | Purpose |
|---|---|
| `wp_run` | symbolically executes the code, using recorded specifications for calls, and leaves one goal per path |
| `ks_run` | `wp_run` that also simplifies the abstract side with what each step establishes |
| `wp_apply spec` | applies a specification by hand |
| `ks_finish` | closes a final state of an operation: equal abstract states, equal error codes, `repr_wf` |
| `ks_settle` | the first step of `ks_finish`: reduces the abstract side to its result. Useful for looking at a goal that `ks_finish` does not close |
| `sys_arm` | applies the specification `syscall_X_spec` of the syscall in the goal |

### Solving side conditions

These use only the context.

| Tactic | Purpose |
|---|---|
| `word_lia` | linear arithmetic over machine words, `nat` and `Z` |
| `wp_bound` | array bounds and similar arithmetic goals |
| `wp_pre` | preconditions of specifications |
| `wp_cond` | conditions of the code (`b = true`, `b = false`) |

### Simplifying

| Tactic | Purpose |
|---|---|
| `abs_simpl` | pushes abstraction functions through updates and projections |
| `record_simpl` | reduces projections of updated records |
| `field_norm` | `record_simpl`, then the abstractions of particular words |
| `idx_norm` | puts array indices in normal form, everywhere |
| `abs_decide` | takes the `decide`s of the specification that `wp_bound` settles |
| `wp_post_rw` | rewrites with the equations that postconditions gave |
| `wp_merge` | identifies the results of two reads of the same element |
| `lookup_sync` | reads through an update at another index |

### Adding facts

| Tactic | Purpose |
|---|---|
| `kinv_facts` | `repr_wf` and `procs_wf` from `kinv`; `mon_facts` etc. add the invariants of a capability table |
| `cap_bounds` | the bounds of the capability slots in the context |
| `cap_child_facts` | how the child that revoke reads relates to its parent |

### Commands

| Command | Purpose |
|---|---|
| `Elpi Barocq.spec "L"` | makes `wp_run` use the specification `L` for calls of its function |
| `Elpi Barocq.lookup "L"` | adds the facts of `L : t !! i = Some v -> ... -> Q` whenever a run looks up an element and the premises are in the context |
| `Elpi Barocq.abs "F"` | generates the projection and update lemmas of an abstraction function, used by `abs_simpl` |
| `Elpi Barocq.words "M" "prefix"` | generates the values of word constants for `word_lia`, each registered by hand with `Add Zify CstOp` |

### Rewrite databases (`Hint Rewrite`)

| Database | Content |
|---|---|
| `abs` | lemmas about abstraction functions |
| `values` | abstractions of particular words, also rewritten in hypotheses |
| `wp_pure` | the meaning of program functions outside the option monad |
| `wp_norm` | normal form of words and their comparisons |
| `wp_bool` | boolean connectives in conditions of the code |

Lemmas with premises are added `using wp_pre` (or `wp_bound` in `wp_norm`).

### Normal form

Facts are normalized once, when a run adds them to the context; side conditions
only normalize their goal. State specifications in normal form:

- Compare words by value, in `Z` (`Int64.unsigned a < Int64.unsigned b`) or in
  `nat` (`w2n`), or as equations of words. Do not use `Int64.ltu`, `Int64.eq` or
  `Int64.cmpu`.
- Write indices as sums and differences of `w2n` values.

## 5. Typical proofs

Most operations are proved like this one (`MonSpec.v`):

```coq
Theorem mon_delete_spec kb ob ia ib :
  kinv kb -> ob <> Int64.zero -> w2n ib = ia ->
  cap_op_spec kb (Mon_delete kb ob ib) (Some (exec_mon_delete (kabs kb) (w2n ob - 1) ia)).
Proof.
  intros Hinv Hnz <-. mon_facts Hinv.
  unfold cap_op_spec, Mon_delete, exec_mon_delete.
  ks_run; ks_finish.
Qed.
```

Revoke reads a child after an update, and needs its facts before the finish:

```coq
  ks_run. all: idx_norm; lookup_sync; wp_merge; cap_child_facts.
  all: ks_finish.      (* time slices: ks_run; ks_finish *)
```

More is done by hand where the two sides differ, for example in the PMP
configuration check (`Mem_valid_pmpconf_pure`), introspection of empty slots,
yielding to a monitored process, and the epilogue.

## 6. Working on the proofs

### Adding a helper specification

1. State it on the abstraction and in normal form (§3, §4). Its preconditions
   are component invariants and facts about identifiers (`pid <> Int64.zero`,
   `w2n pid - 1 < PROC_CNT`).
2. Prove it, usually with `unfold Helper; wp_run` and a few lines.
3. Record it with `Elpi Barocq.spec "Helper_spec".`
4. Record general facts about the elements of a table with `Barocq.lookup`
   instead of repeating them in postconditions.

### Adding an operation or syscall

State it as `cap_op_spec` or `sys_op_spec`, add the invariants, and try
`ks_run; ks_finish`. Name the theorem for `exec_syscall_X` `syscall_X_spec`, so
that `sys_arm` finds it.

### When a run stops early

`wp_run` and `ks_run` leave the goal where they stopped. To print the reason:

```coq
#[local] Ltac2 Set WpReport.debug := Ltac2.Init.true.
```

| Message | What to do |
|---|---|
| `no specification of C is recorded` | record one, or unfold `C` |
| `no specification of C applies` | a precondition is missing from the context or not in normal form, or the call does not match syntactically |
| `the index is not proved in bounds` | add the invariant of the table; check that the index is in normal form |

### Conventions

- **Extend the databases, not the hooks.** A second `Ltac ... ::=` silently
  replaces the first.
- **`wp_pure` is only for functions of the program.** Word comparisons belong in
  `wp_norm`, lemmas about abstractions in `abs`.
- **Avoid looping rewrites.** `autorewrite` unifies up to unfolding, so a
  right-hand side must not be convertible to an instance of the left-hand side.
- **Names.** `<abstraction>_*` is a fact about an abstraction function
  (`cap_abs_empty`), `<spec function>_abs` a specification function applied to an
  abstraction (`cap_get_abs`), and `<program function>_pure` the meaning of a
  program function (`Mem_derivable_pure`). `wp_*` and `abs_*` tactics are
  generic, `ks_*` tactics are for S3K refinement goals.
- **Find hypotheses by shape**, not by generated names such as `Hpost0`.
- **State facts about large constants in `Z`** (`MEM_ADDR_LIMIT_Z`). In `nat`,
  `2 ^ 56` or `Z.to_nat Int64.max_unsigned` can make `apply` or `done` diverge.
- **Reopen `nat_scope`** after importing `S3K_ShallowR`, which opens `Z_scope`.
- **After regenerating `S3K_ShallowR.v`**, add an `Add Zify CstOp` line to
  `Config.v` for each new constant and remove those of deleted constants.

## 7. Open work

- **Extensions.** Virtual-register syscalls (24–27) and `Exception_handler` are
  not covered. Frame lemmas would show that they change only the registers and
  the `trap` field of processes, besides the outputs.
- **Glue code.** Trap entry and timeout release, against `exec_trap_entry` and
  `exec_sched_yield`, and then each rule of `hart_step` (HOL4).
- **Release of the caller.** Moving it from `trap.S` into Barocq would remove
  `syscall_step` from the trusted base. Releasing before `lock_release` must
  first be shown safe on several harts.
