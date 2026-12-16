# Verification of S3K: proof strategy and automation

This document is for engineers working on `theories/Verif`. It covers what is
proved and what is trusted, how the proofs are organized, and the automation
they rely on, so that you can read an existing proof, write a new one, and work
out why a run stopped. File-level detail lives in the headers of the `.v` files.
This document explains how the pieces fit together.

## 1. What is proved

The target is the shallow embedding of the Barocq implementation
(`theories/Barocq/S3K_ShallowR.v`, generated from `src/`). The specification is
the executable semantics in `theories/ExecSem`, a port of the HOL4 model of
`s3k-verif`. The top-level theorems are in `theories/Verif/TopRefine.v`:

| Theorem | Statement, informally |
|---|---|
| `syscall_refine` | From a state satisfying the invariant, where the caller `p` is the active, busy process and does not request a virtual-register syscall (numbers 24–27), `syscall_step` succeeds. Its result abstracts to the result of `exec_syscall_handler (kabs kb) p` (state, next process, reload flag), and `repr_wf` is preserved. |
| `sched_refine` | For a hart `h < HART_CNT`, `Sched_sched kb h t` succeeds and abstracts to `exec_sched (kabs kb) h t`. The concrete timeout is the word of the abstract end of the slot. |
| `syscall_step_kinv`, `sched_kinv` | The same, with the full invariant `kinv` preserved. |

`wp` is total correctness, so each theorem also says that the Barocq code does
not fail: no out-of-bounds array access, no `None` from a helper. The
postconditions require the specification to return `Some`, so every concrete
step is matched by an abstract one. The invariant rules out the `None` branches
of the specification (inconsistent tables).

### Trusted base

These are all the axioms in the development (`grep Axiom theories`). `Print Assumptions` on a top-level theorem lists the ones it uses.

- **Configuration constraints** (`ExecSem/config.v`). `kernel_config` states the
  constraints the specification places on its dimensions, which are opaque
  `Parameter`s.
- **Configuration link** (`Verif/Config.v`). Six axioms equate the
  specification's `Parameter`s (`HART_CNT`, `PROC_CNT`, `*_TBL_SZ`,
  `TSLOT_CNT`) with the implementation's constants. `config_values_ok`
  checks that these values satisfy the specification's own axioms
  (`ExecSem/config.v`), so the axioms are consistent. The timing parameters
  are not linked: the kernel state does not use them.
- **Preservation of `kernel_wf`** (`ExecSem/preservation.v`).
  `exec_syscall_handler_wf` and `exec_sched_wf` are theorems of the HOL4 model
  (`wfExecScript.sml`), taken as axioms. They concern the specification only,
  not Barocq. They are used only by the `*_kinv` theorems; `syscall_refine`
  and `sched_refine` do not depend on them.
- **The model of the glue code.** `syscall_step` (in `TopRefine.v`) models what
  `trap.S` does after the handler: if the next process differs from the
  caller, it releases the caller (`proc_release`, which clears its busy bit). The
  proof is only as faithful as this model.

### Interface gaps between Barocq and the specification

These follow from how the C/assembly glue of `s3k-v2-barocq` calls Barocq. They
decide what the theorems can state.

| | Specification | Barocq |
|---|---|---|
| Caller of a syscall | argument `p`, zero-based | `active_pid`, one-based, set by the glue |
| Result of a syscall | `(kernel_t, option nat, bool)` | `active_pid` (next process, `0` = idle) and `reload` |
| Release of the caller on `YIELD`, `MON_YIELD` | inside the handler (`exec_release`) | in `trap.S`, after the handler: modelled by `syscall_step` |
| Trap entry, timeout release | `exec_trap_entry`, `exec_sched_yield` | `trap.S` and `syscall.c`: not covered |
| Scheduler time | `nat`, result `t + len` | `u64`, `sched_timeout` wraps |
| Syscalls 24–27 (virtual registers) | `invalid_syscall` | extensions: excluded by hypothesis |
| `proc_t.trap`, `proc_t.pid` | do not exist | fields, dropped by the abstraction |
| Configuration | opaque `Parameter`s | constants in `Config`/`Platform` |

## 2. Layers

```
ExecSem (spec)          Barocq (S3K_ShallowR.v)
      \                    /
       \                  /
   Verif: S3K-specific abstraction, invariant, specifications, top level
                    |
   Verif/Lib: generic wp calculus, symbolic execution, generators, combinators
```

`Verif/Lib` knows Barocq's option monad, arrays and machine words. It knows
nothing about S3K. It exposes **hooks** (Ltac definitions meant to be overridden
with `::=`) and **Elpi databases** (filled by commands) that the S3K side
configures. The dependency rules in `AGENTS.md` keep it that way.

## 3. The proof method

### 3.1 Weakest preconditions

```coq
Definition wp {A} (m : option A) (Q : A -> Prop) : Prop := exists a, m = Some a /\ Q a.
```

The rules are in `Lib/Wp.v`: `wp_ret`, `wp_bind`, `wp_bind2`, `wp_if` and its
known-branch forms, `wp_get`/`wp_get_lt`/`wp_set` for arrays, and `wp_mono`.
Barocq code is a tree of `Option.bind`, `if`, array reads and writes, and calls
of other Barocq constants, so these rules plus "use the callee's
specification" cover everything.

### 3.2 Abstraction function

`kabs : Types_kstate -> kernel_t` (`KernelAbs.v`) is a **total function**,
defined field by field, like `wkernel_abs` in HOL4:

| Concrete | Abstract | Via |
|---|---|---|
| `procs` | `kptable` | `array_abs proc_abs` (`ProcAbs.v`): PMP `cfg` word split into 8 bytes; `trap`, `pid` dropped |
| `mon_table`, `tsl_table`, `mem_table` | `kmon_tbl`, `ktsl_tbl`, `kmem_tbl` | `cap_table_abs`, generic over `CapRepr` (`CapAbs.v`) |
| `sched` | `ksched` | `sched_abs` (`SchedAbs.v`) |
| `sched_timeout`, `active_pid`, `reload`, `errcode` | — | outputs, not abstracted |

A capability slot is empty iff its free extent is zero. Identifiers are stored
one-based (`id_abs`; `pid_abs` is a notation for it). Where the specification
keeps machine words (registers, PMP addresses), the abstraction keeps them too,
so that there is nothing to prove about them.

`Elpi Barocq.abs "kabs"` generates its projection lemmas
(`kabs_kmon_tbl : kmon_tbl (kabs kb) = mon_table_abs kb.(types_kstate_mon_table)`)
and update lemmas
(`kabs_set_types_kstate_errcode : kabs (kb <| types_kstate_errcode := e |>) = kabs kb`).
All of them are proved by `eq_refl`.

### 3.3 Invariant

`kinv kb := repr_wf kb /\ kernel_wf (kabs kb)` (`KernelInv.v`), like `wkernel_wf`
in HOL4:

- `repr_wf`: facts about the encoding that the abstraction forgets. Empty slots
  are the zero record, memory capabilities are in range, non-empty monitor
  capabilities name a process, and the process table, register arrays and PMP
  arrays have their lengths. Updates preserve it locally (`repr_wf_set_*`).
- `kernel_wf`: the cross-table well-formedness of the abstract state, from the
  specification. Refinement proofs only *assume* it. Its preservation is the
  axioms above.

The proofs do not use `kinv` directly. They use smaller invariants, each
derived from `kinv` and each about one component:

- `procs_wf` for the process table.
- `ctable_inv sz P t` for a capability table: `cap_wf` (bounds and shape),
  `cap_repr_wf`, and a kind-specific property `P` of non-empty slots
  (`mon_slot_wf`, `tsl_slot_wf`, `mem_slot_wf`). It is instantiated as
  `mon_inv`, `tsl_inv`, `mem_inv`.
- `sched_shape` for the schedule.

A helper takes the invariants of the components it reads and returns those of
the components it writes. `repr_wf` is only reassembled in the final state
(`repr_finish`). This is what lets revoke call `Mem_clear_slot` on an
intermediate state where `repr_wf` is not known.

### 3.4 Shapes of specifications

Each kind of specification has one fixed shape, so that the automation can
apply and finish it.

**Helpers** (`ProcSpec.v`, `SchedSpec.v`, `CapSpec.v`, the first half of
`MonSpec.v`/`TslSpec.v`/`MemSpec.v`) are stated **on the abstraction**. A read
returns the abstract element and the result the specification would compute
from it. An update returns the new state as an explicit record update, with the
specification's primitive applied to the abstraction:

```coq
Lemma Proc_acquire_spec :            (* under procs_wf, pid_abs pid = Some p, p < PROC_CNT *)
  wp (Proc_acquire kb pid) (fun kb' => exists procs',
    kb' = kb <| types_kstate_procs := procs' |> /\
    ptable_busy_upd p true (array_abs proc_abs kb.(types_kstate_procs)) =
      Some (array_abs proc_abs procs') /\
    procs_wf procs').
```

A proof that calls a helper never unfolds it. It only rewrites the abstract
side with the equation the specification returned.

**Capability reads** all go through one generic specification. `cap_read_spec`
(`CapSpec.v`) is the authorization check of any kind. When access is granted,
its postcondition `cap_read_post` returns the slot, the abstract capability the
specification's `cap_owner_get` returns, its owner, and that it is non-empty.
`{Mon,Tsl,Mem}_valid_access_spec` are one-line instances of it.
`cap_read_post` is a `Notation` so that `wp_open` can split it.

**Operations** have the shape `cap_op_spec` (`CapSpec.v`):

```coq
Definition cap_op_spec kb m a :=
  wp m (fun kb' => a = Some (kabs kb', kb'.(types_kstate_errcode))
                   /\ repr_wf kb' /\ ctl_same kb kb').
```

That is: the concrete operation succeeds, the abstract one returns the
abstraction of its result, the representation invariant is preserved, and the
control fields (`active_pid`, `reload`) are unchanged.

**Syscall arms** (`SyscallSpec.v`) have the shape
`sys_op_spec ob p m (exec_syscall_X (kabs kb) p ...)`. `sys_finish` is the
specification's epilogue (release of the caller if another process was
selected, then `exec_syscall_retl`) applied to the abstraction of the state the
arm reaches. Arms built from an operation go through `sys_op_of_cap_op`.

**Top level** (`TopRefine.v`) composes these specifications. `dispatch_refine`
matches the implementation's syscall numbering against
`exec_syscall_decode`. For each arm, `sys_arm`, an Elpi tactic, finds the
sub-handler `exec_syscall_X` in the goal and applies `syscall_X_spec`, so a new
syscall needs its theorem but no change to `TopRefine.v`. `epilogue` relates the
concrete epilogue (`pc + 4`, `a0`, the release) to `sys_finish`, once for all arms.

## 4. Automation

### 4.1 `wp_run`: symbolic execution (`Lib/WpTactics.v`)

`wp_run` repeatedly applies `wp_step`. Each step is chosen by the **head symbol**
of the computation, so it does no search and never backtracks:

| Head | Step |
|---|---|
| `Option.ret`, `Some` | `wp_ret`: the goal becomes the postcondition |
| `Option.bind`, `bind2` | `wp_bind`/`wp_bind2` |
| `Barray.get` | `wp_get` if the element is known, else `wp_get_lt` (bound by `wp_bound`), which introduces `t !! i = Some v` |
| `Barray.set` | `wp_set` (bound by `wp_bound`) |
| `if b` | `wp_branch`: if `b` is a variable, `destruct` it. If `wp_cond` decides it, take that branch. Otherwise case split with `Hcond`. |
| anything else | `wp_hook`, which the S3K side sets to `wp_db`: apply the recorded specification of the called constant |

If a step fails, `wp_run` leaves the goal unchanged and **prints where it
stopped, and why** (`wp_run: stopped at <computation>` followed by the
failure). Read that message first when a proof breaks.

`wp_use_spec spec` (called by `wp_db`, or by hand through `wp_apply spec`)
applies a specification through `wp_mono`. Preconditions are solved by `wp_pre`
(assumption, `wp_pre_hook`, or as a bound), which also instantiates the
specification's remaining arguments. It then introduces the result and opens
the postcondition with `wp_open`. A `bool` result is case-split immediately. A
result the postcondition determines (`r = _`) is substituted.

`wp_run_with init sync` is the general form. `init` runs once, and `sync` runs
after each step that establishes a result (not after binds or returns). The
S3K-side `ks_run` uses this (§4.5).

### 4.2 Side conditions

| Tactic | For | How |
|---|---|---|
| `wp_bound` | array bounds, sums and differences that must not wrap, non-zero words | `wp_prepare` (normalize the goal, unfold `bool_decide`, post lookup bounds, `wp_bound_hook`), then `done \| eassumption \| word_lia \| congruence` |
| `wp_cond` | deciding a concrete `if` condition | same preparation, then `done \| word_lia \| congruence` |
| `wp_pre` | preconditions of specifications | `eassumption \| done \| wp_pre_hook \| wp_bound` |

`word_lia` (`Lib/WordZify.v`) is `zify; Z.to_euclidean_division_equations; lia`
with Zify instances for 64-bit and 32-bit words. `lia` then knows that a
word is in `[0, 2^64)`, that equality of words is equality of values, that `w2n`
is the value, and that `add`/`sub`/`repr` are exact modulo `2^64`. Program
constants get their values through their own `CstOp` instances, generated by
`Barocq.words` (§4.4) and registered in `S3KGen.v`.

All of these use only what is in the context. Project-specific facts reach
them through `wp_bound_hook` (S3K: table lengths from `cap_wf`/`procs_wf`/
`sched_shape`, and header projections) or through lookup facts (§4.4).

### 4.3 Normal form on entry

Every fact is put in **normal form once, when it enters the context**. Side
conditions then only normalize their goal. This is the main reason the side
conditions are cheap. There are two normalizations, by where the fact comes
from:

- `wp_norm_cond` (run by `wp_branch`; `wp_cond` does the same to a goal) takes
  a branch condition of the code. It is concrete, so it is normalized
  aggressively: its boolean connectives (`negb`, `&&`, `||`) become
  propositional ones (rewrite database `wp_bool`), then as below.
- `wp_norm_post` (run by `wp_get_lt`, `wp_open` and for lookup facts) takes a
  postcondition or a fact stated by hand. These often hold booleans of the
  specification (`b = true`, `b = false`) that `abs_rw` rewrites the
  specification with, so their connectives are left alone.

In normal form:

- Word comparisons (`Int64.ltu`, `cmpu`, `cmp`, `eq`) are comparisons of the
  values in `Z` (`Int64.unsigned`), or equations of words: `cmpu` and `cmp`
  are unfolded (`Hint Unfold`), then `ltu a b = true` becomes
  `unsigned a < unsigned b`, `eq a b = false` becomes `a <> b`, and so on.
  `bool_decide P = true` is unfolded to `P`.
- `usize` indices are `w2n` values, and `w2n (add a b)`/`w2n (sub a b)` are
  `nat` sums and differences where they provably do not wrap.
- The pure functions of the program are rewritten to their meaning
  (tag `"pure"`, §4.4).
- Generic projections (`cr_owner v`, …) are reduced to the instance's record
  fields, and `int64_to_nat` becomes `w2n` (`wp_hyp_hook`).

The rewrite database is `wp_norm` (with `wp_bool` for branch conditions).
Normalization does not derive facts and unfolds no definitions but the word
comparisons, and it must stay cheap and idempotent. Specifications must be
**stated** in normal form; `wp_norm_post` only cleans up the terms that come
from substituting the call's arguments.

A lemma that equates a boolean of the code with a decision of the
specification (`b = bool_decide P`, e.g. the checks tagged `"pure"`) is proved
by cases on the decision: `case_bool_decide; wp_cond`.

### 4.4 Elpi generators and databases (`Lib/Gen.v`)

Everything that would otherwise be a hand-maintained list of lemmas is either
generated or recorded in a database, so that independent files compose and
the run tactics pick up new entries without being edited.

| Command | Records | Used by |
|---|---|---|
| `Barocq.words M "prefix"` | for each word constant `C`: `C_unsigned` (its value) and the Zify instance `C_zify` (registered by hand with `Add Zify CstOp`) | `word_lia` |
| `Barocq.abs "F"` | projection and update lemmas of an abstraction function, tag `"abs"` | `barocq_simpl "abs"` |
| `Barocq.rewrite "tag" L` | a hand-written equation under a tag (`"abs"`, `"cond"`, `"values"`, `"pure"`) | `barocq_simpl "tag"`; `"pure"` also by `wp_norm_post`/`wp_norm_cond`, `wp_prepare` |
| `Barocq.spec L` | a specification `... -> wp (C ...) Q`, indexed by `C` | `wp_db` (the `wp_hook` of `wp_run`) |
| `Barocq.lookup L` | a lemma `t !! i = Some v -> ... -> Q`: the facts that come with a looked-up element | `wp_lookup_hook`, after reads and opened postconditions |

`barocq_simpl "tag"` rewrites with the lemmas under a tag. Lemmas are indexed
by the head constant and the skeleton of their left-hand side, so failed
rewrites are not attempted. Its variants are `goal` (the goal only, much
cheaper), and `erewrite` and `erewrite in H` (for lemmas whose premises fix
variables of the right-hand side, proved by `wp_pre`).

`barocq_simpl "records"` uses no lemmas. It is a term traversal that reduces
projections of updated records, `proj (r <| g := f |>)`, to `f (proj r)` or
`proj r`. `field_norm` runs `"records"`, then `"values"`.

The tags in use:

| Tag | Content |
|---|---|
| `"abs"` | `kabs_*` (generated), `array_abs_insert`, `cap_table_abs_insert`, `cap_set_insert`, … |
| `"cond"` | lemmas with premises, used with `erewrite`: `w2n_add`, `w2n_sub`, `cap_abs_empty`, `cap_abs_nonempty`, `sched_abs_set`, the PMP-slot lemmas of `MemAbs.v` |
| `"values"` | abstractions of particular words, without premises (`perm_abs_of_u64`, `pmp_slot_abs_repr_0`, `pmpconf_of_eta`) |
| `"pure"` | the meaning `f xs = R xs` of a function of the program outside the option monad (checks, word computations) |

Lookup facts are what let specifications stay small. For example,
`cap_lookup_wf`, `cap_lookup_owner`, `cap_lookup_slot` and `cap_lookup_abs`
(`CapAbs.v`) give, for any slot read from a table with a `ctable_inv`, its
bounds, its owner bound, its kind-specific property and its abstraction.
`proc_lookup_wf`, `sched_lookup_shape` and `sched_lookup_proc` do the same
for processes, schedule rows and schedule entries. After each read or opened postcondition, only the *new* lookups
are considered. Lemmas whose premises are not in the context add nothing.

### 4.5 Both sides at once: `ks_run` (`KernelTactics.v`)

A refinement goal has a concrete side (`wp (Barocq code) ...`) and an
abstract side (`exec_* (kabs kb) ...` in the postcondition). `ks_run` steps
both sides together:

```coq
Ltac ks_run :=
  wp_run_with ltac:(fun _ => barocq_simpl "abs" goal)   (* once *)
              ltac:(fun _ => ks_sync).                  (* after each result *)
```

- **Once, before the run**, it puts the abstract side in the normal form of the
  abstraction: `kmon_tbl (kabs kb)` becomes `mon_table_abs kb.(types_kstate_mon_table)`,
  and so on. Helper specifications are stated in this form. Doing it once is
  enough, because the abstract side only mentions the abstraction of the
  initial state.
- **After each step that establishes a result**, `ks_sync` rewrites the
  abstract side with what the step established (`abs_rw`), reduces the
  `match`es this exposes, and takes `decide`s whose condition is a hypothesis.

`abs_rw` (`Lib/AbsTactics.v`) **finds facts by shape, not by name**: it rewrites
with any hypothesis of the form `a = Some _`, `a = None`, `a = true` or
`a = false` whose left side occurs in the goal. These cover authorization
results, lookups and primitive results. Identifier equations
(`id_abs w = Some _`) are deliberately left alone, because other results are
stated in terms of them. `abs_ids` uses them at the end. `abs_merge` unifies
two results of the same read. `abs_results` replaces `f r` by what a
specification says about it. `abs_decide` takes the specification's
`decide`s that `wp_bound` proves or refutes.

`ks_settle` (`KernelTactics.v`) goes further at the end of a run, as the first
step of `ks_finish`. It normalizes the abstract capability fields
(`cap_fields`), then, until the goal no longer changes: decodes the
abstractions the specification branches on where the context decides them,
rewrites with the results, and takes the remaining decisions (`abs_decide`).

The names say where a tactic belongs. `abs_*` tactics are generic and live in
`Lib/AbsTactics.v`. `ks_*` tactics are the phases of an S3K refinement:
`ks_run` (with `ks_sync` after each step), `ks_settle`, `ks_finish`. Tactics
named after S3K data (`kabs_*`, `cap_*`, `repr_*`) work on that data.

Decoding is how the abstract side follows the code's branches. The code tests
a word and the specification matches on its abstraction: `pid = 0` against
`match id_abs pid`, `cfree = 0` against `match cap_abs v`. For identifiers,
`abs_id_cases` (`Lib/AbsTactics.v`) rewrites `id_abs w` to `None` or
`Some (w2n w - 1)` when `wp_bound` shows that `w` is zero or not, and keeps the
equation for `abs_ids`. Other abstractions are decoded by the project's
`"cond"` lemmas, whose premises are the code's tests (`cap_abs_empty`,
`cap_abs_nonempty`, `sched_get_lookup`). A branch of the specification that
the code does not take at all, such as introspection of an empty slot (the
code packs the zero record), still needs a case split by hand.

### 4.6 Finishing: `ks_finish`

`ks_finish` closes a leaf of a run. It first reduces the abstract side to its
result (`ks_settle`, §4.5), which gives a goal of the form
`Some _ = Some _ /\ repr_wf kb' /\ ctl_same kb kb'`, and splits it:

- `kabs_eq`: `kernel_t_ext` field by field, then `kabs_norm` (repeat
  `cr_unfold_goal; field_norm_goal; barocq_simpl "abs" goal; barocq_simpl "cond" erewrite; abs_ids; abs_results`),
  then `reflexivity`. The smoke tests after its definition show the
  intended range, including updates applied in different orders on the two
  sides.
- `err_eq`: error codes, by computation or `repr_of_unsigned`.
- `repr_finish`: peels updates off the final state with `repr_wf_set_*`. Each
  inserted capability slot must be the zero record if empty (`repr_slot_zero`)
  and satisfy its kind's representation invariant (`repr_mon_slot`,
  `repr_mem_slot`). It ends on the initial `repr_wf`.
- `ctl_finish`: `reflexivity` on the control fields.

### 4.7 Generic capability machinery (`CapAbs.v`, `CapTactics.v`, `CapSpec.v`)

The three capability kinds share one interface, `CapRepr B A`: header
projections `cr_owner`, `cr_free`, `cr_size`, kind data `cr_data`, and a zero
record `cr_zero`. The abstraction, `cap_wf`, `ctable_inv`, the read
specification and the tactics are all written once against it. A new kind
needs a `CapRepr` instance, a slot property `P`, and `kinv_*_inv`, but no new
tactics.

Useful pieces for revoke and other multi-slot proofs:

- `cap_child_facts`: the facts of the child read by revoke (the slot right
  after a parent's free extent), from `ctable_inv_child`.
- `lookup_sync` (`Lib/WpTactics.v`): reads through a table updated at another index.
- `cap_bounds`: table and slot bounds for lookups that did not come from a
  run (e.g. in the final state).

## 5. Anatomy of the proofs

**A typical operation** (`MonSpec.v`):

```coq
Theorem mon_delete_spec kb oa ob ia ib :
  kinv kb -> pid_abs ob = Some oa -> w2n ib = ia ->
  cap_op_spec kb (Mon_delete kb ob ib) (Some (exec_mon_delete (kabs kb) oa ia)).
Proof.
  intros Hinv Hob <-. mon_facts Hinv.        (* post repr_wf, procs_wf, mon_inv, cap_wf *)
  unfold cap_op_spec, Mon_delete, exec_mon_delete.
  ks_run; ks_finish.
Qed.
```

`mon_facts` (a local tactic) posts the component invariants that the helper
specifications take. `ks_run` executes the code: `Mon_valid_access` through its
database specification, which returns the slot, and the slot's lookup facts
arrive automatically. Meanwhile it rewrites `exec_mon_delete` with the
authorization result. `ks_finish` takes the remaining decisions and closes
each leaf. Delete, transfer and derive of all three kinds look like this,
and so do the monitor's suspend and register operations.

**Revoke** (`MemSpec.v`, `TslSpec.v`, `MonSpec.v`) reads the child after an
update, so it needs the facts of the child between the run and the finish:

```coq
  ks_run. all: idx_norm; lookup_sync; abs_merge; cap_child_facts.
  all: ks_finish.
```

**Hand-written proofs** remain where the content is genuinely specific. Some
examples: that the caller of `Mon_yield` is not the process yielded to
(because it is busy); the guarded wrap-around in the PMP-set check
(`Mem_valid_pmpconf_pure`); the epilogue's register writes commuting with the
release; and introspection, where the specification branches on an empty
slot and the code does not. These still use `ks_run`/`wp_run` for the
mechanical part, and find facts by shape (`match goal`, `proc_known`) rather
than by the `Hpost` names `wp_open` generates.

## 6. Working on the proofs

### Adding a helper specification

1. State it on the abstraction, in the shape of §3.4, with preconditions that
   are component invariants (`procs_wf`, `*_inv`) and identifier facts
   (`pid_abs pid = Some p`, `p < PROC_CNT`). Put it in normal form: `w2n`
   values or comparisons in `Z`, `bool_decide`/`decide` on `nat`, no raw
   `Int64.ltu`.
2. Prove it, usually `unfold Helper; wp_run;` plus a few lines.
3. `Elpi Barocq.spec "Helper_spec".` From then on, every `wp_run` that meets
   a call of `Helper` uses it. No call site changes.
4. If the helper returns a table element, record the facts of that element
   with `Barocq.lookup` rather than adding them to the postcondition.

### Adding an operation or syscall arm

State it as `cap_op_spec` or `sys_op_spec`, post the invariants, then try
`ks_run; ks_finish`. If something is left, inspect the leaves.
For a syscall arm, name the theorem `syscall_X_spec` after the sub-handler
`exec_syscall_X`: `sys_arm` finds it by that name.

### When `wp_run` stops

- `no specification of C is recorded`: write and record one, or `unfold C`.
- `no specification of C applies (tried …)`: a precondition is not in the
  context or not proved by `wp_pre`. Usually a component invariant has not
  been posted, or a fact is in the wrong normal form. The specification is
  matched up to syntax, so check that what the context has is literally what
  the precondition says.
- `the index is not proved in bounds by wp_bound`: a table length or element
  bound is missing. Check that the table's invariant is in the context
  (`wp_bound_hook` derives lengths from it) and that the index is in normal
  form.

### Conventions

- **Extend through the databases, not by redefining hooks.** The Lib hooks
  (`wp_hook`, `wp_bound_hook`, `wp_pre_hook`, `wp_hyp_hook`, …) are set once:
  in `Gen.v` (generic) or `KernelTactics.v` (S3K). `Ltac ... ::=` is
  last-writer-wins, so a second file redefining a hook silently replaces the
  first. Add knowledge by recording lemmas (`Barocq.rewrite`, `.spec`,
  `.lookup`) instead.
- **The tag `"pure"` is for functions of the program only.** Word comparisons
  belong in the `wp_norm` rewrite database. Lemmas about values of
  abstractions with premises go under `"cond"`.
- **Names of lemmas about the abstraction.** A name that starts with an
  abstraction function is a fact about that function (`cap_abs_empty`,
  `pmp_slot_abs_zero`, `perm_abs_encode`). `<spec function>_abs` is a
  function of the specification applied to an abstraction, in concrete terms
  (`cap_get_abs`, `ptable_get_abs`). `<program function>_pure` is the meaning
  of a function of the program, recorded under `"pure"`
  (`Mem_derivable_pure`, `Types_cap_header_pack_pure`).
- **Find facts by shape, not by name.** `wp_open` names conjuncts `Hpost`,
  `Hpost0`, … in order, and those names change whenever a postcondition
  gains a conjunct.
- **Large `nat` constants.** A premise or goal that unifies with constants like
  `MEM_ADDR_LIMIT = 2 ^ 56` or `Z.to_nat Int64.max_unsigned` in unary `nat` can
  make `apply`, `done` or `wp_bound` diverge. State such facts in `Z`
  (`MEM_ADDR_LIMIT_Z`), and apply lemmas only to goals of their syntactic shape
  (see the comment on `repr_mem_slot`).
- **The specification is in `nat`.** `S3K_ShallowR` opens `Z_scope`, so
  files reopen `nat_scope` after importing it.
- **Do not edit `S3K_ShallowR.v`.** When it is regenerated, `S3KGen.v`
  re-derives constant values. A new constant needs an `Add Zify CstOp` line,
  and a removed one makes its line fail.

## 7. Open work

- **Extensions.** Virtual-register syscalls (24–27) and `Exception_handler` are
  excluded. Frame lemmas would show that they change only the caller's
  registers and the `trap` field.
- **Glue code.** Models of trap entry and timeout release, refining
  `exec_trap_entry` and `exec_sched_yield`, and from there one refinement lemma
  per rule of `hart_step` (HOL4 `sstepScript.sml`).
- **Releasing the caller in Barocq.** Moving the release from `trap.S` into
  Barocq would remove the `syscall_step` model from the trusted base. It
  requires that releasing before `lock_release` is safe on several harts.
