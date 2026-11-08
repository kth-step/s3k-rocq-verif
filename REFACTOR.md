# Refactoring: what can be generalized and automated

A survey of `theories/Verif` after steps 1–10 of `PLAN.md` and the preservation
axioms (commit `94bb565`): which proof effort repeats, what would remove it, and
what should stay by hand. Counts were measured on that commit. Estimated savings
are estimates; nothing below has been tried.

Three mechanisms are available, used for different things:

- **Generic lemmas** over `CapRepr` or over lists, when the proof is the same and
  only the data differs. Cheapest; checked once.
- **Ltac**, for fixed proof scripts over the existing databases.
- **Elpi** (`Gen.v`), when the *statement* itself must be derived from the code
  or the specification, or when a table should be indexed by head constant.

## Summary

| # | Target | Evidence | Mechanism | Payoff | Risk |
|---|---|---|---|---|---|
| 1 | Syscall arm table | 25-arm `decode_of`, 25-alternative `first`, 15 lifts through `sys_of_refines` | Elpi + spec database | high | low |
| 2 | Result registers | 65 lines of `sys_ret{2,3,4}_*` | generic lemma over lists | high | low |
| 3 | Alias-agnostic rewriting | 19 `setoid_rewrite`, assert-then-rewrite | spec change or Elpi | high | medium |
| 4 | Uniform operation proof | 22 `ks_finish`, `*_facts`/`*_run` per kind | Ltac + facts database | high | medium |
| 5 | Capability-generic operations | 3 copies of revoke, introspection | generic lemmas, Elpi | medium | medium |
| 6 | `wp_run` stop sets, closed branches | 14 `wp_if_*`, 22 `wp_mono`, 16 `wp_bind` | Ltac | medium | low |
| 7 | Arithmetic normal form | 13 `bool_decide` eliminations, 9 `cmpu` rewrites, 19 `change` | parked branch | high | medium |
| 8 | Frame lemmas of `repr_wf` | 11 `repr_wf_set_*` | Elpi | low | low |
| 9 | Step 11 and the extensions | see below | mixed | see below | |

## 1. The syscall arm table

`TopRefine.dispatch_refine` carries three hand-maintained tables that must agree
with each other and with the sources:

- `decode_of`: the map from `Syscall_syscall` to `systemcall_enum`, 28 lines. The
  names correspond (`Syscall_Syscall_mon_delete` / `SYSCALL_MON_DELETE`).
- the 25 alternatives of `first [ eapply syscall_*_refine; eassumption | ... ]`.
- the bounds written as literals: `28` in `syscall_of_Z_total`, `decode_large` and
  the handler check, and the `24 ... 28` range of the extensions.

In addition, `SyscallRefine.v` has 15 lifts of the form
`sys_of_refines _ _ (X_refine ...)`, 12 of them the whole proof.

Proposal:

- Generate `decode_of` and its lemma from the two inductives, by name.
- Generalize `Barocq.spec` to `sys_refines` statements, so `wp_hook` indexes arms
  by head constant, and replace the `first` by one tactic.
- Generate the `*_total` lemma in `Barocq.enum`, next to `E_of_Z_to_Z`, with the
  bound taken from the enumeration. This also removes `do 27`/`do 28`.
- A single tactic for lifts: `apply sys_of_refines` then the recorded `*_refine`,
  with the argument equations by `reflexivity`.

A new syscall would then need its theorem and nothing in `TopRefine.v`.

## 2. Result registers

`sys_ret{2,3,4}_set`, `sys_ret{2,3,4}_arm`, `ret{2,3,4}_set`, `Hpr1`, `Hpr2` and
`insert_reverse3` are the same statement at three lengths (65 lines for the first
two families alone). The spec has `exec_syscall_ret{1,2,3,4}`; the code writes
`a1`, `a2`, `a3` in order.

Proposal: `kset_regs kb p l` for a list `l` of `(register, value)` pairs, one
induction for `retl_set_reg`, one for the `Proc_set_reg` sequence. A `NoDup` on
the registers replaces `insert_reverse3`. Each `ret*` becomes an instance computed
by `reflexivity`. Estimated: 90 lines down to 30.

## 3. Alias-agnostic rewriting

`regs_t`, `ptable_t` and `sched_t` are `Definition`s of list types, so instances
are typed at the alias (`Lookup nat proc_t ptable_t`) and `rewrite` with a `list`
lemma does not match. This cost repeated debugging in steps 9 and 10, and is why
19 `setoid_rewrite`s and several `assert (H : ...) by apply L; rewrite H` exist. A
related failure comes from `Decision` instances in `bool_decide`
(`syscall_mon_suspend_refine` quantifies over the instance).

Options, recommended first:

1. Make the aliases `Notation`s in `ExecSem`. Removes the cause; touches the
   specification, though not its meaning.
2. Normalize implicit arguments in `barocq_simpl`, which already abstracts
   instances as `barocq_hole` in its skeletons. Already listed as not done in
   step 8 of `PLAN.md`.
3. Keep stating lemmas at the `ptable_get`/`ptable_set` level, as
   `ptable_get_alter` does. Works, but needs a lemma per primitive.

## 4. A uniform operation proof

Most operation proofs have one shape:

```coq
intros Hinv Hob <-. <kind>_facts Hinv.
unfold refines, Op, exec_op.
<kind>_run. all: <facts>. all: abs_step; ks_finish.
```

Differences between kinds come down to which facts are posted when:
`mon_target_facts`, `tsl_slot_facts`, `mem_cap_facts`, and the loops `mem_run` and
`tsl_run`, which exist because a specification needs a fact that becomes available
mid-run.

Proposal:

- A facts database: the tactic that posts facts for a hypothesis shape, tried
  when `wp_hook` fails to discharge a precondition. `*_run` then collapses into
  `wp_run`.
- `refine_op`, unfolding the head constants of both sides of the goal (with Elpi,
  since the names follow from the goal), then running the pipeline.

The hand-specialized proofs stay as they are, but should shrink:
`mem_pmp_set_refine` is 78 lines, the longest proof of an operation. It mixes
`wp_step` counts, hand-applied specifications and hand-instantiated bounds, and
depends on items 6 and 7.

Note on names: 13 uses of `Hpost`, `Hpost0`, ... depend on the order of
postcondition conjuncts. Named postconditions (also not done in step 8) would make
adding a conjunct safe; adding `ctl_same` happened to avoid this only because it
came last.

## 5. Capability-generic operations

`CapSpec.v` already proves helpers once for all kinds, stating the code inline.
The same applies further:

- **Introspection.** The three arms in `SyscallRefine.v` (19–21 lines each) are
  identical apart from the number of raw words. Take the `raw` specifications as a
  parameter of one lemma.
- **Revoke.** `exec_*_revoke_found` is literally the `Some ci` branch of
  `exec_*_revoke`, copied by hand three times, and `_split` is `reflexivity`. An
  Elpi command can derive both from the specification (about 80 lines). This also
  removes the risk of the copy drifting, although `reflexivity` would catch that.
- **`*_revoke_refine`** is the same 8 lines per kind.
- **`*_revoke_once_spec`, delete, transfer** differ by a real side effect (the PMP
  entry, the schedule). Generalizing needs a "side effect" parameter; do this only
  after the first two, and judge it by whether the result reads better.

## 6. `wp_run` control

`apply wp_if_true; [reflexivity|]` and its dual appear 14 times, on closed
conditions `wp_run` could decide. They are written by hand because `wp_run` cannot
be told where to stop, and it would rewrite `Proc_set_reg` with an exact
specification when `kset_reg` is wanted.

- `wp_run_until <constants>`, or a tagged alternative specification selected per
  file.
- Boolean results: the 4 `HX` assertions (`destruct (_ || _)%bool`) come from
  postconditions of the shape `b = negb e`. Extend `abs_bool` to that shape.

## 7. Arithmetic

The parked branch `arith-normal-form` (plan in `PLAN.md`, § Arithmetic) addresses
the 13 `bool_decide_eq_*_1 in`, 9 `rewrite cmpu_*` and the 19 `change (w2n ...)`
in proofs. It predates steps 9–10 and needs rebasing. `Config_*` values could also
be exposed through the `words` database under `w2n`, independently of that branch.

## 8. Frame lemmas of `repr_wf`

The `repr_wf_set_*` lemmas for fields `repr_wf` does not read are all
`apply repr_wf_ext; done`. A generator from the fields of `Types_kstate` is easy,
but saves little.

## 9. Further proof work

**Discharging the axioms of `ExecSem/preservation.v`** (step 11). Partly
automatable. HOL4 proves these through `exec_*_sim` and `kstepl_wf`, which is the
structure to port.

- Automatable: a case tactic over `exec_*` (`unfold; repeat case_match;
  simplify_eq`), frame lemmas for the conjuncts of `kernel_wf` an operation does
  not touch (mechanical, by the field it updates), and one lemma per primitive of
  `proc.v`.
- Not automatable: the cross-table reasoning of `ctable_wf` for derive and revoke,
  and `mem_table_wf`/`sched_wf`. This is the substance of the proof.

**Extensions** (virtual registers, `Exception_handler`). Every one is "`kabs`
unchanged and `repr_wf` kept, up to the caller's registers", as
`Mon_vreg_set_spec` shows. One tactic should cover them, which would allow a
frame theorem in place of the exclusion hypothesis of `syscall_refine`.

**Trap entry, timeout release, `hart_step`.** Models and small refinements;
`wp_run` should handle them. Nothing worth generating.

**Fidelity of the port.** `preservation.v` is sound only if `theories/ExecSem`
matches the HOL4 model. Both are executable, so differential testing of the two on
generated states would give evidence cheaply; a translation of definitions would
be a much larger effort.

## Doubts about the usefulness of existing lemmas

Measured on `94bb565` by building an instrumented copy of the tree: `register` in
`Gen.v` logged every lemma entered in the database, `barocq_rw*` logged each lemma
that rewrote something, and `wp_use_spec` logged each specification applied.

How to read the numbers: a *firing* is one successful rewrite, including in
branches later backtracked and in the smoke-test `Goal`s, so firings are an upper
bound on use. A lemma that never fires can be removed without affecting the
current proofs. A lemma that fires may still be unnecessary: see the first doubt.

| Tag | Registered | Fired | Firings | Named in a proof only | Never used |
|---|---|---|---|---|---|
| `records` (generated) | 331 | 69 | 236 | 0 | 262 |
| `records` (hand-written) | 14 | 7 | 23 | 0 | 7 |
| `abs` | 22 | 15 | 169 | 4 | 3 |
| `prim` | 11 | 3 | 7 | 4 | 4 |
| `words` | 16 | 7 | 1088 | 0 | 9 |
| `config` | 8 | 4 | 90 | 4 | 0 |
| `enums` | 2 | 1 | 1 | 0 | 1 |

### Generated lemmas

- **`Barocq.record`: 79% never fires.** It generates one lemma per pair of fields,
  so its output is quadratic: `Types_trap_t` has 36 lemmas and 0 firings,
  `mem_t` 16 and 0, `Types_frame_t` 4 and 0. `Types_kstate` has 81 and fires 18
  of them; one lemma, `types_kstate_errcode_set_types_kstate_errcode`, accounts
  for 46 of the 236 firings. No generated record lemma is named in a proof.

  The stronger doubt is that all of them hold by conversion: they are proved by
  `eq_refl`, so they can never be *necessary*. Their only possible value is keeping
  goals small and controlling unfolding, which is unmeasured. A plain `cbn` is not
  a substitute as it stands, as it would also unfold `kabs` and the abstract
  primitives. Possible replacements:

  - an Elpi simplifier computing `proj (set g v r)` directly (`v` if `proj = g`,
    otherwise `proj r`), proved by `eq_refl`, with no database: all 331 lemmas
    would go at once;
  - a `cbn` restricted to `RecordSet.set` and the `Settable` instances.

  Either should be judged by the build time of `MonRefine.v` and `TslRefine.v`.
  The generator itself is cheap: all of `S3KGen.v` compiles in 8.5 s, imports
  included.

- **`Barocq.abs`: mostly used, same doubt.** 15 of 22 fire, 169 firings. These are
  also `eq_refl`. Unused: `kabs_set_types_kstate_sched_timeout`, `proc_abs_pstate`,
  `proc_abs_set_types_proc_t_pid`. Unlike `Barocq.record`, they state something
  that is worth reading (which abstract field a concrete field maps to), so the
  doubt is weaker.

- **`Barocq.enum`: used only by its own tests.** Both `E_of_Z_to_Z` lemmas and
  `E_to_Z_inj` appear only in the smoke tests of `S3KGen.v`. The one fact a proof
  needed, that every number in range decodes (`syscall_of_Z_total`), is the
  opposite direction, and was written by hand. Item 1 would generate that one
  instead.

- **`Barocq.words`: a cost doubt, not a usefulness one.** 1088 of the 1614 firings
  (67%), and 803 of them are three table sizes, rewritten on every side condition.
  9 of the 16 are never used. See item 7.

### The databases, compared with their stated purpose

- **The `prim` tag barely works as designed.** `PLAN.md` describes commutation
  lemmas applied automatically by `abs_step`. Of 11, 3 fire, 7 times in total;
  `ptable_get_abs` fires 4 times and is named by hand 17 times, usually because
  `kptable (kabs kb)` must be rewritten first or the lookup hypothesis is not yet
  in the context. Four are never used at all (`ptable_busy_get_abs`,
  `ptable_pmp_get_abs`, `ptable_reg_get_abs`, `ptable_suspend_get_abs`). Either
  fix the matching or drop the tag and accept that these are applied by hand.

- **The specification database is used for a minority of specifications.** Of 31
  recorded, 9 are ever applied by `wp_run` (29 applications in total). Another 20
  are only used through an explicit `wp_apply` or `apply`, so their entry does
  nothing; many take the process record and its lookup as arguments, which
  `eassumption` cannot supply until they are in the context. `Proc_is_suspended_spec`
  and `Proc_get_vreg_spec` are used by nothing.

  This matters for item 4: a facts database may fix some of it, but the premise
  that specifications apply themselves is only partly true today.

### Hand-written lemmas

- **Unused, with no stated purpose:** `clear_set_none` (`Bits.v`),
  `pmp_slot_abs_None` and `pmp_slot_abs_zero` (`MemAbs.v`).
- **Superseded:** `Mon_reg_get_check_spec` gives only the error code of
  `exec_mon_reg_get`. `syscall_mon_reg_get_refine` needed the value as well and
  reproves the same case analysis inline. Strengthen it and use it, or delete it.
- **Unused until the extensions are done:** `Mon_vreg_set_spec`,
  `Mon_vreg_get_check_spec`. Reasonable to keep only if that work goes ahead.
- **Two forms of the same fact:** `Proc_set_reg_spec` ends in `<[p := ...]>`,
  `Proc_set_reg_kset` in `alter`, bridged by `kset_reg_eq`. Each proof about
  `kset_reg` immediately rewrites `alter` back to an insert with
  `alter_as_insert`, and `kset2_state` and `alter2_as_insert` exist only to manage
  that. `alter` looks like the wrong representation here. Item 2 is the moment to
  change it.

Not doubts, despite having no references: `config_values_ok` checks the
configuration axioms and is meant to stand alone; `syscall_step_kinv` and
`sched_kinv` are end results.

### Limits of this survey

It shows what the current proofs use, not what future ones will: the unused
`Types_trap_t` lemmas are the likeliest to be wanted by the extensions of step 11.
Nothing was removed, and no replacement was tried.

## What to leave by hand

- `epilogue` and `retl_result`: used once, and the shape is specific.
- `Mem_derivable_abs`, `Mem_valid_pmpconf_abs`: guarded wrap-around on user input,
  where a mistake would be meaningful.
- `kinv_sched_proc` and other arguments from `kernel_wf`: short, and the reasoning
  is the content.

## Suggested order

1. Item 3: it removes friction from everything after it.
2. Items 1 and 2: self-contained, low risk, and they exercise the database.
3. Item 6, then item 4, which depends on it.
4. Rebase and finish item 7; then shorten `mem_pmp_set_refine`.
5. Item 5.

Each should keep the build time in view (a clean root build is about 2m50s, with
`MonRefine.v` and `TslRefine.v` the slowest files): database lookups run at every
`wp_step`.
