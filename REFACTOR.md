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

## Plan: design issues first

The items below this section are mostly symptoms. Three design decisions cause
most of them, so they come first; the rest is reassessed afterwards, since much of
it should disappear.

### The design issues

**D1. Proofs run in two phases that meet only at the end.** `wp_run` executes the
whole concrete side, then `abs_step` rewrites the whole abstract side, then
`ks_finish` compares the results. Hence the staged `all:` scripts, final states
that are long update chains (the 17 s `ks_finish` of revoke), and the need for
record and `abs` lemmas to take those chains apart.

**D2. A helper has two disconnected specifications.** `PLAN.md`, § Helper
specifications, asked for one statement: "`kabs` of the result is the primitive
applied to `kabs` of the argument", so that proofs never unfold a helper. Step 7
split this into a concrete specification with an exact result, taking the process
record and its lookup as arguments, and a separate commutation lemma. Only the
proof that uses a helper connects the two. This is why 9 of 31 specifications are
applied automatically, why there are 26 hand invocations passing process records,
why `prim` fires 3 of 11, and why `kset_reg` exists beside `Proc_set_reg_spec`.
`repr_wf` now records table and register shapes, so a process lookup can be derived
from `p < PROC_CNT`, and the record argument is no longer needed.

**D3. Facts are ambient.** Bounds and slot facts are posted into the context by
per-kind hooks (`cap_bounds`, `*_slot_facts`, `mon_target_facts`, the `*_run`
loops), and every side condition rewrites and searches that context: 1088 of 1614
firings are word constants. Each capability read should return its facts instead.

**D4. The specification's aliases defeat rewriting** (item 3). Smaller than the
others, but it is cheap, and everything else is built on top of it.

### The proposed design: one relational triple

D1 and D2 have one fix: step both sides together, with helpers specified once.
The original sketch follows; see the spike result below for what was actually
needed, which is simpler:

```coq
Definition rel {C A} (m : option C) (a : option A) (Phi : C -> A -> Prop) : Prop :=
  wp m (fun c => exists x, a = Some x /\ Phi c x).

(* one specification per helper; no process record, frame included *)
Lemma Proc_acquire_rel kb pid p :
  repr_wf kb -> pid_abs pid = Some p -> p < PROC_CNT ->
  rel (Proc_acquire kb pid) (ptable_busy_upd p true (kabs kb).(kptable))
    (fun kb' t => kabs kb' = kabs kb <| kptable := t |> /\
                  repr_wf kb' /\ same_tables kb kb' /\ ctl_same kb kb').
```

With rules for bind and for steps on one side only, `rel_run` advances both sides
and leaves `kb'` a variable with facts. D3 follows: the read of capability `i`
returns the slot, its abstraction and its bounds.

The code suits this. Of 74 functions, 54 never rebind the state, and reading after
writing is limited to tables read after `Mem_clear_slot` (which only touches
processes, so `same_tables` covers it), and the syscall epilogue.

Limits: writes to capability tables are inline record updates in the operations,
so `ks_finish` stays for those fields, on much shorter terms. `exec_*` are nested
`match`es and `decide`s rather than binds, which `rel` must match; this is the main
technical risk.

### Adjustments after step 2

What step 2 showed, and what changes in the steps below because of it.

- **Composition works.** The monitor, time slice and memory operations went
  through on the new specifications unchanged: the database applied them, and
  `abs_step` used their results. These proofs were already short, so there is
  little left to gain in them.
- **The proofs written by hand did not get shorter** (the step is +458/−449
  lines). What keeps them long is their content: that the caller is not the
  process yielded to, the guarded wrap-around of `mem_pmp_set`, the release
  commuting with the register writes of the epilogue. No stepping tactic removes
  that. The reduction to expect is in `SyscallRefine.v` (the result registers),
  `TopRefine.v` (epilogue, dispatch) and the revoke scaffolding: perhaps 20–30% of
  `theories/Verif`, not a rewrite of every proof into a few lines.
- **The difficulty is fact management**, three times in one step:
  - `repr_wf` was the wrong unit: the helpers need only `procs_wf`, and a helper
    returning `repr_wf kb'` (as the spike did) fails for revoke, whose
    intermediate states are not known to satisfy it.
  - Rewriting every established equation into the goal depends on the order:
    `id_abs` facts rewrote the terms that other results were stated with.
  - The normal form of the abstract side was not fixed: the spike works on
    `kptable (kabs kb)`, the specifications on `array_abs proc_abs _`.
- **Hypothesis names are fragile.** The scripts finishing by hand broke on
  `Hpost3` against `Hpost5`, since the names depend on the order of the conjuncts
  of postconditions, which step 2 made richer. They fell back on `match goal`.

Changes to the steps:

1. A new step **2b** before the capability reads: fix the normal form of the
   abstract side, one tactic stack instead of two, and finishing by shape rather
   than by name.
2. Step 3 generalizes the lesson of `procs_wf`: one invariant per component,
   each returned by the helper that reads or writes it, and `repr_wf` assembled at
   the end only. This is the concrete form of D3, and what the slowdown measured
   in part 2 of the spike calls for.
3. A decision point after step 4, before steps 5–7.

### Steps

The statements of `refines`, `sys_refines`, `syscall_refine`, `sched_refine` and
the `*_kinv` theorems stay fixed throughout, as the acceptance test. Each step
keeps the tree building.

0. **Spike (decision gate).** In one new file, without touching existing proofs:
   `rel` and its rules, then `mon_delete`, `mon_suspend` (a process helper),
   `mem_delete` (a read across `Mem_clear_slot`) and `syscall_mon_yield_refine`
   (two primitives). Continue if these need no staged `all:`, no hand application
   of commutation lemmas and no process records, and do not build slower than
   today. If `rel` cannot match the `exec_*` shapes, fall back to D2 alone: keep
   two phases, but with one abstract specification per helper.
1. **Foundation** (done). Aliases to `Notation`s (D4), checked against the whole
   build, with no proof needing a change. 14 of the 16 `setoid_rewrite`s became
   `rewrite`; the two left are in `ProcAbs.v`, on `list_lookup_insert`. Timed against
   a control build at the same time: 5–8% slower on the three `*Refine.v` files,
   which is within the variation of this machine. Deleted `clear_set_none`,
   `pmp_slot_abs_None` and `pmp_slot_abs_zero`.
2. **Helpers** (done). One specification per helper of `Proc`, on the abstraction
   of the process table (`array_abs proc_abs kb.(types_kstate_procs)`, the normal
   form of `kptable (kabs kb)`, so that `abs_step` can use the specifications too).
   A read returns the abstract process found by `ptable_get` and its result as the
   specification computes it from that process. An update returns
   `kb <| types_kstate_procs := procs' |>` with the primitive's result. Preconditions
   are `pid_abs pid = Some p`, `p < PROC_CNT` and `procs_wf`. No process record is
   passed. These replace the concrete specifications and the commutation lemmas
   (`ptable_*_abs`, except `ptable_get_abs`) in the database. `Sched_set_spec` and
   the capability helpers of `CapSpec.v` already had this form. `Mem_clear_slot_spec`
   now has it as well.
   - `procs_wf`, the part of `repr_wf` about the process table, is new. The
     helpers need only that part, and `Mem_revoke` calls `Mem_clear_slot` on a
     state whose capability table has changed, where `repr_wf` is not known.
     `repr_wf_set_procs` rebuilds `repr_wf`, and `repr_finish` uses it.
     `repr_wf` now also records the number of PMP entries (`repr_wf_pmp`), as it
     did the registers. Before, that came from `kernel_wf`, which is not known
     after a state change.
   - `mon_target` also returns the bound `mpid < PROC_CNT`, and `abs_sync`
     rewrites with any `a = Some _`, `a = true` or `a = false` that a step
     established (but not `id_abs` equations: ownership facts would rewrite the
     terms that other results are stated with). With these, the monitor, time
     slice and memory operations needed no change, except `mem_pmp_set_refine`,
     which applies the specifications by hand.
   - `Proc_get_state_spec` and `Proc_set_state_spec` stay concrete: the state
     word has no counterpart in the specification.
   - Left for step 4: `Proc_set_reg_kset` (proved from the code, for `kset_reg`)
     and `ptable_busy_upd_false_abs` (in `TopRefine.v`, for the epilogue). These
     are the only uses left that pass a process record (9, from 26).
   - `RelSpike.v` uses the new specifications. It keeps its capability reads
     (step 3) and `Mem_clear_slot_rel`, which states the database specification
     on the abstract capability, as `rel_run` reaches it.
   - Clean root build, `-j8`: 4m50s, against 4m54s before the step (one run each).
2b. **Conventions and one tactic stack** (done, see below the list).
   - *Normal form.* The abstract side is in the form `barocq_simpl "abs"`
     produces: fields of `kabs kb` pushed to the concrete fields
     (`array_abs proc_abs kb.(types_kstate_procs)`, `mon_table_abs _`, ...).
     Specifications are stated in it, and the sync normalizes the goal into it.
   - *One stack.* `rel_sync` and `abs_sync` become one tactic, and stepping with
     the sync after each step is an option of `wp_run` (a hook in `WpTactics`),
     not a separate `rel_run`. The specifications of `RelSpike.v` go to the
     database.
   - *By shape.* Finishing tactics and hand proofs find facts by their shape
     (`proc_known` is the first), not by the names `wp_open` gives them.

   Done:
   - `wp_run_sync` (`WpTactics.v`) is `wp_run` with `wp_sync_hook` after each
     step. `Refine.v` sets the hook to `abs_sync_step`, and `refine_run`
     normalizes the abstract side once, then runs `wp_run_sync`. Once is enough:
     the abstract side only mentions the abstraction of the initial state.
     Normalizing after every step instead cost 0.4 s per proof of the spike.
   - `abs_rw` (`CapTactics.v`) is the rewriting by shape, shared by `abs_sync`
     (the two-phase pipeline) and `abs_sync_step`. `rel_sync` is gone, and
     `rel_run` is `refine_run`. `RelSpike.v` compiles in 15.1 s, against 15.6 s
     with its own tactics.
   - `proc_known Hpr` replaces the abstract process returned by a specification
     by `proc_abs pr`, in hypotheses and goal. With it and `abs_rw`, the hand
     proofs of step 2 (`sched_refine`, `syscall_mon_reg_get_refine`,
     `syscall_mon_yield_refine`, `mem_pmp_set_refine`) no longer name the
     postconditions of the process helpers. Names remain for the capability reads
     (`Hpost`, `Hpost0`, `Hpost1`), which step 3 replaces, and in the spike's yield,
     which step 4 migrates.
   - The database tactic is named, `wp_db` (`Gen.v`), so that a file can put
     its own specifications first (`Ltac wp_hook ::= first [... | wp_db]`, as
     `RelSpike.v` does). The capability reads of the spike stay there, not in
     the database: two specifications for one constant would need an order in
     the database, and step 3 replaces the old ones instead.
3. **Capability reads returning their facts** (D3), generic over `CapRepr`, and
   **one invariant per component** (done, see below). Each capability table, the process table
   (`procs_wf`) and the schedule have their own invariant. A helper takes the
   invariants of the components it reads and returns those of the components it
   writes; `repr_wf` is assembled in the final state only. `kinv_facts`,
   `cap_slot_facts`, `*_slot_facts` and `mon_target_facts` go, or shrink to
   posting the initial invariants.

   Done:
   - `ctable_inv sz P t` (`CapAbs.v`) is the invariant of one table: `cap_wf`,
     `cap_repr_wf`, and a property `P` of each non-empty slot, specific to the
     kind: `mon_slot_wf` (the process controlled exists), `tsl_slot_wf` (hart and
     slots in range), `mem_slot_wf` (`mem_cap_repr_wf`, and the owner of a slot
     with a PMP entry exists). `kinv_{mon,tsl,mem}_inv` derive them from `kinv`.
   - `cap_read_spec` (`CapSpec.v`) returns, when access is granted, the slot,
     its abstraction as the record of its fields (what `cap_slot_facts`
     substituted), its owner, its bounds and `P`. `{Mon,Tsl,Mem}_valid_access_spec`
     restate it with the concrete fields and `P` spelled out, so that `wp_open`
     splits it (`*_cap_of v` is the record, as a notation). These are the
     database entries. The old form stays as `cap_valid_access_spec`, for
     `Mon_get_pid` and the introspection checks.
   - `kinv_facts` only posts `repr_wf` and `procs_wf`; each kind's tactic posts
     its table invariant. `cap_bounds` takes `cap_wf` from a table invariant
     when a side condition needs it.
   - Gone: `mon_target_facts` (and the process record in `mon_target`),
     `mem_run`, `tsl_run`, and the staged `all: cap_slot_facts ...; tsl_slot_facts
     ...` of the time slice operations. All operations except revoke now run with
     one `wp_run`. `syscall_mon_reg_get_refine` and `syscall_mon_yield_refine` no
     longer need `mon_target`.
   - `abs_rw` merges two results of the same read (`a = Some x`, `a = Some y`),
     `abs_step` rewrites again after reducing the fields of capabilities, and
     `abs_ids` rewrites identifiers for final comparisons. The spike's capability
     reads are gone; `RelSpike.v` uses the database.
   - Left: the revoke proofs post the facts of the child they read
     (`tsl_slot_facts`, `cap_wf_child`) by hand, and `mem_derivable` and
     `repr_mem_slot` still use `mem_cap_facts`: step 4, with revoke. The database
     entry for `Mem_clear_slot` still takes `mem_slots_wf`, which `mem_slot_wf`
     contains for non-empty slots.
   - Measures, against the state before step 2: the five `*Refine.v` files went
     from 1,749 to 1,726 lines; the `*Spec.v` files of capabilities grew by 132
     lines, the facts the reads return. Clean root build: 3m10s (user time 6m44s,
     against 7m24s before this step; one run each, on a machine whose times
     varied by a minute between runs).
4. **Migrate the operations** (done, see below). Monitor, time slice, memory, then the syscall arms
   and `TopRefine.v`, one commit per group. `kset_reg` and the `ret{2,3,4}` families
   are replaced here.

   **Decision point.** Measure lines and build time as in § Measures. If
   `SyscallRefine.v` and `TopRefine.v` have not shrunk noticeably, stop the
   migration and do items 1, 3 and 7 only (§ Measures, Cost).

   Done:
   - Operations. The operations of each kind except revoke already ran with one
     `wp_run` after step 3; revoke is now proved whole with `refine_run`, in 4 to
     6 lines per kind, and `exec_*_revoke_found`, the `_split` lemmas and
     `*_revoke_once_spec` are gone. New generic pieces: `ctable_inv_child` and
     `cap_child_facts` (the child read by revoke), `lookup_sync` (a read of a
     table updated at another index), `wp_nonzero_facts` in side conditions, and
     `wp_run_sync` synchronizing only after steps that establish a result.
     `RelSpike.v` is removed.
   - Syscall arms. `kset_reg`, `ks_set_reg`, the `ret{2,3,4}` and
     `sys_ret{2,3,4}` families and their lookups are replaced by `retl_reg_upd`
     (a write of a register before the epilogue is part of its update) and the
     tactic `sys_ret`, used by the 12 arms writing result registers.
   - Epilogue. It runs with the specifications of the database, and
     `proc_release_spec` for the release by the glue code; `ptable_explicit`
     turns the results into explicit updates of the table. `retl_result`,
     `kset2_state`, `alter2_as_insert` and the local commutation lemma are gone.
   - Left: the dispatch table of `TopRefine.v` (item 1, step 6), and the
     capability reads of `Mon_get_pid` and of the introspection checks, which
     still take the old form of `cap_valid_access_spec` (4 names of
     postconditions in `SyscallRefine.v`).

   Measures, against `d774b95` (the start of step 2):

   | | Before | After |
   |---|---|---|
   | `MonRefine.v`, `TslRefine.v`, `MemRefine.v` | 587 lines | 399 |
   | `SyscallRefine.v` | 714 | 528 |
   | `TopRefine.v` | 448 | 374 |
   | `theories/Verif`, all files (`RelSpike.v` excluded) | 5,816 | 5,720 |
   | Build of `theories/Verif`, user time, `make TIMED=1 -j4` | 383 s | 388 s |

   The proofs lost 26% of their lines; specifications and tactics gained most of
   it back (the facts the reads return, the generic lemmas). Build time is
   unchanged in total; per file, `SyscallRefine.v` went from 7 s to 18 s (the
   arms run the specifications now) and `TslRefine.v` from 123 s to 115 s.

   **Decision.** `SyscallRefine.v` and `TopRefine.v` shrank by 26% and 17%, so
   by the criterion above the plan continues. The gain is in the proofs, not in
   the total; it should show in the work still to do (step 8), which will be
   written against the new specifications. The main open cost is the side
   condition solver: about 0.4 s per call in the contexts of revoke, most of it
   rewriting the whole context (`wp_prepare`). That is where step 5 should
   start.
5. **Normal form on entry** (rescoped after step 4, see § Reflection after step 4;
   done, see below).
   Each fact is put in normal form once, when it enters the context: the
   postconditions opened by `wp_open`, the reads of tables, the conditions of
   branches, the facts of children. Side conditions then normalize the goal only,
   not the whole context on every call. Measured on `TslRefine.v` and
   `MemRefine.v` first. This subsumes the arithmetic normal form of
   `arith-normal-form`, whose stated risk (changing the shapes that fact-posting
   tactics match) is gone with those tactics.

   Done, first part:
   - `wp_norm_hyp` normalizes one fact (comparisons and decisions, header
     projections, `int64_to_nat`), applied where facts enter: `wp_branch`,
     `wp_get_lt`, `wp_open` and so `wp_use_spec`. `wp_prepare` normalizes the
     goal only. The values of constants are rewritten in each new link of a
     `w2n` (`wp_link_hook`), with a new mode of `barocq_simpl` for one hypothesis
     (`barocq_simpl "tag" in H`). The configuration parameters are left out of
     entry normalization: specifications state their preconditions with them.
     `cap_bounds` checks what it already posted up to conversion.
   - Hand proofs adapted to conditions arriving normalized: shorter in
     `cap_introspect_check_spec`; `w2n_eq_0` in `sched_refine`; the epilogue.
   - Measured: one side condition in the contexts of revoke went from about 1.0 s
     to about 0.3 s, but the build of `theories/Verif` only from 388 s to 376 s.

   **What the measurement showed.** The side conditions are not what makes the
   slowest proofs slow. The final line of `tsl_revoke_refine` (59 s, half of
   `TslRefine.v`) spends, over its four goals: `barocq_simpl "records" goal`
   (inside `abs_fields`, called twice) about 18 s; `kabs_eq` 20 s; `abs_decide`
   15 s; `abs_sync` 7 s (`idx_norm` rewriting `in *`). `barocq_simpl "records"
   goal` costs 9 s on a first call and still 2 s when it rewrites nothing: the
   Elpi search walks every subterm of the goal against the 331 generated
   lemmas, and the abstract side is large, as the capability's record literal
   appears about ten times. A plain unfolding of `RecordSet.set` is no
   replacement: it expands every update in the goal, not only the projected
   ones.

   Next, by this measurement:
   - Replace `barocq_simpl "records"` by a simplifier of projections of updates
     only (`proj (set g f r)` to `f (proj r)` or `proj r`), found by a
     traversal that does not try lemmas: this is the `Barocq.record` item of
     step 7, moved here (done).
   - Keep the abstract side small: the capability's literal is substituted
     everywhere its fields are used; reducing its projections as it is
     substituted, or keeping it as a variable with the equations of its fields,
     would shrink the goals that `kabs_eq` and `abs_decide` work on.
   - `abs_decide`: decide with a cheap solver first, the full one only if both
     directions fail with it.

   Done, second part (with the priority set after the first part: readability
   of proofs before speed; no proof script changes below):
   - `barocq_simpl "records"` reduces projections of updated records by a
     traversal of the term (`rec-simp` in `Gen.v`): `proj (set g f r)` to
     `f (proj r)` if `proj` is `g`, to `proj r` otherwise, for any record,
     with parameters or not; the result replaces the goal or hypothesis by
     `change`. The 22 uses are unchanged. The generator `Barocq.record`, its
     331 lemmas and the 12 hand-written lemmas on `cap_t` are removed;
     `Barocq.types` only does enumerations. The two lemmas under "records" that
     were not about projections (`perm_abs_of_u64`, `pmp_slot_abs_repr_0`) are
     now under "values", applied by `cap_fields`.
   - Measured back to back against `cde2fde` (the times of this machine drift
     by a third between sessions, so only measures of one session compare):
     `theories/Verif` from 623 s to 514 s (−17%); `TslRefine.v` 198 s to 155 s,
     `MemRefine.v` 146 s to 120 s, `SyscallRefine.v` 35 s to 24 s, `S3KGen.v`
     17 s to 4 s.
   - Tried and reverted: `abs_decide` with arithmetic first; no measurable gain.
   - Not done: keeping the abstract capability a variable rather than its
     literal. It would change the shape of the goals the proofs show, for speed
     only.
6. **Cheap and certain reductions** (done, see below). The dispatch table (item 1): generate
   `decode_of`, the arm table and the bounds. The introspection arms (item 5): one
   generic lemma over `CapRepr` with the new read specification, which also
   retires the old form of the capability reads (`Mon_get_pid`, the introspection
   checks). The kind specifications of the reads as instances of `cap_read_spec`,
   with the slot property unfolded by `wp_open`.

   Done, with readability first:
   - Dispatch. The arm is chosen by name: `sys_arm` finds the sub-handler
     `exec_syscall_X` in the goal and applies `syscall_X_refine` (the 25
     alternatives of `first` are gone; a new syscall needs its theorem, nothing in
     `TopRefine.v`). `decode_of` is the specification's decoding of the number of
     a constructor (`exec_syscall_decode (Int64.repr (Syscall_syscall_to_Z c))`),
     not a second table. `Barocq.enum` generates `E_of_Z_total` (every number
     below the number of constructors decodes), which replaces
     `syscall_of_Z_total` and its `do 28`; `decode_large` uses `repeat`.
   - Reads. `cap_read_post` (a notation, so that `wp_open` splits it) is the
     postcondition of `cap_read_spec`; the slot properties `{mon,tsl,mem}_slot_wf`
     are notations too. `{Mon,Tsl,Mem}_valid_access_spec` are one-line instances,
     and the record notations `*_cap_of` are gone. Facts come out as before:
     entry normalization reads `cr_owner v` etc. as the concrete fields.
   - Not done: the generic introspection lemma. The three arms are parallel and
     read directly; a lemma taking the check and raw specifications of a kind as
     parameters would be harder to read than the three proofs. The old form of
     the reads stays for `Mon_get_pid` and the introspection checks.
   - `TopRefine.v` and the four specification files: 181 lines removed, 114
     added (the generator of totality lemmas included).
7. **Generators, by measurement** (done). Rerun the instrumented build, then remove what
   does not fire. (`Barocq.record` is replaced by a simplifier in step 5.) The rest
   of item 5 (genericity across kinds) only where proofs are still duplicated.

   Measured on an instrumented copy of `6c38db3` (firings are upper bounds: they
   include attempts that backtracked):

   | Tag | Recorded | Fired | Firings |
   |---|---|---|---|
   | `words` | 16 | 8 | 764 |
   | `config` | 8 | 5 | 288 |
   | `abs` (generated by `Barocq.abs`) | 22 | 14 | 176 |
   | `values` | 2 | 2 | 7 |
   | `enums` | 2 | 1 | 1 |
   | `prim` | 1 | 0 | 0 |

   Specifications: 12 of 30 are applied by the run tactics; 16 others only by
   name in hand proofs; 2 by neither (`Proc_is_suspended_spec`,
   `Proc_get_vreg_spec`).

   Removed:
   - The tag "prim" and `abs_prim`: the one lemma left in it, `ptable_get_abs`,
     never rewrote through the database (it is used by name, 16 times).
   - In `abs_step`: `abs_owner` (the reads return the owner) and `abs_bool`
     (the results of specifications are oriented the other way); in `abs_sync`,
     the rewriting with table correspondences [x = cap_table_abs t] (none are
     posted since step 3).
   - `mem_cap_facts`, in `mem_derivable` and `repr_mem_slot`: the memory reads
     return these facts.
   - The non-emptiness of a slot with an abstraction, in `cap_bounds`: the reads
     return it.
   - `word_lia` (unused since the side condition solver lost its full
     fallback), `ptable_get_set_eq`, `ptable_set_set_eq`.

   Kept, although they do not fire: generated lemmas (values of unused
   configuration constants, three field lemmas of `Barocq.abs`, the round trip
   of the syscall enumeration), which cost little and may serve the extensions;
   the specifications of helpers that only the extensions call; the
   specifications applied by name (their entry in the database is harmless).

   Genericity across kinds (item 5): not done. The operations of each kind are 2
   to 6 lines; a statement generic over the kind would not read better. The
   introspection arms are discussed in step 6.

   `theories/Verif` is now 5,618 lines (5,816 before step 2).
8. **Step 11 of `PLAN.md`**, discharging the axioms, and the extensions, on the
   new infrastructure. Note that the two axioms of `preservation.v` are about the
   specification alone: the refactor helps the extensions, not them.

### Reflection after step 4

**The bottleneck was making two representations meet syntactically, not the
proofs.** Most of the effort of steps 2–4 went into rewrites that did not fire:
the abstract side as `kptable (kabs kb)` or as `array_abs proc_abs _`; `cr_free v`
against `types_mon_t_cfree v`; `mpid (cdata {| ... |})` left unreduced;
`reg_t2num (reg_abs Types_Reg_a1)`, `reg_a1` and `13` for one register;
`err_success 0` against `Error_success`; fields of updated records left in
hypotheses; `id_abs` facts rewritten too early; postconditions named by
position; two results of the same read not merged. The automation rewrites, and
rewriting is all or nothing on syntax: whether a proof goes through depends on
every fact having reached the same normal form, in the right order. There are
pieces of a normalizer (`barocq_simpl "abs"`/`"records"`, `cap_repr_simpl`,
`abs_fields`, `idx_norm`, lists of `cbn`), but nothing ensures that a fact is
normal when it enters the context, so each tactic normalizes again, and where
one does not, a proof breaks.

**The cost of side conditions has the same cause.** A call of `wp_side` costs
about 0.4 s in the contexts of revoke, mostly `wp_prepare` rewriting the whole
context again. Facts are normalized again and again because they were never
normalized once. This is why `TslRefine.v` takes about 115 s, and why the build
time did not change although the proofs are much shorter.

**What the refactor bought.** Facts returned by specifications instead of posted
by hooks: all operations but revoke run with one `wp_run`, and revoke went from
about 60 lines to about 5 per kind. The total did not change: the proofs lost 26%
of their lines, specifications and tactics gained them back. That is a gain only
if new work reuses them: the extensions will; the axioms of step 8 will not.

**What is not worth reducing further.** The operation proofs are at their floor.
The arguments by hand are the content (the caller is not the process yielded
to, the guarded wrap-around of PMP set and derive, the child within its parent).
The last 20 lines of the epilogue compare orders of register writes; a tactic
pays only with a second use.

### Spike result (step 0)

`theories/Verif/RelSpike.v`: all four proofs end in `Qed`, with no change to
existing files. One compile of each file, in sequence:

| Proof | Old lines | Old time | New lines | New time |
|---|---|---|---|---|
| `mon_delete` | 4 | 0.76 s | 4 | 0.57 s |
| `mon_suspend` | 5 | 0.91 s | 4 | 0.39 s |
| `mem_delete` | 4 | 2.07 s | 4 | 0.89 s |
| `syscall_mon_yield` | 30 | 1.38 s | 15 | 1.62 s |

Against the gate:

- No staged `all:`: met. Each proof is `rel_run`, then one `all:` on the final
  goals.
- No hand application of commutation lemmas: met for the operations, and the
  abstract steps of yield. Yield still uses `ptable_get_abs` once, in its argument
  that the caller is not the target.
- No process records: met. The only one left is in the statement of yield, for
  the busy hypothesis.
- Not slower: met overall (4.0 s down to 3.5 s). Yield alone is slightly slower,
  mostly in its hand-written finish; a single run does not separate that from noise.

What the spike changed in the design:

- **No `rel` definition is needed.** Plain `wp` works, if each helper's
  postcondition is an equation on the abstract side and that equation is rewritten
  into the goal right after the step (`rel_sync`). This also removes the feared
  mismatch with the `match`es of `exec_*`: they reduce as their scrutinees are
  rewritten.
- **Helpers return the state as an update.** `kb' = kb <| procs := procs' |>`, as
  `Mem_clear_slot_cap_spec` already did, not a variable with frame facts. It keeps
  the existing finishing tactics working.
- Booleans are returned as `if b then e = false else e = true`, which the sync
  can use directly.

Two findings about cost. Dispatching by head constant rather than by `first` was
needed. And an unreduced `if negb true` cost 6 s in yield, because `wp_branch` runs
the full side-condition solver on closed conditions before failing. Reducing them
first may speed up the existing proofs as well; this has not been tried there.

Not shown by the spike:

- `mem_pmp_set` is untested. Derive and revoke are covered in part 2 below.
- Line counts improve only for yield. The gain so far is structure and time.
- The six helper specifications wrap the old ones. Step 2 must replace them, not
  add to them.
- `ks_finish` is unchanged, including its update chains.

### Spike result, part 2: derive and revoke

All six proofs (`{mon,tsl,mem}_{derive,revoke}_rel`) end in `Qed`. Revoke is proved
as a whole: the `exec_*_revoke_found` definitions, `_split` lemmas and
`*_revoke_once_spec` are not needed, because `rel_run` unfolds through
`*_revoke_once` and the abstract side reduces with it.

| Proof | Old lines | Old time | New lines | New time |
|---|---|---|---|---|
| `mon_derive` | 13 | 6.4 s | 9 | 22.1 s |
| `mon_revoke` | 58 | 5.2 s | 12 | 21.2 s |
| `tsl_derive` | 14 | 22.0 s | 11 | 57.3 s |
| `tsl_revoke` | 68 | 36.6 s | 13 | 102.0 s |
| `mem_derive` | 18 | 22.1 s | 12 | 53.4 s |
| `mem_revoke` | 63 | 15.6 s | 13 | 50.2 s |
| total | 234 | 108 s | 70 | 306 s |

Old lines include the revoke scaffolding. New lines exclude the shared helpers and
tactics of the spike.

**The time column is not a fair comparison.** `RelSpike.v` imports the
specifications of all kinds, and `MonRefine.v` only those of monitors. Measured on
`mon_derive` alone, one run each, all in the imports of the spike:

| Variant | `run` | facts and abstract | finish | Total |
|---|---|---|---|---|
| Old tactics (`wp_run`, same imports as the spike) | 3.9 s | 6.8 s | 4.9 s | 15.6 s |
| New, as written | 6.6 s | 9.0 s | 7.8 s | 23.4 s |
| New, unused facts cleared | 7.3 s | 7.0 s | 5.1 s | 19.4 s |
| New, unused facts cleared, only `Hmon_wf` posted | 5.8 s | 6.2 s | 3.8 s | 15.9 s |

- The same old tactics take 6.4 s in `MonRefine.v` and 15.6 s here: imports alone
  cost about 2.5×. Each extra rule in the databases and `wp_norm` slows every side
  condition. Which ones are responsible has not been isolated.
- Against the same imports, the new proof is 1.5× slower as written, and equal once
  facts nothing uses are out of the context. This confirms D3 on one proof: the cost
  is what the context holds.

Consequences for the steps:

- Keep one file per capability kind, importing only that kind's specifications.
- Helpers should return only facts that are used, and `rel_intro` should post only
  the invariant of the table at hand. The `Hpost`s that `cap_slot_facts` inflates
  with record terms are the first to go.
- D3 stays unsolved here: `cap_slot_facts`, `*_slot_facts` and the child facts of
  revoke are still posted by hand in the tails, so these proofs are still staged.

**Not met yet:** the gate's "no staged `all:`" holds for the first four proofs, not
for these six, and "not slower" holds only after the changes above.

### What happens to the items below

| Item | Outcome |
|---|---|
| 1. Syscall arm table | step 6 |
| 2. Result registers | step 4, likely simpler |
| 3. Aliases | step 1 |
| 4. Uniform operation proof | replaced by `rel_run` |
| 5. Generic operations | step 7 |
| 6. `wp_run` control | expected to disappear; recheck after step 4 |
| 7. Arithmetic | step 5 (normal form on entry) |
| 8. Frame lemmas of `repr_wf` | recheck after step 2 |
| 9. Further proof work | step 8 |

### Measures

Baseline at `94bb565`: clean build about 2m50s; 1,778 lines in `*Spec.v` and the
monitor, time slice and memory `*Refine.v`, plus 1,162 in `SyscallRefine.v` and `TopRefine.v`;
404 registered lemmas with 106 firing; 9 of 31 specifications applied automatically.
Rerun the same instrumentation after step 4.

**Cost.** Steps 2–4 rewrite most of the proofs that currently work, while no
result changes: the theorems are already proved. The case for doing it is the
remaining work (step 11, the extensions, changes to the sources). If that work is
not going ahead, items 1, 3 and 7 alone give most of the value at a fraction of the
cost.

## Inventory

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
  lemmas applied automatically by `abs_step`. Of 11, 3 fire, 7 times in total. Part
  of this is by construction: `SyscallRefine.v` and `TopRefine.v` never call
  `abs_step`, and hold 11 of the 14 hand applications of these lemmas in proofs
  (`ptable_get_abs` has 17 named uses: 9 in such proofs, 8 inside other commutation
  lemmas). Those proofs were written by hand because each needs the concrete
  process record, known only once a fact is posted, and the state is by then a
  chain of updates. Four lemmas are never used at all (`ptable_busy_get_abs`,
  `ptable_pmp_get_abs`, `ptable_reg_get_abs`, `ptable_suspend_get_abs`). See
  design issue D2.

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
