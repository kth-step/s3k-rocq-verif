# Vessel + param2 refinement: plan, design, progress

Experiment on branch `ai-refinement+coqeal`: redo the refinement proofs of
`theories/Verif` with a CoqEAL-style separation of data refinement and
functional refinement, then automate it and compare with the existing approach.
See `spike/` for the two spikes that motivated it.

## Plan

1. Redo all refinements of the existing approach in "plain" Vessel + param2
   style, up to `syscall_refine`, `sched_refine`, `syscall_step_kinv` and
   `sched_kinv` with identical types and assumptions.
2. Develop a `ks_run`-like tactic for the functional step (pure abstract
   programs).
3. Automate the plain proofs with it; measure the difference (time, LOC).
4. Compare the automated version with the existing approach (time, LOC,
   including the LOC of the automation machinery of each).

### Rules for "plain" proofs

- Allowed: definitions and invariant lemmas of the existing development
  (`kabs`, `kinv`, `repr_wf`, `cap_wf`, `CapAbs`/`KernelInv`/`ProcAbs` facts,
  `Lib/Wp.v` rules, `Lib/Word.v`).
- Not allowed: the project automation (`WpTactics`, `AbsTactics`,
  `CapTactics`, `KernelTactics`, the `Gen` databases and generated lemmas used
  through `barocq_simpl`).
- Vessels are hand-written; each is checked against the generated code by
  `reflexivity`.

### Measurement

- LOC: `coqwc` per file (spec, proof, comments), machinery counted separately.
- Time: proof-check CPU time (user + sys) per file, `rocq c` inside
  `_build/default` against the Dune-built dependencies, best of 3 runs.
- Baseline (existing approach) measured at commit `930ab6e` before any change:
  `bench/baseline/` (script `bench/time_files.sh`). Total 114.4 s CPU;
  `coqwc`: 2423 spec, 1597 proof, 988 comment lines.

## Design

Code lives in `theories/Verif/Vessel/` (S3K-specific) and `theories/Verif/Lib/`
(generic: `Param.v`, `WordRel.v`).

- **One record of operations** `Ops` with type parameters for every kind of
  data. Vessels take `o : Ops ...` and call each other, so parametricity
  composes: `derive.param2` on `Ops`, its projections and each vessel.
- **Concrete instance** `ops_C`: Barocq types and operations. `F_G ops_C = F`
  by `reflexivity` for every Barocq function `F`.
- **Abstract instance** `ops_A`: the decoded state. Machine numbers (table
  indices, capability extents and bases, process identifiers, frame lengths,
  hart, the timeout) become `nat`, with arithmetic modulo `2^64`
  (`Lib/WordRel.v`). Bit-level words (process state word, registers, PMP
  configuration and addresses, packed introspection results, error codes)
  stay words. Process records stay as they are: all their content is
  bit-level.
- **Data step**: one theorem `Ops_R ops_C ops_A` from one relatedness lemma
  per operation; every vessel is then related at the two instances by its
  `_R` lemma.
- **Functional step**: each vessel at `ops_A` against ExecSem, through an
  abstraction `dabs` of the decoded state with `kabs = dabs ∘ decode`.
  Emptiness of slots, identifiers as `option nat`, PMP unpacking, overflow and
  the specification's control flow are handled here.

## Chunks

Step 1 and steps 2-4 are split into chunks, each sized for one session. A
chunk lists its files, what to prove, where the existing proof is (to mirror
statements and reasoning, not tactics), and when it is done. Chunks are done in
order unless noted; a chunk only depends on earlier ones.

### Starting a chunk

- Read this file, then the headers of the `Vessel/F*.v` files the chunk builds on.
- Build a file with `dune build ./theories/Verif/Vessel/X.vo`; the full build
  with `dune build`. For a goal in the middle of a proof, copy the prefix of
  the file to the scratchpad, end it with `Show. Admitted.`, and compile it
  inside `_build/default` with `rocq c -Q theories S3K`.
- Add each new file to `theories/Verif/Make` (under the `Vessel/` block) and
  run the static checks of `AGENTS.md` before committing.
- At the end: tick the chunk below, add any observation, commit.

### Conventions of the functional step

- State results with `op_A` (`FCap.v`) for capability operations; with
  explicit equations (`F_G ops_A k ... = Some ...`) for helpers, as in `FProc.v`.
- Hypotheses: `kinv_A k` and `id_of ob = Some oa` for the caller; arguments
  that come from registers are numbers below `Int64.modulus`.
- Proof pattern (see `FMon.v`): `unfold` the vessel and the specification,
  `change (kmon_tbl (dabs k)) with (dtable_abs k.(ka_mon))`, the access lemma
  (`mon_access`), `destruct` the slot record, then `cbn [ops_A ...]` with an
  explicit list of projections, `aset_A_lookup`, `add_n_small`/`sub_n_small`
  with the bounds of `dtable_wf`, `dabs_set_*`, `dtable_insert`,
  `dcap_abs_nonempty`/`dcap_abs_empty`, `repr_A_set_*`.

### Step 1: plain proofs

- [x] **C0 Infrastructure.** Baseline; `Lib/Param.v`, `Lib/WordRel.v`;
  `Vessel/Ops.v` (116 operations), `Vessel.v` (87 vessels), `Conc.v`
  (`ops_C`, 87 conversion checks), `Abs.v`, `Data.v` (`ops_R`,
  `syscall_step_data`, `Sched_sched_data`), `Dabs.v` (`dabs`, `kabs_dabs`,
  `repr_A`, `kinv_dec`, `DCap`, `dtable_wf_of`), `FProc.v` (all process
  helpers), `FCap.v` (`op_A`, `vaccess_spec`, updates).
- [x] **C1 Monitor** (`FMon.v`). Access, `Mon_get_pid_A`,
  `Mon_introspect_check_A`, `Mon_introspect_raw_A`, `Mon_reg_get_check_A`,
  delete, transfer, derive, revoke, suspend, reg set. The vreg operations are
  left out (arms 24-27 are excluded); `Mon_yield_G` goes with its arm (C7).
- [x] **C2 Time slices** (`FTsl.v`). `dsched_shape`, `kinv_dsched_shape`,
  `Sched_set_A` (as `sched_set` on `sched_abs_A`), `tsl_slot_A` (extents of a
  non-empty slot, from `tsl_table_wf`); access, delete, transfer, derive,
  revoke, introspect check, raw0, raw1.
- [ ] **C3 Memory, part 1** (new `FMem.v`). Valid access, `Mem_clear_slot_G`,
  delete, transfer, revoke. Existing: `MemSpec.v`, `MemAbs.v`. Uses
  `Proc_pmp_clear_A`.
- [ ] **C4 Memory, part 2** (`FMem.v` or new `FMemPmp.v`). Derive
  (`Mem_derivable_G`), PMP set (`Mem_valid_pmpconf_G`, NAPOT decoding, the
  guarded wrap-around of `Mem_valid_pmpconf_abs`), introspect check, raw,
  base, size. Existing: `MemSpec.v`, `MemAbs.v`.
- [ ] **C5 Scheduler** (new `FSched.v`). `Sched_sched_G` at `ops_A` against
  `exec_sched`, with the timeout as `add_n`. Existing: `TopRefine.sched_refine`,
  `SchedAbs.v`, `KernelInv.kinv_hsched`, `kinv_sched_proc`. Independent of
  C2-C4: can be done any time after C0.
- [ ] **C6 Syscall arms, part 1** (new `FSyscall.v`). Decoded `sys_finish` and
  `sys_op_A` (as `SyscallSpec.sys_op_spec`), `sys_op_of_op_A`, `sys_err`;
  arms pid_get, sync, yield, invalid; the arms that are one capability
  operation (deletes, derives, revokes, suspend); the grant arms through
  `Mon_get_pid_G` (`sys_mon_target`). Needs C1-C4.
- [ ] **C7 Syscall arms, part 2** (`FSyscall.v`). Arms that write result
  registers (`retl_reg_upd`, `regs_eq` reasoning): the three introspections,
  mon_reg_get; and mon_reg_set, mon_yield (caller busy, so not the target),
  mem_set, mon_mem_set, mem_derive (permission bits). Existing:
  `SyscallSpec.v`, `KernelAbs.retl_*`.
- [ ] **C8 Top level** (new `Top.v`). Dispatch (decoding of the syscall
  number, exclusion of 24-27), the handler epilogue (pc + 4, a0, release), and
  `syscall_refine'`, `sched_refine'`, `syscall_step_kinv'`, `sched_kinv'`
  composed from `syscall_step_data`/`Sched_sched_data`, `kinv_dec`,
  `kabs_dabs`. Done when each has the type of its `TopRefine` counterpart
  (check with `type of`) and the same `Print Assumptions`.
- [ ] **C9 Measure step 1.** `coqwc` and `bench/time_files.sh` (3 runs) on
  `Lib/Param.v`, `Lib/WordRel.v`, `Vessel/*.v`; table in this file, split into
  vessels/instances (mechanical), data step, functional step.

### Steps 2-4

- [ ] **C10 Tactic design.** Survey the plain proofs of C1-C8 for recurring
  steps; design the tactic (stepping the abstract program and the
  specification together, finding facts by shape) and its databases. Write
  the design here before implementing.
- [ ] **C11 Tactic implementation** (generic part in `Lib/`, S3K hooks in
  `Vessel/`), tried on `FMon.v`.
- [ ] **C12 Automate** the remaining `F*.v` files, keeping the plain ones for
  the comparison (e.g. as `F*Plain.v`, excluded from the default build or
  kept in a tag).
- [ ] **C13 Measure and compare**: plain vs automated (step 3), automated vs
  the existing approach including machinery (step 4). Write the report.

## Observations so far

- The data step costs no per-function proof: 116 one-line relatedness goals
  closed by one tactic (`Data.op_R`), and parametricity for all 87 vessels.
- Vessels convert to the generated code by `reflexivity` without exception.
- Plain functional proofs need care with record updates of section variables
  (`<| ... |>` reduces only on constructors: destruct the slot, or use
  projection lemmas such as `ka_err_set_err`), and with `cbn` reducing
  `decide` on both sides at once (`rewrite ?decide_True`).
- Helpers that return a value (not a state) are stated as one equation whose
  right-hand side is a `match` on the specification's access check (e.g.,
  `Mon_get_pid_A` returns `S mpid`, i.e., the one-based identifier), or as a
  `match` of equations when the success case carries a fact (introspect
  check: `j < 32`; reg get check: the process record).
- Operations that touch a controlled process compose with the `FProc.v`
  lemmas through one bridge lemma (`mon_proc`: the process of a non-empty slot
  exists, with its identifier); the rest is the same pattern as delete.
- For slots with many fields (time slices), destructing the slot record and
  then one guarded `cbn -[Sched_set_G dabs id_of sched_set cap_set dtable_abs
  aset_A]` reduces all record updates and projections on both sides at once;
  this is shorter than the explicit `cbn [...]` lists of `FMon.v`. A
  `destruct (decide P)` also rewrites the specification's own `decide P`, so no
  `rewrite decide_True` is needed for it afterwards.
