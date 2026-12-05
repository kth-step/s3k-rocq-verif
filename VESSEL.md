# Vessel + param2 refinement: plan, design, progress

Experiment on branch `ai-refinement+coqeal`: redo the refinement proofs of
`theories/Verif` with a CoqEAL-style separation of data refinement and
functional refinement, then automate it and compare with the existing approach.
Two spikes (monitor delete and revoke as vessels with `derive.param2`)
motivated it; they were removed once the full development replaced them (in
git history before the move to `theories/Vessel`).

## Layout

The development lives in `theories/Vessel` (package `rocq-s3k-vessel`,
logical path `S3K.Vessel`), apart from the existing approach in
`theories/Verif`, which it imports for the shared definitions, abstractions,
the invariant, and `Verif/Handler.v` (the glue-code model and syscall-number
decoding, shared with `Verif/TopRefine.v`).

- `Vessel/Lib/`: `Param.v`, `WordRel.v` (data step), `FsTactics.v` (`fs_run`).
- `Vessel/Proofs/`: `Ops.v`, `Vessel.v`, `Conc.v`, `Abs.v` (the vessels and
  their two instances), `Data.v` (the data step), `KernelAbs.v`,
  `ProcSpec.v`, `CapSpec.v`, `FsS3K.v` (the S3K hooks of `fs_run`),
  `MonSpec.v`, `SchedSpec.v`, `TslSpec.v`, `MemSpec.v`, `SyscallSpec.v`,
  `TopRefine.v`. Each `MonSpec`/`TslSpec`/`MemSpec` holds the helper lemmas,
  the hooks of its kind for `fs_run`, and the operations proved by `fs_run`.

The chunk records and measurements below were written before the move and
use the old names: `Verif/Vessel/X.v` is now `Vessel/Proofs/X.v`, and
`Dabs` → `KernelAbs`, `FProc` → `ProcSpec`, `FCap` → `CapSpec`, `FMon` →
`MonSpec`, `FTsl` → `TslSpec`, `FMem` → `MemSpec`, `FSched` → `SchedSpec`
(which now also holds `Sched_set_A` and the schedule shape), `FSyscall` →
`SyscallSpec`, `Top` → `TopRefine`; `FMonFs`/`FTslFs`/`FMemFs` were merged
into the `*Spec` files, replacing the plain proofs of the 15 operations
(which remain in git history and in the C9/C12 measurements).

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

Code lives in `theories/Vessel/Proofs/` (S3K-specific) and
`theories/Vessel/Lib/` (generic: `Param.v`, `WordRel.v`, `FsTactics.v`); see
"Layout".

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
- Build a file with `dune build ./theories/Vessel/Proofs/X.vo`; the full build
  with `dune build`. For a goal in the middle of a proof, copy the prefix of
  the file to the scratchpad, end it with `Show. Admitted.`, and compile it
  inside `_build/default` with `rocq c -Q theories S3K`.
- Add each new file to `theories/Vessel/Make` and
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
- [x] **C3 Memory, part 1** (`FMem.v`). `Mem_clear_slot_A` (as
  `ptable_pmp_try_clear`), access, `mem_slot` (slot and owner facts of a
  slot), delete, transfer, revoke.
- [x] **C4 Memory, part 2** (`FMem.v`). `add_n_wrap`, `Mem_derivable_A`,
  `Mem_valid_pmpconf_A` (the guarded wrap-around, on decoded slots); derive,
  PMP set (with `slot_of reg` for the slot argument), introspect check, raw,
  base, size.
- [x] **C5 Scheduler** (`FSched.v`). `kinv_sched_proc_A`, `sched_A`:
  `Sched_sched_G` against `exec_sched`, with the active process as `id_of
  ka_active` and the timeout as `mod64 fin` (the original has `nat_to_int64
  fin`).
- [x] **C6 Syscall arms, part 1** (`FSyscall.v`). `sys_finish_A`, `sys_op_A`,
  `sys_finish_same_A`, `sys_op_of_op_A`, `sys_err_A` (also the invalid
  arms); pid_get, sync, yield; mon/tsl/mem delete and revoke, mon/tsl
  derive, suspend; `sys_mon_target_A` and the three grants. Arms take the
  register words `i` and call the vessel at `w2n i`, as the dispatch does.
- [x] **C7 Syscall arms, part 2** (`FSyscall.v`). mem_derive (permission
  bits), mon_reg_set, `sys_mem_set_A` with mem_set and mon_mem_set
  (`pmp_slot_abs_slot_of`), invalid; for a caller `pr` at `p`: the three
  introspections and mon_reg_get (`set_reg_A`, `retl_reg_upd_A` and the
  tactics `set_regs`, `sys_ret_A`), mon_yield (caller busy).
- [x] **C8 Top level** (`Top.v`). `dispatch_A` (decoding of the syscall
  number with `TopRefine.decode_spec`/`decode_large`, exclusion of 24-27, one
  arm per constructor), the epilogue on the abstract process table
  (`epi_same`, `epi_release`: the handler writes then releases, the
  specification releases then writes), `syscall_step_A`; `syscall_refine'`,
  `sched_refine'`, `syscall_step_kinv'`, `sched_kinv'` from the data step
  (`data_Some`), `kinv_dec`, `kabs_dabs`. Each has the type of its `TopRefine`
  counterpart (checked with `constr_eq` on `type of`) and the same `Print
  Assumptions`.
- [x] **C9 Measure step 1.** Data in `bench/vessel/` (`step1_times.csv`,
  `step1_summary.txt`, `step1_coqwc.txt`). CPU time is user + sys, best of 3.

  The baseline (all of `Verif`) splits into a layer that both approaches use,
  and the existing approach's own files. The plain approach imports the
  shared layer and is all new; its files are measured against the Dune-built
  dependencies, so the shared layer is not in its numbers.

  | Part | Files | spec | proof | CPU s |
  |---|---|---:|---:|---:|
  | **Shared** (definitions, abstractions, invariant) | `Lib/Word`, `Lib/Abs`, `Lib/WordZify`, `Bits`, `Config`, `CapAbs`, `MonAbs`, `TslAbs`, `MemAbs`, `ProcAbs`, `SchedAbs`, `KernelAbs`, `KernelInv` | 912 | 770 | 21.4 |
  | **Existing approach** | | **1511** | **827** | **93.1** |
  | – automation | `Lib/Gen`, `Lib/Wp`, `Lib/WpTactics`, `Lib/AbsTactics`, `CapTactics`, `KernelTactics`, `S3KGen` | 760 | 202 | 7.5 |
  | – specs and proofs | `CapSpec`, `ProcSpec`, `MonSpec`, `TslSpec`, `MemSpec`, `SchedSpec`, `SyscallSpec`, `TopRefine` | 751 | 625 | 85.6 |
  | **Plain approach** | | **2632** | **1727** | **32.4** |
  | – mechanical | `Ops`, `Vessel`, `Conc`, `Abs` | 1548 | 87 | 12.0 |
  | – data step | `Lib/Param`, `Lib/WordRel`, `Data` | 228 | 126 | 3.0 |
  | – functional step | `Dabs`, `FCap`, `FProc`, `FMon`, `FTsl`, `FMem`, `FSched`, `FSyscall`, `Top` | 856 | 1514 | 17.3 |

  - LOC: the plain approach has 4359 lines against 2338 for the existing
    approach (of which 962 are its automation). Without the mechanical part,
    which could be generated (see "To ponder" below), the hand-written plain
    proofs are 2720 lines, against 1376 for the existing specs and proofs.
    Most plain proof lines are the functional step.
  - Time: the plain approach checks in 35% of the CPU time of the existing
    one (32.4 s against 93.1 s); the hand-written part alone in 20.3 s against
    85.6 s. The costliest plain file is `Ops.v` (`derive.param2` on the record
    and its 116 projections); the costliest existing ones are `MemSpec.v` and
    `TslSpec.v`.
  - Caveats: the shared layer is not automation-free (several of its files
    import `Wp` or `Gen` and register lemmas for the existing tactics); the
    split above puts each file on one side. `Conc.v` and `Top.v` import
    `TopRefine` (for the definition `syscall_step` and the decoding facts of
    syscall numbers), so building the plain approach currently builds the
    existing one too; moving those to a shared file would cut the dependency.

### Steps 2-4

- [x] **C10 Tactic design.** See "Design of the functional-step tactic" below.
- [x] **C11 Tactic implementation.** `Lib/FsTactics.v` (generic loop, hooks,
  lookups, decisions, arithmetic) and `Vessel/FsS3K.v` (hooks for S3K:
  `ops_A` reduction, projections, tables, facts, process calls, the monitor
  access case, the finish for `op_A`). Tried in `Vessel/FMonFs.v`: the six
  monitor operations (delete, transfer, derive, revoke, suspend, reg_set),
  same statements as `FMon.v`, each proved by `unfold ...; fs_run`.

  | | proof lines (6 ops) | CPU s |
  |---|---:|---:|
  | plain (`FMon.v`, whole file incl. helpers) | 128 | 1.79 |
  | `fs_run` (`FMonFs.v`, the 6 ops) | 6 | 5.42 |
  | machinery: `FsTactics.v` / `FsS3K.v` (coqwc spec+proof) | 69 / 181 | 0.79 / 1.17 |

  The proof scripts shrink to one line each; checking is about 3x slower
  than the plain proofs (the loop tries its rules in order at every step, and
  the projection rule tries a `change` per projection name). Hooks cover the
  monitor table only so far; C12 adds the tsl and mem access cases, the
  schedule, `Mem_clear_slot`, and the finish for `sys_op_A`.
- [x] **C12 Automate.** All 15 capability operations (`op_A` results) are
  proved by `unfold ...; fs_run`, with the statements of the plain files:
  `FMonFs.v` (6), `FTslFs.v` (4), `FMemFs.v` (5, including PMP set). The
  plain files stay as they are and are still built (the automated files use
  their helper lemmas: access, `Sched_set_A`, `Mem_clear_slot_A`, the checks
  of derive and PMP set).

  | | plain proof lines | automated | plain CPU s (whole file) | automated CPU s |
  |---|---:|---:|---:|---:|
  | monitor (6 ops) | 128 | 6 | 1.78 | 5.78 |
  | time slices (4 ops) | 134 | 4 | 2.45 | 10.22 |
  | memory (5 ops) | 208 | 5 | 3.08 | 20.69 |
  | **total** | **470** | **15** | 7.31 | 36.69 |
  | machinery: `FsTactics.v` + `FsS3K.v` | | 73 + 300 | | 0.80 + 1.20 |

  Not automated, and why:
  - helper lemmas stated as equations or as `match`es (`*_access`,
    `*_introspect_*_A`, `Mon_get_pid_A`, `Mon_reg_get_check_A`,
    `Sched_set_A`, `Mem_clear_slot_A`, the checks): they are what the tactic
    uses, and their statements need a finish for equations (not written);
  - `FProc.v`: bit-level reasoning on process words, not the tactic's domain;
  - `FSched.v`: one theorem with an existential result shape (`sched_A`);
  - `FSyscall.v`: the arms are already one line each from the `op_A` lemmas,
    except the register-writing ones, which have their own two tactics;
  - `Top.v`: list reasoning on the process table and composition.

  For the CPU time: checking with `fs_run` is about 5x slower than the plain
  proofs (36.7 s against 7.3 s for the three files), but still faster than
  the existing approach for the same operations (`MonSpec` 11.3 s, `TslSpec`
  21.8 s, `MemSpec` 36.3 s, which also contain helpers).
- [x] **C13 Measure and compare.** See "Report" below.

## Report (C13)

All numbers are `coqwc` spec + proof lines and proof-check CPU time (user +
sys, best of 3, against Dune-built dependencies), from `bench/baseline/` and
`bench/vessel/`. The shared layer (definitions, abstractions, invariant:
1682 lines, 21.4 s; see C9) is used by both approaches and left out below.
"Automated" is the plain development with the 15 capability-operation proofs
replaced by their `fs_run` versions and the tactic added; its time is given
as a range, because the plain files are still built in full (the automated
files use their helper lemmas).

### What was built

- **Same results.** `syscall_refine'`, `sched_refine'`, `syscall_step_kinv'`,
  `sched_kinv'` have the types of the `TopRefine` theorems (syntactically,
  `constr_eq`) and the same `Print Assumptions`.
- **Clean separation.** The data step (Barocq words and records to decoded
  numbers and records) is one theorem `Ops_R ops_C ops_A` plus parametricity
  (`derive.param2`) for all 87 vessels: no per-function proof. The functional
  step (decoded program against the specification) is pure: two terms
  compared by equality, no `wp`.

### Step 3: plain against automated

| | spec | proof | total | CPU s |
|---|---:|---:|---:|---:|
| Plain | 2632 | 1727 | 4359 | 32.4 |
| Automated | 2982 | 1295 | 4277 | 64–71 |
| – of which the 15 operations | (statements unchanged) | 15 (was 470) | | 36.7 (was ≤ 7.3) |
| – of which the tactic (`FsTactics.v`, `FsS3K.v`) | 350 | 23 | 373 | 2.0 |

- The tactic removes 455 proof lines for 373 lines of machinery; a net gain
  of about 80 lines on these 15 proofs, and every new operation of the same
  shape is now one line.
- Checking is slower: about 5x on the operations (the loop tries its rules
  in order at every step; the projection rule tries each named projection).
  No tuning was attempted.
- Not automated: helper lemmas (equation- or `match`-shaped), process
  helpers (bit-level), the scheduler (one theorem), the register-writing
  syscall arms (two local tactics), the top level (list reasoning). See C12.

### Step 4: automated against the existing approach

| | spec | proof | total | CPU s |
|---|---:|---:|---:|---:|
| Existing approach | 1511 | 827 | 2338 | 93.1 |
| – automation (`Gen`, `Wp`, `WpTactics`, `AbsTactics`, `CapTactics`, `KernelTactics`, `S3KGen`) | 760 | 202 | 962 | 7.5 |
| – specs and proofs (`*Spec`, `TopRefine`) | 751 | 625 | 1376 | 85.6 |
| Vessel approach, automated | 2982 | 1295 | 4277 | 64–71 |
| – mechanical (`Ops`, `Vessel`, `Conc`, `Abs`) | 1548 | 87 | 1635 | 12.0 |
| – data step (`Lib/Param`, `Lib/WordRel`, `Data`) | 228 | 126 | 354 | 3.0 |
| – functional step (statements, helpers, top level, 15 one-line operations) | 856 | 1059 | 1915 | ≤ 54 |
| – tactic (`FsTactics.v`, `FsS3K.v`) | 350 | 23 | 373 | 2.0 |

- **Size.** The vessel approach is 1.8 times the size of the existing one
  (4277 against 2338). The difference is the mechanical part (1635 lines):
  without it, 2642 against 2338. With the mechanical part generated (see
  "To ponder": all of it is derivable from the generated code and a role
  map), the hand-written part would be 13% larger than the existing approach.
- **Machinery.** 373 lines for `fs_run` (of which 73 generic) plus the
  generic data-step library (`Param`, `WordRel`: 191 lines), against 962
  lines of existing automation (of which 715 generic: `Gen`, `Wp`,
  `WpTactics`, `AbsTactics`). The vessel approach needs no Elpi databases of
  generated lemmas and no word normalization in its tactic: the data step
  has done that once.
- **Time.** 64–71 s against 93.1 s: the automated vessel approach checks in
  70–76% of the time of the existing approach; the plain one in 35%. The
  existing approach spends its time in `MemSpec` (36.3 s), `TslSpec` (21.8 s)
  and `MonSpec` (11.3 s), where `ks_run` runs Barocq code under `wp`; the
  vessel approach spends it in `FMemFs` (20.7 s), `FTslFs` (10.2 s) and
  `Ops.v` (6.8 s, parametricity of the record).
- **Proof scripts.** Both approaches prove an operation in one to three
  lines (`ks_run. all: abs_step; ks_finish.` against `fs_run.`); the
  existing approach also automates its helpers, which the vessel approach
  proves plainly.

### Assessment

- The separation works and is cheap where it was expected to be expensive:
  the data step costs no per-function proof, and the functional step needs
  no knowledge of words or Barocq records. Its plain proofs were
  straightforward to write chunk by chunk.
- The price is the mechanical layer (vessels, operation record, instances),
  1635 lines, all of it derivable: the main lever for size is generating it
  (an Elpi command over the generated code and a role map), not more tactics.
- `fs_run` is small and generic in its loop; its S3K hooks grew by 5–10 rules
  per kind of capability. It is slower than the plain proofs; ordering the
  rules by head symbol (or an Elpi dispatch) is the obvious next step.
- Open items: cut the dependency of `Conc.v`/`Top.v` on `TopRefine` (move
  `syscall_step` and the decoding facts to a shared file); a finish for
  equation-shaped helpers, to automate them as well; tune `fs_run`; generate
  the mechanical layer and the name lists.

## Tuning of `fs_run` (after C13)

The tactic changes of the follow-up phase on branch
`ai-refinement+coqeal+elpi` (its chunks E1-E4, recorded in its `VESSEL.md`;
`theories/Vessel/Lib/FsTactics.v`, `Proofs/FsS3K.v`, `Proofs/MonSpec.v`,
`Proofs/TslSpec.v` and `Proofs/MemSpec.v` are taken from its commit
`96e73d1`). That phase went on to generate the mechanical layer from a role
map; this branch keeps it written out. Where the sections on the tactic
below differ, this section is current.

**Result** (measured in one session, before and after; best of 3, user +
sys; `bench/vessel/tuning_*`): `theories/Vessel` checks in 42.9 s instead of
65.1 s, the three Spec files in 15.4 s instead of 37.6 s (`MemSpec` 21.3 to
6.8, `TslSpec` 10.5 to 5.1, `MonSpec` 5.9 to 3.5); no other file changes.
`coqwc` of the five files: spec 662 to 707 lines (the tactic), proof 277 to
236 (the five helpers). The top-level theorems keep their types and
assumptions (`bench/check_top.sh <repo>` after `dune build`).

**Where the time went** (profile at C13's code, share of `fs_run` time in
`MonSpec`/`TslSpec`/`MemSpec`): side conditions 36/31/47%, of which most
failed (69-79% of the calls of `fs_solve` fail, and a failing `lia` costs
as much as a succeeding one); the hooks' own matching 40-60% added up;
projections only 4-7%, which C13 suspected.

**Changes:**

- **Matching order.** `match goal with H : ?l = Some _ |- context [?l] =>
  rewrite H end` matches the conclusion first and tries every subterm as
  `?l` before looking at the hypotheses: 46 ms per call on a goal of
  `mem_pmp_set_A`, against 0.05 ms for `match goal with H : ?l = Some _ |- _
  => lazymatch goal with |- context [l] => rewrite H end end`. Seven rules
  were rewritten this way. This was the largest gain (the three Spec files
  28.4 s to 15.7 s).
- **`fs_lia`**: `lia` without the conversion of `/` and `mod`, which
  `ZifyNat` switches on for every `lia` and which scans the whole context.
- **Guards** for the rules whose side conditions were retried and failed at
  every step: `slot_of` (only once a hypothesis says whether the slot is 0)
  and `fs_arith` (`add_n` inner first; `sub_n n m` once a hypothesis
  mentions `n` and `m`). A generic memo of failures is not possible:
  Ltac2 has no global mutable state.
- **`fs_solve`**: `fast_done` first and Std++ `done` last (only for what
  `lia` cannot prove); the modulus as a hypothesis instead of `rewrite
  ?modulus64 in *`; projections tried only when the goal has a record
  update.
- **Hooks scoped by import.** The global Ltac slots that the Spec files
  redefined with `::=` are Ltac2 mutable definitions (`fs_*_rules`), set with
  `#[export] Ltac2 Set` and combined with `fs_or`: a rule is active where
  its file is imported. `FsS3K.v` declares three slots (`fs_kind_case`,
  `fs_kind_facts`, `fs_kind_calls`) that each Spec file extends. No `::=`
  is left.
- **A finish for equations, `fs_close`** (generic): split conjunctions,
  open existentials with an evar found by unification with a later
  conjunct, close syntactic equations and `Some a = Some b`, else
  `fs_solve` after specializing the context's implications; if that fails
  and the loop can progress, loop again. Five helpers are now `unfold F_G.
  fs_run.`: `Mon_get_pid_A`, `Mon_reg_get_check_A`, and the three
  `*_introspect_check_A`. The others stay plain: they come before `FsS3K.v`
  in the import order (`ProcSpec`, `CapSpec`), the rules use them (access
  lemmas, facts of the invariant), or they are bit-level or wrap-around
  reasoning (packed slots, `Mem_derivable_A`, `Mem_valid_pmpconf_A`), or
  list updates of the schedule.

**Tried and rejected:**

- **Elpi dispatch** of the hooks, by an Elpi database of rules: scoping as
  wanted, but 18% slower. An Elpi tactic costs 2.3 ms per call when it
  fails and 2.9 ms more than the rule when it succeeds, mostly translating
  the large goal and context; `MemSpec` makes about 840 hook calls. Elpi
  pays off when entered once per command (as `derive.param2`), not per
  step.
- **Dispatch by head symbol**: after the matching fix, finding the rule is a
  small part of the time.
- **Std++ tactics**: `case_decide`/`case_bool_decide`/`case_match` search
  the hypotheses first and do not close impossible branches;
  `simpl_option` works on Std++'s `mbind`, not Barocq's `bind`;
  `simplify_list_eq` also rewrites the context, which other rules match on;
  a failing `naive_solver` is expensive.

## Design of the functional-step tactic (C10)

### Survey of the plain proofs

The functional step has 1514 proof lines (`F*.v`, `Dabs`, `Top`). Counting
occurrences of the recurring steps in `FMon`, `FTsl`, `FMem`, `FSched`,
`FSyscall`, `Top` (in that order):

| Step | Occurrences |
|---|---|
| `cbn [...]` with explicit lists (reduce binds, `ops_A` projections, record updates) | 38 40 56 8 40 10 |
| rewrite a known lookup (`Ha`, `Hb`), lookups in inserted lists, `aset_A_lookup` | 23 20 24 1 3 1 |
| access lemma (`*_access`, `*_check_A`), and the denied branch (`op_A_err`) | 20 13 18 0 0 0 |
| decisions: `destruct (decide ...)`, `case_bool_decide`, `bool_decide_eq_*`, `rewrite decide_*` | 10 29 28 4 13 8 |
| arithmetic: `add_n_small`, `sub_n_small` with bounds (`dwf_*`, `*_small`) | 15 14 20 0 3 0 |
| helper lemmas (`Proc_*_A`, `Sched_set_A`, `Mem_clear_slot_A`, ...) with `proc_exists` | 5 6 7 3 21 8 |
| destruct slot records, guarded `cbn` | 3 13 17 0 0 0 |
| finish: `eexists; split_and!`, `dabs_set_*`, `dtable_insert`, `dcap_abs_*`, `repr_A_set_*` | 28 37 33 9 15 9 |

Every operation proof is the same walk: open the vessel and the
specification, case on the specification's access check with the access
lemma, then step the vessel (binds, projections, lookups, arithmetic, helper
calls) while splitting on the specification's decisions, then close with the
same finish. Nothing in the walk needs the specification to be run as a
program: both sides are pure terms, compared by equality. This is the
difference from `ks_run`, which runs Barocq code under `wp` and has to
normalize words and synchronize the abstraction (`abs_sync`, `field_norm`)
at every step; here the data step has already done that.

### The tactic `fs_run`

One loop over the goal `R (vessel at ops_A) (specification)`, where `R` is
`op_A k`, `sys_op_A ob p`, or an equation; each iteration applies the first
step that makes progress, in this order:

1. **Reduce.** `cbn` on the goal only, with a blacklist instead of a
   whitelist: the vessels and specification helpers that have their own
   lemma, the abstraction functions (`dabs`, `dtable_abs`, `id_of`, ...),
   `aset_A` and large constants (`MEM_ADDR_LIMIT`). Never on the context
   (it unfolds the invariant). This replaces the explicit `cbn [...]` lists
   and the destruct-then-`cbn` of slot records.
2. **Record updates.** Rewrite projections of updates (`ka_mem (k <|
   ka_procs := t |>) = ka_mem k`, `ea_cfree (a <| ea_owner := v |>) = ea_cfree
   a`) with a database of projection-update lemmas, one per pair of fields.
   They are mechanical (generated, see "To ponder"); they keep slot records
   abstract instead of destructing them.
3. **Lookups.** Rewrite `t !! i` with a hypothesis `t !! i = Some a`;
   `<[j := x]> t !! i` with `list_lookup_insert_ne/eq` (index side condition
   by the solver); `aset_A t i v` with `aset_A_lookup`.
4. **Calls.** A helper call `F args` in the vessel with a lemma in the call
   database: an equation (`Proc_get_reg_A`, `Mon_get_pid_A`,
   `Mem_introspect_raw_A`, ...) is rewritten; an existential lemma
   (`Proc_set_reg_A`, `Sched_set_A`, `Mem_clear_slot_A`, ...) is
   instantiated at the arguments found in the goal, its preconditions are
   discharged by the solver, its equation rewritten, and its abstract facts
   (`ptable_reg_upd ... = Some T'`, `sched_abs_A s' = ...`) kept for the
   finish. This generalizes `set_regs` (`FSyscall.v`).
5. **Cases.** A `match s with ...` in the specification whose scrutinee has
   a case lemma: a lemma of the shape `match s with None => P | Some x => Q x
   end`. All access and check lemmas already have this shape (`mon_access`,
   `Mon_introspect_check_A`, `Mon_reg_get_check_A`, ...). Destruct `s`
   with the lemma, open the facts (`exists a, t !! i = Some a /\ ...`) and
   substitute the capability.
6. **Decisions.** Case on the first `decide P` of the specification; then
   rewrite every `bool_decide Q` of the vessel that the case decides
   (`bool_decide_eq_true_2/false_2` by the solver). A `bool_decide` of the
   vessel that no decision of the specification decides (guards against
   wrap-around, range checks) is cased on directly; the solver closes the
   impossible branches.
7. **Arithmetic.** Rewrite `add_n`/`sub_n`/`mod_n` to exact arithmetic when
   the solver proves the bounds.

The **solver** `fs_solve` is `done`, `eassumption`, and `lia` after
`modulus64`/`MEM_ADDR_LIMIT_Z`, on a context enriched by a **facts hook**:
when a lookup hypothesis enters the context, add what the invariant says
about the element (for tables: `dwf_*`, `*_small`, `mem_repr_A`, `tsl_slot_A`;
for processes: the lengths of `procs_wf`), once. This replaces the
explicit `pose proof (mon_small ...)` and `destruct (mem_slot ...)`.

The **finish** `fs_finish`, when the vessel side is `Some _` or `ret _`:
for `op_A`, `eexists; split_and!`, the state by `reflexivity`, the
abstraction by rewriting with the abstraction database (`dabs_set_*`,
`dtable_insert`, `dcap_abs_nonempty/empty` with the solver for the free
field, the facts kept from calls) then `reflexivity`, or `f_equal` and the
solver for index arithmetic left over (`i + af - cs` against `i + (af -
cs)`); the representation by `repr_A_set_*`, `dtable_repr_insert`,
`Forall_insert` and the solver; the control fields by `done`. For `sys_op_A`,
the same plus the unwinding of register writes into the epilogue
(`sys_ret_A`). For equations, `f_equal` and the solver.

### Generic and S3K-specific parts

- `Lib/FsTactics.v` (generic, no S3K import): the loop, reduction with a
  blacklist hook, lookups and `aset`-style writes, the decision
  synchronization, the arithmetic of `Lib/WordRel.v`, the solver with its
  facts hook, the case and call mechanisms, and the finish skeleton with hooks
  for the result relation.
- `Vessel/FsS3K.v`: the blacklist, the databases (call lemmas, case lemmas,
  abstraction and representation lemmas, projection-update lemmas), the facts
  hook, and the finish for `op_A`/`sys_op_A`.
- Databases: rewrite-only ones as `Hint Rewrite` databases (`autorewrite ...
  using fs_solve`, which handles side conditions); the call and case
  databases, which match on the head constant of a subterm and instantiate
  a lemma at its arguments, as Ltac hooks first (a `lazymatch` per entry,
  as `arm` in `Top.v`), and as an Elpi database keyed by head constant if
  the lists grow beyond ~20 entries (the call database will have about 20).

### Expectations and how to measure

- Statements stay as they are (856 spec lines). The target is the 1514 proof
  lines: most operation proofs should become `fs_run` with a hint or two
  (e.g., which record to keep abstract, a lemma that is not in a database).
  The arms in `FSyscall.v` are already short; `Top.v`'s epilogue lemmas are
  list reasoning outside the tactic's scope and stay plain.
- C11 tries it on `FMon.v` first (all four patterns occur: access, helper
  calls, two slots with arithmetic, decisions on both sides) and records
  proof LOC and time against the plain version before going on.
- The machinery (`FsTactics.v`, `FsS3K.v`, generated lemmas) counts for step
  4, against the 962 lines of the existing automation.

### Lessons from the implementation (C11)

- **Primitive projections** of the decoded records are not matched by an
  Ltac pattern `?pr (set ...)`; a pattern matches them only when the
  projection is named. So the projection rule is a hook over the 29 named
  projections (`fs_proj_at` for each), and `cbn` needs the 116 names of the
  `Ops` projections. Both lists are mechanical (generatable).
- **`set` reduces only on a constructor**, and a `set` term rebuilt with
  `constr:` resolves its `Setter` instance anew, so it does not match the
  goal syntactically: `fs_proj_at` captures the instance from the goal.
- **Rules must make progress** (`progress change`), or the loop spins on a
  rule that succeeds without changing the goal.
- **Elaboration order** of `ltac:(...)` arguments: indices must be passed
  explicitly before a side condition that mentions them.
- **One lookup per element**: a second lookup hypothesis for the same index
  gives two names for one record, and the two sides no longer meet; the
  process rule reuses an existing lookup.
- Branches on plain booleans of the specification (`proc_busy_get`) need a
  case split besides `decide`/`bool_decide`.
- The finish normalizes index arithmetic (`Nat.add_sub_assoc`,
  `Nat.sub_add_distr`) so that both sides meet without `f_equal`.

### Lessons from automating the rest (C12)

- **Facts produced by calls must be normalized like the goal** (projections,
  known `Some` values, owners), or the specification term they should rewrite
  has moved on (`id_of ob` against `Some oa`): `fs_norm_fact`.
- **Generic case splits on `match` of the specification must come last**:
  splitting on `ptable_pmp_try_clear ...` or `ptable_get ...` before the
  call that produces its value loses the connection. They stay last in
  `fs_step`, and the call rules must not be blocked by a missing bound: the
  solver instantiates universally quantified facts (`p < PROC_CNT` from the
  owner bound of a slot).
- **Abstraction lemmas must be applied in a loop**, not as one ordered
  `rewrite ?a, ?b, ...`: nested updates come in any order.
- **Never a full `cbn`** in a hook: `mem_repr_A` contains `MEM_ADDR_LIMIT`
  (the hang of C3 again). Only explicit lists.
- Specification records updated on literals (`ci <| cowner := None |>`)
  need `set` in the `cbn` list; it only fires on constructors, so the
  decoded state on variables is unaffected.
- Adding a file's operations took 5 to 10 new hook rules each (time slices:
  schedule; memory: clear slot, derive check, PMP calls, `slot_of`, option
  splits), none specific to one operation.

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
- Since the `Settable` instances are derived by RecordUpdate, `cbn [proj]`
  no longer reduces a projection of an update (`ka_mem (k <| ka_procs := t
  |>)`, `ea_cfree (a <| ea_owner := 0 |>)`): use projection lemmas
  (`ka_mem_set_procs`) or the guarded full `cbn` on the goal.
- Guarded `cbn` must exclude `MEM_ADDR_LIMIT` (`2 ^ 56` in `nat`), and must
  not run on the context, where it unfolds `kinv_A` and `mem_repr_A`:
  either one makes the proof hang.
- Word-level helpers (`Mem_pmpconf_byte_G`, `Mem_napot_decode_*_G`,
  `Mem_perm_subset_G`, `Mem_perm_valid_G`) are convertible at `ops_A` to the
  generated ones, because bit-level words are not decoded. So the permission
  lemmas of `MemAbs.v` apply unchanged (`change`, then `perm_subset_abs`);
  only the range checks, which mix numbers and words, are reproved on `nat`
  (`add_n_wrap` for the wrap-around of `base + size`).
- The arms writing result registers needed two small local tactics
  (`set_regs`: one `Proc_set_reg_A` per write, found by shape; `sys_ret_A`:
  unwind the writes into the update of the epilogue). These are plain Ltac
  over the definitions and lemmas, but they are the first automation in the
  plain proofs; C10 should take them as a starting point.
- Same assumptions needs care: `config.proc_cnt_le_65535` (used once, for
  `FProc.pid_small`) depends on the axiom `config.kernel_config`, which the
  existing proofs avoid; the bound from `PROC_CNT_def` (a word value, known to
  `lia` through `Config.v`) gives the same fact with the assumptions of
  `TopRefine`.
- The top level reuses from `TopRefine.v` only the definition `syscall_step`
  and the decoding facts of syscall numbers; the composition with the data
  step is a few lines per theorem (`option_R` of `R_K` at `Some k'`).

## To ponder: generating the boilerplate with Elpi

Much of `Vessel/` is mechanical. Which parts could an Elpi command generate,
and from what? Split by whether the generator is *Barocq-general* (works for
any Barocq program, given its generated code and a small annotation) or the
content is *S3K-specific* (tied to the specification `ExecSem`, or to the
capability-kernel domain). Line counts are `coqwc` spec + proof at chunk C2.

### Barocq-general

The input is the generated code plus a **role map**: which `u64` (and `u32`)
fields, parameters and results are numbers (`N`: indices, extents,
identifiers, lengths) and which are bit-level words (`W`). The Barocq types do
not carry it: `S3K_ShallowR.v` uses `u64` for both (279 occurrences, no
`usize`). Options: annotate by hand (per record field, per function
parameter); infer it from use, as in type inference (an index of `.[ ]` or an
operand of `<`/`+` on extents is `N`; an operand of `&`/`|`/`<<` is `W`), with
the explicit `w2N`/`n2w` conversions of the vessels as the points where the
two meet; or have Barocq distinguish them in the source (e.g., a `usize`-like
type for numbers).

Given the role map, these are mechanical:

- `Ops.v` (246): one field per primitive the program uses: getter and setter
  of each record field, `aget`/`aset`, the arithmetic, comparisons, literals
  and conversions at each role. One type parameter per record type and per
  role. The `derive.param2` calls (already Elpi).
- `Vessel.v` (938): each generated function with its primitives replaced by
  the projections of `o`; enum conversions (`Types_reg_t_to_Z`, ...) kept and
  parametricity derived. The conversions that the role map requires (`w2N o
  r`) are inserted where a `W` flows into an `N` position.
- `Conc.v` (301): `ops_C` is the primitives themselves; the `F_C : F_G ops_C =
  F` lemmas are each `reflexivity`.
- `Abs.v` (150): one decoded record per Barocq record (`N` fields become
  `nat`, `W` fields stay, nested records and lists follow); `ops_A`:
  projections and updates mechanical, the numeric operations from a fixed
  generic library per role (`Lib/WordRel.v`: `add_n`, `cmp_n`, ...), `aset_A`.
- `Data.v` (163): the decoders `*_dec` (`w2n` on `N` fields, identity on `W`,
  `fmap` on lists, recursion on nested records), the relations `R_*` as their
  graphs, the relatedness lemma of each field getter and setter (by
  `reflexivity` after `destruct`), `ops_R` from them and the fixed library
  lemmas (replacing the `op_R` dispatch tactic by named lemmas), and the data
  theorems of the entry points (`syscall_step_data`, `Sched_sched_data`) from
  the `_R` lemma of the vessel and `ops_R`.
- From `FCap.v`: the commutation lemmas of an abstraction that is defined
  field-wise (`dabs_set_*`: an update of field `f` is an update of the
  abstract field built from `f`, or invisible if no abstract field uses `f`),
  of a representation invariant that is a record of per-field predicates
  (`repr_A_set_*`), and the projection-after-update lemmas (`ka_err_set_err`,
  ...). Generic as "frame lemmas" of record-to-record maps; not tied to
  Barocq at all, so they could live in a generic `Lib` command.
- Settable instances: now derived by RecordUpdate itself.

Together this is about 1800 of the 3135 lines of `Vessel/` and `Lib/Param.v`,
`Lib/WordRel.v` (the library files are written once).

### S3K-specific

- `Dabs.v` (224): the abstraction to the specification (`dabs`, the one-based
  identifiers `id_of`, `slot_of`, `perm_abs`), the representation invariant
  `repr_A`, `kinv_A`, and `kabs_dabs`/`kinv_dec` linking them to the existing
  `kabs`/`kinv`. One idea in between: *derive* `dabs` from the existing `kabs`
  by rewriting `w2n (field x)` to the decoded field, which gives `kabs = dabs ∘
  ks_dec` by construction. This works whenever `kabs` reads `N` fields only
  through `w2n`, which the role map predicts; the generator would be
  Barocq-general, its input (`kabs`) S3K-specific.
- `DCap`, `dtable_*`, `dtable_wf_of`, `vaccess_spec`: generic for capability
  tables (owner, free, size, data) but not for Barocq programs: a library for
  the capability-kernel domain.
- The functional step (`FProc.v`, `FMon.v`, `FTsl.v`, ...): S3K-specific
  statements; the proofs are what the tactic of C10-C11 is meant to automate,
  and that tactic is Barocq-general (it steps pure programs over the decoded
  instance).

### Questions

- How much of the role map can be inferred, and is a mismatch (a field used
  as both `N` and `W`) a design smell in the Barocq source or a legitimate
  conversion?
- Should the generator be one command (`Barocq.vessel` over a list of
  functions and a role map, emitting all of the above) or a set of small
  derivations in the style of `derive` (`derive.decoded_record`,
  `derive.ops`, `derive.vessel`, ...)? The `derive` style composes with
  `param2` and keeps each piece checkable on its own.
- Could the Barocq compiler emit the vessels and `Ops` directly, since it
  knows the primitives, instead of recovering them from the shallow
  embedding?
- What would generation change in the comparison of step 4: the generated
  files would count as machinery (the generator) rather than per-program
  lines.
