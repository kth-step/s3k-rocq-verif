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

## Progress

- [x] Baseline measurements
- [x] `Lib/Param.v`, `Lib/WordRel.v`
- [x] `Vessel/Ops.v` (116 operations), `Vessel/Vessel.v` (87 vessels with
  parametricity), `Vessel/Conc.v` (`ops_C`, 87 conversion checks)
- [x] Abstract instance (`Vessel/Abs.v`) and data step (`Vessel/Data.v`):
  `ops_R` relates all 116 operations; `syscall_step_data`, `Sched_sched_data`
  relate the entry points by parametricity
- [x] `Vessel/Dabs.v`: `dabs`, `kabs_dabs`, `repr_A`, `kinv_dec`; decoded
  capability tables generically (`DCap`, `dtable_wf_of`)
- [x] `Vessel/FProc.v`: process helpers (state, flags, acquire, suspend, release,
  registers, PMP entries)
- [x] `Vessel/FCap.v`: `op_A`, access check generically (`vaccess_spec`), updates
- [ ] Functional step: capability kinds. Done: monitor delete, transfer,
  derive, revoke (`Vessel/FMon.v`). Next: monitor suspend, reg_set, get_pid,
  introspection; then `Tsl`, `Mem` the same way
- [ ] Functional step: processes, scheduler
- [ ] Functional step: syscall arms, dispatch, top level
- [ ] Steps 2-4

## Observations so far

- The data step costs no per-function proof: 116 one-line relatedness goals
  closed by one tactic (`Data.op_R`), and parametricity for all 87 vessels.
- Vessels convert to the generated code by `reflexivity` without exception.
- Plain functional proofs need care with record updates of section variables
  (`<| ... |>` reduces only on constructors: destruct the slot, or use
  projection lemmas such as `ka_err_set_err`), and with `cbn` reducing
  `decide` on both sides at once (`rewrite ?decide_True`).
