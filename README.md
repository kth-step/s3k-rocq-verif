# Specification and verification of S3K using Rocq

[![Docker CI](https://github.com/kth-step/s3k-rocq-verif/actions/workflows/docker-action.yml/badge.svg)](https://github.com/kth-step/s3k-rocq-verif/actions/workflows/docker-action.yml)

[S3K](https://github.com/kth-step/s3k) is an experimental bare-metal capability-based separation kernel for RISC-V.
This repository is about specification and verification of S3K using the [Rocq Prover](https://rocq-prover.org).
In particular, we take as specification the [HOL4 formalization](https://github.com/kth-step/s3k-verif) of the S3K executable
semantics ported to Rocq, and verify that an implementation of S3K in the [Barocq](https://github.com/cchavano/barocq)
programming language is a refinement of this specification.

## Project Structure

### Specification (`theories/ExecSem`)

The executable semantics is ported manually from the [s3k-verif](https://github.com/kth-step/s3k-verif) project
in HOL4, targeting mainly the definitions found in [`src/semantics/execScript.sml`](https://github.com/kth-step/s3k-verif/blob/main/src/semantics/execScript.sml).
We keep the translation as close as possible and depend mainly on the [Std++ library](https://gitlab.mpi-sws.org/iris/stdpp)
(with some machine integer definitions from CompCert and Barocq's Rocq library).

### Lem reference specification (`theories/Lem`)

The s3k-verif repository also has a specification of the executable semantics
in [Lem](https://github.com/rems-project/lem) (`lem/` there), exported to both
HOL4 and Rocq. It serves as a common reference point: s3k-verif proves the
HOL4 export equivalent to the HOL4 semantics, and `theories/Lem/Proofs` proves
the Rocq export equivalent to `theories/ExecSem`. The layout mirrors the HOL4
side (`src/lem/{lib,semantics,proofs}` in s3k-verif). One `Make` file in
`theories/Lem` builds all three directories.

- `theories/Lem/Lib` (`S3K.Lem.Lib`): the subset of Lem's Coq library that
  the export uses, patched for Rocq 9 (see `lem/lib/README.md` in
  s3k-verif). This includes a fix to Lem's `nat_lteb`, which upstream
  computes `m + 1 < n`. The `lem_*.v` files are generated with
  `make lemlib` in s3k-verif and copied from its `coq/Lem/Lib/`.
- `theories/Lem/Semantics` (`S3K.Lem.Semantics`): the generated Coq files,
  and the hand-written binding of the abstract word operations to CompCert's
  `Integers` (`s3k_word_target.v`). Do not edit the generated files;
  regenerate them with `make coq` in s3k-verif and copy them from its
  `coq/Lem/Semantics/`.
- `theories/Lem/Proofs` (`S3K.Lem.Proofs`): conversions from ExecSem values
  to Lem.Semantics values,
  which are bijections (`kernel_L_inj`, `kernel_L_surj`), and the proof that
  every executable operation commutes with them. The main result is
  `exec_syscall_handler_L`; `exec_sched_L` covers the scheduler.

### Implementation (`src/` and `theories/Barocq`)

The implementation of the S3K kernel in Barocq is found in `src/`. We use Barocq as the
implementation language because it has a simple, functional formal semantics,
can be compiled to CompCert C and is equipped with a shallow embedding generator. Note
that this implementation on its own is not executable, since it depends on
additional C sources that are currently not included in this repository.

The target of our verification is the Barocq program's shallow embedding inside Rocq (`theories/Barocq/S3K_ShallowR.v`),
automatically generated from source code by the Barocq compiler.
The shallow embedding depends on Barocq's Rocq library (opam package `rocq-barocq-lib`).

### Verification (`theories/Verif`)

The verification work is structured as follows:
```txt
 Verif
 ├── Lib/                # Generic: for any Barocq program, no S3K
 │   ├── Word.v          # Machine words: values as naturals, comparisons, arithmetic
 │   ├── WordZify.v      # Zify instances for machine words, so that lia solves word goals (word_lia)
 │   ├── Wp.v            # Weakest preconditions for Barocq shallow embeddings
 │   ├── WpTactics.v     # Symbolic execution of Barocq code (wp_run)
 │   ├── Gen.v           # Elpi generators for Barocq boilerplate lemmas
 │   ├── Abs.v           # Data-refinement combinators
 │   └── AbsTactics.v    # Tactics for the abstract side of a refinement
 ├── Bits.v              # Bit fields of machine words (flags, bytes)
 ├── S3KGen.v            # Generated lemmas about the S3K shallow embedding
 ├── Config.v            # Link of the specification's configuration to the implementation's
 ├── CapAbs.v            # Abstraction of capability tables
 ├── CapTactics.v        # Tactics for capability tables, generic over kinds
 ├── MonAbs.v            # Abstraction of monitor capabilities
 ├── TslAbs.v            # Abstraction of time slice capabilities
 ├── MemAbs.v            # Abstraction of memory capabilities
 ├── ProcAbs.v           # Abstraction of process control blocks
 ├── SchedAbs.v          # Abstraction of the schedule
 ├── KernelAbs.v         # Abstraction of the kernel state (kabs)
 ├── KernelInv.v         # Invariant of the kernel state (kinv) and its consequences
 ├── KernelTactics.v     # S3K side conditions, final kernel states, ks_run (both sides)
 ├── CapSpec.v           # Specifications of capability helpers, for any kind; cap_op_spec
 ├── MonSpec.v           # Specifications of the monitor helpers and operations
 ├── ProcSpec.v          # Specifications of the process helpers
 ├── SchedSpec.v         # Specifications of the scheduler helpers
 ├── TslSpec.v           # Specifications of the time slice helpers and operations
 ├── MemSpec.v           # Specifications of the memory helpers and operations
 ├── SyscallSpec.v       # Specifications of the syscall wrappers (sys_op_spec)
 └── TopRefine.v         # Top-level refinement theorems (syscall handler, scheduler)
```

The proof strategy is to show, with a weakest-precondition calculus for the
shallow embedding, that each Barocq operation succeeds and that the abstraction
of its result is the result of the corresponding operation of the executable
semantics, under the invariant of the kernel state (`cap_op_spec`, in `CapSpec.v`).
The top-level theorems in `TopRefine.v` state that the Barocq system call handler
refines `exec_syscall_handler` (`syscall_refine`) and that the Barocq scheduler
refines `exec_sched` (`sched_refine`), and that both preserve the invariant
(`syscall_step_kinv`, `sched_kinv`). The system call theorem excludes the
virtual register extensions (system call numbers 24 to 27). The proof strategy and
the automation are described in [`VERIFICATION.md`](VERIFICATION.md).

## Build

Requirements:
- [The Rocq Prover](https://rocq-prover.org), version 9.0, 9.1, or 9.2
- [Rocq Stdlib](https://github.com/rocq-prover/stdlib)
- [Std++ library](https://gitlab.mpi-sws.org/iris/stdpp), version 1.13.0 or later
- [Record Update](https://github.com/tchajed/coq-record-update), version 0.3.6
- [compcert-brc](https://github.com/cchavano/CompCert-Brc/tree/barocq-v0.7), tag `barocq-v0.7` (and its dependencies)
- [Rocq-Elpi](https://github.com/LPCIC/coq-elpi), version 3.5.1 or later
- [VST Zlist](https://github.com/PrincetonUniversity/VST), version 2.13
- [Barocq's Rocq Library](https://github.com/cchavano/barocq/tree/v0.7.1), tag `v0.7.1`, package `rocq-barocq-lib`

The `.opam` files in the repository root are the authoritative specification of dependencies and versions.
The project is split into four opam packages: `rocq-s3k-exec-sem` (`theories/ExecSem`),
`rocq-s3k-barocq` (`theories/Barocq`), `rocq-s3k-verif` (`theories/Verif`), and
`rocq-s3k-lem` (`theories/Lem`), which depends on `rocq-s3k-exec-sem`.

To build the project manually when all dependencies are installed:
```shell
dune build
```

The [opam](https://opam.ocaml.org) package manager can also be used to install the project and all dependencies,
assuming the Rocq opam repository has been added:
```shell
opam repo add rocq-released https://rocq-prover.org/opam/released
```

To build and install all four packages and their dependencies via opam,
run the following command in the root of the repository:
```shell
opam pin add -y -k path .
```
