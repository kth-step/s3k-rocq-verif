# AGENTS.md

Rocq specification and verification of the S3K separation kernel. See `README.md` for background.

## Layout

- `theories/ExecSem/` — specification: executable semantics of S3K (package `rocq-s3k-exec-sem`, logical path `S3K.ExecSem`).
- `theories/Barocq/` — shallow embedding in Rocq of the Barocq implementation (package `rocq-s3k-barocq`, logical path `S3K.Barocq`).
- `theories/Verif/` — refinement proofs of the shallow embedding against the specification (package `rocq-s3k-verif`, logical path `S3K.Verif`).
- `theories/Lem/` — Rocq export of the Lem specification of the executable semantics in s3k-verif, and its equivalence proof against `S3K.ExecSem` (package `rocq-s3k-lem`, logical path `S3K.Lem`). Subdirectories `Lib` (Lem's Coq library, patched), `Semantics` (generated in s3k-verif, except `s3k_word_target.v`; do not edit by hand) and `Proofs`, with one `Make` file in `theories/Lem`.
- `theories/Verif/Lib/` — the generic part: weakest preconditions, symbolic execution, generators and data-refinement combinators for any Barocq program (logical path `S3K.Verif.Lib`).
- `src/` — Barocq sources (`.brc`) of the implementation.

## Dependency rules

The opam packages encode which project parts may depend on which. Keep it that way:

- `ExecSem` and `Barocq` must not depend on each other, on `Verif` or on `Lem`.
- `Verif` may depend on both `ExecSem` and `Barocq`.
<<<<<<< HEAD
- `Lem` may depend on `ExecSem` only.
=======
- `Verif/Lib` must not depend on `ExecSem`, `Barocq`, or the rest of `Verif`. A file that mentions S3K (its specification or its implementation) belongs outside `Lib`.
>>>>>>> 204dada (Verif: reorganize files by role, generic part in Lib)

`theories/Barocq/S3K_ShallowR.v` is generated from `src/` by the Barocq compiler. Do not edit it by hand.

## Conventions

- When Std++ and Rocq's Stdlib both provide a definition, lemma or notation for the same thing, use the Std++ one. Std++ redefines things from Stdlib only deliberately, so its version is the intended one.

## Dependencies

- The `*.opam` files are the authoritative list of dependencies (with versions and `pin-depends`).
- Assume a dedicated opam switch with these dependencies already installed. Do not install, upgrade or pin packages unless asked.
- Of the two packages in the Barocq repository, only `rocq-barocq-lib` is needed to build. `rocq-barocq` (the compiler) is needed only to regenerate `S3K_ShallowR.v`.
- `rocq-barocq` installs only if the build directory of `compcert-brc` is still around. If its install fails for that reason, rebuild `compcert-brc` keeping its build directory, then retry:
  ```
  opam reinstall --keep-build-dir compcert-brc
  opam install rocq-barocq
  ```

## Builds

| Build | Command | Purpose |
|---|---|---|
<<<<<<< HEAD
| Dune | `dune build` | Recommended for agents. Hash-based caching, better job scheduling. Local use only. |
| Root make | `make` | Local development, file list from `_RocqProject`. |
| Per-package make | `make -C theories/<ExecSem\|Barocq\|Verif\|Lem>` | What the opam packages (and CI) use, file list from each directory's `Make`. `Lem` uses the installed `rocq-s3k-exec-sem`. |

Notes:

- Use `dune build` for the edit-check loop unless the user prefers or has set up an interactive checker (e.g. a Rocq MCP server or coq-lsp). In that case use root make, see below.
- Interactive checkers resolve `S3K` through `_RocqProject` (`-Q theories S3K`), so they need the `.vo` files next to the sources. Dune puts them in `_build/` instead, where the checkers do not find them. Build with root make before starting an interactive session; to build one file and its dependencies, use `make theories/<Dir>/<File>.vo`.
- Dune and root make cannot share a working tree: while root make's outputs are in `theories/`, `dune build` fails with `Multiple rules generated ... file present in source tree`. Run `make clean` before switching back to dune.
- With the Rocq MCP server, set `ROCQ_DUNE_BUILD=0` in its environment so that `rocq_compile_file` compiles in place, like root make, instead of calling `dune build`.
- Dune and root make build everything as a single theory `S3K`, so they do **not** enforce the dependency rules above. CI enforces them through the per-package builds, so there is no need to run `make -C theories/...` locally. Instead, do the static checks below before opening a pull request.
- File lists are maintained by hand in two places: `_RocqProject` and each package's `Make` (`theories/<ExecSem|Barocq|Verif|Lem>/Make`). When adding, removing or renaming a `.v` file, update both.
=======
| Dune | `dune build` | Local development. Hash-based caching, better job scheduling. Local use only. |
| Per-package make | `make -C theories/<ExecSem\|Barocq\|Verif>` | What the opam packages (and CI) use, file list from each directory's `Make`. |

Notes:

- Use `dune build` for the edit-check loop unless the user prefers or has set up an interactive checker (e.g. a Rocq MCP server or coq-lsp).
- Dune builds everything as a single theory `S3K`, so it does **not** enforce the dependency rules above. CI enforces them through the per-package builds, so there is no need to run `make -C theories/...` locally. Instead, do the static checks below before opening a pull request.
- The per-package file lists are maintained by hand in each subdirectory's `Make`. When adding, removing or renaming a `.v` file, update it.
>>>>>>> 750b6f6 (Remove _RocqProject and the root Makefile)
- Dune builds every `.v` file under `theories/`. To leave a file out of the Dune build, add an explicit exclusion in `theories/dune`.
- When adding a dependency, update the relevant `*.opam` file(s) and the `(theories ...)` field in `theories/dune`.

## Before opening a pull request

Run these static checks so that CI doesn't fail on something cheap to catch. Each one should print nothing.

```sh
# Dependency rules: ExecSem and Barocq must not import other project parts,
# Lem only ExecSem
grep -nE 'S3K\.(Verif|Barocq|Lem)' theories/ExecSem/*.v
grep -nE 'S3K\.(Verif|ExecSem|Lem)' theories/Barocq/*.v
grep -nE 'S3K\.(Verif|Barocq)' theories/Lem/*/*.v
# and Verif/Lib imports only Verif/Lib
grep -nE 'S3K\.(Verif|Barocq)' theories/ExecSem/*.v
grep -nE 'S3K\.(Verif|ExecSem)' theories/Barocq/*.v
grep -nE 'S3K\.(ExecSem|Barocq)|S3K\.Verif Require' theories/Verif/Lib/*.v

# File lists: each Make must match the .v files on disk
for d in ExecSem Barocq Verif; do
  diff <(cd theories/$d && find . -name '*.v' | sed 's|^\./||' | sort) <(grep '\.v$' theories/$d/Make | sort)
done
diff <(cd theories/Lem && ls */*.v | sort) <(grep '\.v$' theories/Lem/Make | sort)
diff <(ls theories/*/*.v theories/Lem/*/*.v | sort) <(grep '\.v$' _RocqProject | sort)
diff <(find theories -name '*.v' | sort) <(grep '\.v$' _RocqProject | sort)
```

Also check that any new external library (a new `From <lib> Require`) is listed in the `depends` of the `*.opam` file for the package that uses it.
