# TODO

Open questions and clean-ups for `theories/Verif`. See `VERIFICATION.md` for
how the proofs and the automation work today.

## Design questions

- [x] **Why is `abs_step` separate from `ks_finish`?** Most operations end in
  `ks_run; abs_step; ks_finish`. Decide whether `abs_step` should be part of
  `ks_finish`, or say why the two must stay apart.
  *Resolved:* `ks_finish` starts with `abs_step`. What proofs put between the
  two (the `"cond"` decoding, `Nat.add_sub_assoc` for derive, a second
  `abs_decide`) is now in `abs_step`, so operations are `ks_run; ks_finish`.
- [x] **Is `sched_refine` too complicated?** It reads the schedule frame and
  splits on its process by hand before `ks_run` (`TopRefine.v`). Find out why
  it can't be a plain run, and simplify it.
  *Resolved:* the split was needed because the specification matches on
  `id_abs` of the frame's process while the code tests its word (next item),
  because the process bound came only from `kinv`, and because `Lib` lacked
  the modulo of the slot index (`ZifyNat`, `w2n_modu` in `wp_norm`). All three
  are fixed: it is now `ks_run; sched_finish`.
- [x] **How should the abstract side follow the code's branches?** The code
  tests an encoding and the specification matches on its abstraction: `pid = 0`
  against `match id_abs pid`, `cfree = 0` against `match cap_abs v`. Nothing in
  a run links the two. Today each case is handled differently: `"cond"` lemmas
  (`cap_abs_empty`, `cap_abs_nonempty`) and `abs_ids` at the end, in
  `abs_norm`, or a hand split before the run (`sched_refine`). Design one
  mechanism: generic part in `Lib/AbsTactics.v` (`abs_rw`, `abs_ids`, the sync
  step of `ks_run`), lemmas supplied by the project.
  *Resolved:* at the end of a run, `abs_step` decodes the abstractions the
  specification branches on where the context decides them, until the goal no
  longer changes: identifiers by `abs_id_cases` (`Lib/AbsTactics.v`), others by
  the project's `"cond"` lemmas. `sched_refine` is now a plain run, with
  `sched_procs` (the process of an entry is bounded) as a lookup fact. Branches
  the code does not take at all (introspection of an empty slot) still need a
  hand split.
- [x] **Long postconditions.** Many specifications state plain code as their
  postcondition. Check whether each one is justified.
  *Resolved:* the helpers stated on the abstraction (`Proc_*`, `Sched_set`,
  `Mem_clear_slot`, `cap_read_post`) are in the shape the run needs.
  `Proc_get_state`/`Proc_set_state` are concrete, but only the glue model
  `proc_release` uses them. The check of introspection was stated four times;
  it is now one notation, `cap_introspect_post`. The packing specifications
  (`*_introspect_raw*`, `_base`, `_size`) restate the specification's packing,
  which it writes inline: the specification branches on whether slot `j` is
  empty and the code does not, which no decoding can take (see the question
  above).
- [x] **Should `Lib` decide the normal form?** `wp_norm_hyp` and the `wp_norm`
  rewrite database fix the normal form inside `Verif/Lib`. Decide whether that
  belongs there or should be supplied by the project.
  *Resolved:* it stays in `Lib`. All its rules are about Barocq's words; the
  project extends it through the tag `"pure"`, `wp_hyp_hook` and word rules in
  `wp_norm` (documented in `WpTactics.v`).

## Elpi

- [ ] **Which Elpi uses are worth it?** Generating definitions with Elpi
  (`Barocq.abs`, `Barocq.words`) is clearly justified. Review whether the
  rewriting (`barocq_simpl` with tags) and record normalization
  (`barocq_simpl "records"`) need Elpi or could be plain Ltac or `simpl`
  strategies.
  *Deferred.* Analysis: the generators and the `spec`/`lookup` databases need
  Elpi. `"abs"` and `"values"` have no premises and could be `Hint Rewrite`
  databases with `autorewrite`, if speed allows (Elpi indexes by head
  constant). `"cond"` and `"pure"` need `erewrite` for variables fixed only by
  premises (e.g. `sched_get_lookup`). `"records"` avoids unfolding
  `RecordSet.set` outside projections, which `cbn` would not.
- [ ] **Trim `Gen.v`.** Reduce the number of tags and commands. Check each tag
  (`"abs"`, `"cond"`, `"values"`, `"pure"`, generated per-function tags) and
  command for a use that justifies it.
  *Done so far:* dead code removed (`barocq.mentions`, per-function tags, the
  untagged and plain `in H` forms of `barocq_simpl`); `Barocq.pure` dropped
  for `Barocq.rewrite "pure"`. Left: merging `"values"` into `"abs"`, with the
  experiment above.
- [ ] **Trim the hooks of `WpTactics.v`.** Remove the hooks that no file
  overrides, or that have only one sensible setting.
  *Deferred.* Analysis: `wp_bound_hook`, `wp_pre_hook`, `wp_hyp_hook` are the
  project's extension points. `wp_hook` and `wp_lookup_hook` are set only by
  `Gen.v` and would go if `wp_step`/`wp_run` moved to a file after `Gen.v`.
  `wp_pure_hyp_hook`/`wp_pure_goal_hook` break a real cycle ("pure" rewriting
  proves premises with `wp_pre`, which normalizes with "pure"); they could
  become one hook.

## Naming

- [x] **`*_abs` lemmas.** Some involve an abstraction function and some don't.
  Find a naming scheme that tells the two apart.
  *Resolved:* the meanings of program functions are `<function>_pure`. A name
  starting with an abstraction function is about it. `<spec function>_abs`
  (`cap_get_abs`, `ptable_get_abs`) keeps its name for now, although it can be
  read as the first kind. The rule is in `VERIFICATION.md`.
- [x] **`abs_*` tactics.** `KernelTactics.v` and `CapTactics.v` both define many
  tactics named `abs_*`. Regroup them and rename them by role.
  *Resolved:* `abs_*` is generic (`Lib/AbsTactics.v`); the phases of a
  refinement are `ks_run`, `ks_sync`, `ks_settle`, `ks_finish`; tactics on S3K
  data are named after it (`kabs_norm`, `cap_fields`).

## Clean-ups

- [x] **Clean up `CapTactics.v`.** Move the tactics that are not about
  capabilities to where they belong. For example, `abs_decide` is generic and
  could go to `Lib/AbsTactics.v`.
  *Resolved:* `abs_decide` is in `Lib/AbsTactics.v`; `lookup_sync`,
  `split_hyp`, `word_nonzero` in `Lib/WpTactics.v`; the end-of-run step is
  `ks_settle` in `KernelTactics.v`.

## Even later

- [ ] **`u32` everywhere.** Migrate to `u32` everywhere.
