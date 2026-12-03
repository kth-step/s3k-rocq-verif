# TODO

Open questions and clean-ups for `theories/Verif`. See `VERIFICATION.md` for
how the proofs and the automation work today.

## Design questions

- [ ] **Why is `abs_step` separate from `ks_finish`?** Most operations end in
  `ks_run; abs_step; ks_finish`. Decide whether `abs_step` should be part of
  `ks_finish`, or say why the two must stay apart.
- [ ] **Is `sched_refine` too complicated?** It reads the schedule frame and
  splits on its process by hand before `ks_run` (`TopRefine.v`). Find out why
  it can't be a plain run, and simplify it.
- [ ] **Long postconditions.** Many specifications state plain code as their
  postcondition. Check whether each one is justified.
- [ ] **Should `Lib` decide the normal form?** `wp_norm_hyp` and the `wp_norm`
  rewrite database fix the normal form inside `Verif/Lib`. Decide whether that
  belongs there or should be supplied by the project.

## Elpi

- [ ] **Which Elpi uses are worth it?** Generating definitions with Elpi
  (`Barocq.abs`, `Barocq.words`) is clearly justified. Review whether the
  rewriting (`barocq_simpl` with tags) and record normalization
  (`barocq_simpl "records"`) need Elpi or could be plain Ltac or `simpl`
  strategies.
- [ ] **Trim `Gen.v`.** Reduce the number of tags and commands. Check each tag
  (`"abs"`, `"cond"`, `"values"`, `"pure"`, generated per-function tags) and
  command for a use that justifies it.
- [ ] **Trim the hooks of `WpTactics.v`.** Remove the hooks that no file
  overrides, or that have only one sensible setting.

## Naming

- [ ] **`*_abs` lemmas.** Some involve an abstraction function and some don't.
  Find a naming scheme that tells the two apart.
- [ ] **`wp_norm`.** Rename the rewrite database and `wp_norm_hyp` to say
  what the normal form is.
- [ ] **`abs_*` tactics.** `KernelTactics.v` and `CapTactics.v` both define many
  tactics named `abs_*`. Regroup them and rename them by role.

## Clean-ups

- [ ] **Clean up `CapTactics.v`.** Move the tactics that are not about
  capabilities to where they belong. For example, `abs_decide` is generic and
  could go to `Lib/AbsTactics.v`.

## Even later

- [ ] **`u32` everywhere.** Migrate to `u32` everywhere.
