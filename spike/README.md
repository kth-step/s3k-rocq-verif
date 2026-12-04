# Spikes: CoqEAL-style refinement

Experiments with separating data refinement from functional refinement, in the
style of CoqEAL: a generic version of a Barocq function (the "vessel") is
instantiated at the Barocq types, where it is convertible to the generated code,
and at abstract types. Elpi's `derive.param2` then proves the data refinement
between the two instances, and a functional step relates the abstract instance
to ExecSem.

| File | Proves | Abstract slot |
|---|---|---|
| `MonDeleteVessel.v` | `mon_delete_spec'`, same type as `MonSpec.mon_delete_spec` | ExecSem's `option (cap_t mon_t)` |
| `MonRevokeVessel.v` | `mon_revoke_spec'`, same type as `MonSpec.mon_revoke_spec` | decoded record `slot_A`; emptiness is handled in the functional step |

The files are not part of the Dune build or the `Make` lists. Compile them from
the repository root after `dune build`:

```sh
rocq c -Q _build/default/theories S3K spike/MonDeleteVessel.v
rocq c -Q _build/default/theories S3K spike/MonRevokeVessel.v
```
