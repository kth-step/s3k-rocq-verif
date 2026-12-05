#!/bin/bash
# usage: check_top.sh <repo>
# Checks that the top-level theorems of theories/Vessel/Proofs/TopRefine.v have
# the types (constr_eq) and the assumptions (Print Assumptions) of those of
# theories/Verif/TopRefine.v, against the Dune build in <repo>/_build/default.
repo=$1
cd "$repo/_build/default" || exit 1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
hdr='From S3K.Verif Require TopRefine.
From S3K.Vessel.Proofs Require TopRefine.'
rc=0
for t in syscall_refine sched_refine syscall_step_kinv sched_kinv; do
  v="S3K.Verif.TopRefine.$t"; w="S3K.Vessel.Proofs.TopRefine.$t'"
  printf '%s\nGoal True. let a := type of %s in let b := type of %s in constr_eq a b. exact I. Qed.\n' \
    "$hdr" "$v" "$w" > "$tmp/T.v"
  printf '%s\nPrint Assumptions %s.\n' "$hdr" "$v" > "$tmp/A.v"
  printf '%s\nPrint Assumptions %s.\n' "$hdr" "$w" > "$tmp/B.v"
  if ! rocq c -Q theories S3K -o "$tmp/T.vo" "$tmp/T.v" > /dev/null 2>&1; then
    echo "$t: types differ"; rc=1; continue
  fi
  rocq c -Q theories S3K -o "$tmp/A.vo" "$tmp/A.v" > "$tmp/a" 2>&1
  rocq c -Q theories S3K -o "$tmp/B.vo" "$tmp/B.v" > "$tmp/b" 2>&1
  if diff -q "$tmp/a" "$tmp/b" > /dev/null; then
    echo "$t: same type, same assumptions"
  else
    echo "$t: assumptions differ"; rc=1
  fi
done
exit $rc
