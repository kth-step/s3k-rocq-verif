#!/bin/bash
# usage: time_files.sh <repo> <outfile> <runs> <files relative to theories/...>
repo=$1; out=$2; runs=$3; shift 3
cd "$repo/_build/default" || exit 1
tmp=$(mktemp -d)
echo "file,run,user_s,sys_s,wall_s" > "$out"
for f in "$@"; do
  for r in $(seq 1 $runs); do
    /usr/bin/time -f "%U,%S,%e" -o "$tmp/t" rocq c -Q theories S3K -no-glob -o "$tmp/$(basename "$f" .v).vo" "theories/$f" > /dev/null 2>&1 || echo "FAIL $f" >&2
    echo "$f,$r,$(cat $tmp/t)" >> "$out"
  done
done
rm -rf "$tmp"
