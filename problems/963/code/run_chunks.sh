#!/bin/bash
# run_chunks.sh COUNT N K MODE TAG BUDGET -- run up to COUNT resumable chunks in sequence
# (one process at a time; every chunk runs under nice -n 19 timeout 900 inside run_chunk.sh).
COUNT=$1; shift
DIR=$(cd "$(dirname "$0")" && pwd)
for i in $(seq 1 "$COUNT"); do
  out=$("$DIR/run_chunk.sh" "$@")
  echo "chunk $i: $out" | tr '\n' ' '; echo
  if echo "$out" | grep -q "already DONE\|state: DONE"; then break; fi
  if echo "$out" | grep -q "chunk failed"; then break; fi
done
