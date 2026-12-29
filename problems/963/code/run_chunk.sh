#!/bin/bash
# run_chunk.sh N K MODE TAG BUDGET -- one resumable chunk of ordsearch2 (REV=1 EARLY=1 ODDCHECK=1).
# State (RESUME path) in data/TAG.state; stdout appended to data/TAG.txt, stderr to data/TAG.err.
# Prints the chunk's last lines.  When the search is complete the state file contains DONE.
set -u
N=$1; K=$2; MODE=$3; TAG=$4; BUDGET=${5:-850}
DIR=$(cd "$(dirname "$0")/.." && pwd)
STATE=$DIR/data/$TAG.state
OUT=$DIR/data/$TAG.txt
ERR=$DIR/data/$TAG.err
state=""
[ -f "$STATE" ] && state=$(cat "$STATE")
if [ "$state" = "DONE" ]; then echo "already DONE"; exit 0; fi
echo "### chunk start $(date -Is) resume='$state'" >> "$OUT"
res=$(REV=1 EARLY=1 ODDCHECK=1 BUDGET=$BUDGET RESUME="$state" nice -n 19 timeout 900 "$DIR/code/ordsearch2" "$N" "$K" "$MODE" 2>>"$ERR")
rc=$?
echo "$res" >> "$OUT"
echo "### chunk end $(date -Is) rc=$rc" >> "$OUT"
if [ $rc -ne 0 ]; then echo "chunk failed rc=$rc (state unchanged)"; exit 1; fi
if echo "$res" | grep -q '^RESUME '; then
  echo "$res" | grep '^RESUME ' | awk '{print $2}' > "$STATE"
else
  echo DONE > "$STATE"
fi
echo "$res" | grep -v '^LEAF' | tail -3
echo "leaves in this chunk: $(echo "$res" | grep -c '^LEAF')"
echo "state: $(cat "$STATE")"
