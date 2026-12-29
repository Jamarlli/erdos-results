#!/bin/bash
# run_indep.sh COUNT N K MODE TAG BUDGET -- up to COUNT resumable chunks of indep2 (one process at a
# time, each under nice -n 19 timeout 900).  State in data/indep/TAG.state (DONE when finished),
# stdout appended to data/indep/TAG.txt, stderr to data/indep/TAG.err.
set -u
COUNT=$1; N=$2; K=$3; MODE=$4; TAG=$5; BUDGET=${6:-800}
DIR=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$DIR/data/indep"
STATE=$DIR/data/indep/$TAG.state; OUT=$DIR/data/indep/$TAG.txt; ERR=$DIR/data/indep/$TAG.err
for i in $(seq 1 "$COUNT"); do
  state=""; [ -f "$STATE" ] && state=$(cat "$STATE")
  if [ "$state" = "DONE" ]; then echo "already DONE"; exit 0; fi
  echo "### chunk start $(date -Is) resume='$state'" >> "$OUT"
  res=$(QUIET=0 BUDGET=$BUDGET RESUME="$state" nice -n 19 timeout 900 "$DIR/code/indep2" "$N" "$K" "$MODE" 2>>"$ERR")
  rc=$?
  echo "$res" >> "$OUT"
  echo "### chunk end $(date -Is) rc=$rc" >> "$OUT"
  if [ $rc -ne 0 ]; then echo "chunk failed rc=$rc (state unchanged)"; exit 1; fi
  if echo "$res" | grep -q '^RESUME '; then
    echo "$res" | grep '^RESUME ' | awk '{print $2}' > "$STATE"
  else
    echo DONE > "$STATE"
  fi
  echo "chunk $i: $(echo "$res" | grep -v '^LEAF' | tail -1) leaves=$(echo "$res" | grep -c '^LEAF') state=$(cat "$STATE")"
  if [ "$(cat "$STATE")" = "DONE" ]; then exit 0; fi
done
