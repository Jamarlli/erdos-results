#!/bin/bash
# run_rsearch.sh COUNT N K MODE TAG [BUDGET] -- resumable chunks of rsearch, one at a time, each
# under nice -n 19 timeout 900.  State in data/referee/TAG.state, output appended to TAG.txt.
set -u
COUNT=$1; N=$2; K=$3; MODE=$4; TAG=$5; BUDGET=${6:-780}
H=$(cd "$(dirname "$0")" && pwd); D=$H/../../data/referee
STATE=$D/$TAG.state; OUT=$D/$TAG.txt
for i in $(seq 1 "$COUNT"); do
  s=""; [ -f "$STATE" ] && s=$(cat "$STATE")
  [ "$s" = "DONE" ] && { echo DONE; exit 0; }
  echo "### chunk start $(date -Is) resume='$s'" >> "$OUT"
  res=$(QUIET=1 BUDGET=$BUDGET RESUME="$s" nice -n 19 timeout 900 "$H/rsearch" "$N" "$K" "$MODE" 2>&1)
  rc=$?
  echo "$res" >> "$OUT"; echo "### chunk end $(date -Is) rc=$rc" >> "$OUT"
  [ $rc -ne 0 ] && { echo "chunk failed rc=$rc"; exit 1; }
  if echo "$res" | grep -q '^RESUME '; then echo "$res" | grep '^RESUME ' | awk '{print $2}' > "$STATE"; else echo DONE > "$STATE"; fi
  echo "chunk $i: $(echo "$res" | tail -1) state=$(cat "$STATE")"
done
