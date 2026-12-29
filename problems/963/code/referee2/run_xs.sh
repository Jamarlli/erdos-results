#!/bin/bash
# run_xs.sh N K MODE TAG [BUDGET] -- resumable chunks of xsearch, one at a time, each under
# nice -n 19 timeout 900.  State in data/referee2/TAG.state, output appended to TAG.txt.
set -u
N=$1; K=$2; MODE=$3; TAG=$4; BUDGET=${5:-700}
H=$(cd "$(dirname "$0")" && pwd); D=$H/../../data/referee2
STATE=$D/$TAG.state; OUT=$D/$TAG.txt
while true; do
  s=""; [ -f "$STATE" ] && s=$(cat "$STATE")
  [ "$s" = "DONE" ] && { echo DONE; exit 0; }
  echo "### chunk start $(date -Is) resume='$s'" >> "$OUT"
  res=$(QUIET=1 BUDGET=$BUDGET RESUME="$s" nice -n 19 timeout 900 "$H/xsearch" "$N" "$K" "$MODE" 2>&1)
  rc=$?
  echo "$res" >> "$OUT"; echo "### chunk end $(date -Is) rc=$rc" >> "$OUT"
  [ $rc -ne 0 ] && { echo "chunk failed rc=$rc"; exit 1; }
  if echo "$res" | grep -q '^RESUME '; then echo "$res" | grep '^RESUME ' | awk '{print $2}' > "$STATE"; else echo DONE > "$STATE"; fi
  echo "chunk: $(echo "$res" | tail -1) state=$(cat "$STATE")"
done
