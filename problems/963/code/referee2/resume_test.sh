#!/bin/bash
# resume_test.sh N K MODE -- run xsearch in tiny chunks (BUDGET=1e-6: stop at every 64th node)
# and compare the sorted leaf lines with an unchunked run.
H=$(cd "$(dirname "$0")" && pwd)
N=$1; K=$2; M=$3
full=$(nice -n 19 timeout 900 "$H/xsearch" $N $K $M | grep '^LEAF' | sort)
s=""; acc=""; chunks=0
while true; do
  out=$(BUDGET=0.000001 RESUME="$s" nice -n 19 timeout 900 "$H/xsearch" $N $K $M)
  acc="$acc"$'\n'"$(echo "$out" | grep '^LEAF')"
  chunks=$((chunks+1))
  if echo "$out" | grep -q '^RESUME'; then s=$(echo "$out" | grep '^RESUME' | awk '{print $2}'); else break; fi
done
acc=$(echo "$acc" | grep '^LEAF' | sort)
if [ "$acc" == "$full" ]; then echo "$N $K $M: chunks=$chunks chunked == unchunked ($(echo "$full" | grep -c LEAF) leaves)"; else echo "$N $K $M: MISMATCH chunks=$chunks"; fi
