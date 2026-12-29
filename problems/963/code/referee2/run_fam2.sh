#!/bin/bash
# run fam2.py on the 13 families, two per process (each under nice 19, timeout 900)
H=$(cd "$(dirname "$0")" && pwd); OUT=$H/../../data/referee2/fam2_fams.txt
: > $OUT
for a in "0 1" "2 3" "4 5" "6 7" "8 9" "10 11" "12"; do
  sel=""; for i in $a; do sel="$sel fam=$i"; done
  nice -n 19 timeout 900 ~/datos-descargables/math-mining/venv/bin/python -u $H/fam2.py $H/../../data fams $sel 2>&1 | grep -v "^rays" >> $OUT
  echo "### batch $a rc=${PIPESTATUS[0]}" >> $OUT
done
