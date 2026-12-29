#!/bin/bash
# Second sequential batch: wider numerical coverage, then exact runs that timed out at 300 s.
cd "$(dirname "$0")"
PY=${PY:-python3}
D=../data
for job in "235 6 21 -99" "55 8 25 -99" "333 7 39 -3" "2222 8 19 -3" "235 7 90 -3" "333 8 13 -2" "235 8 50 -2"; do
  set -- $job
  out=$D/orbi_$1_d$2_dim${4#-}.txt
  : > $out
  for ((lo = 0; lo < $3; lo += 6)); do
    nice -n 19 timeout 900 $PY orbi_search.py $1 $2 30 $((lo + 100)) $lo:$((lo + 6)) --dimmin=$4 >> $out 2>&1 \
      || echo "TIMEOUT/FAIL chunk $lo" >> $out
  done
done
out=$D/exact_55_d7_long.txt
: > $out
for i in 0 3 4 6; do
  nice -n 19 timeout 900 $PY exact_minors.py 55 7 $i >> $out 2>&1 || echo "TIMEOUT/FAIL 55 7 $i" >> $out
done
echo "BATCH2 DONE $(date)" >> $out
