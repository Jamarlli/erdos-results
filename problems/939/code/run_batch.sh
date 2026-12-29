#!/bin/bash
# Sequential batch (one process at a time, each run nice -n 19 with a timeout <= 900 s).
# 1) exact minors elimination, small shapes;  2) numerical searches, degree 7/8.
cd "$(dirname "$0")"
PY=${PY:-python3}
D=../data
for job in "55 7 9" "235 5 13" "333 5 5" "2222 6 3" "333 6 3" "235 6 21"; do
  set -- $job
  out=$D/exact_$1_d$2.txt
  echo "== exact $1 d=$2 ($3 shapes) $(date)" > $out
  for ((i = 0; i < $3; i++)); do
    nice -n 19 timeout 300 $PY exact_minors.py $1 $2 $i >> $out 2>&1 || echo "TIMEOUT/FAIL $1 $2 $i" >> $out
  done
done
for job in "333 7 17" "235 7 33" "2222 8 5"; do
  set -- $job
  out=$D/orbi_$1_d$2_dim2.txt
  : > $out
  for ((lo = 0; lo < $3; lo += 6)); do
    nice -n 19 timeout 900 $PY orbi_search.py $1 $2 30 $lo $lo:$((lo + 6)) --dimmin=-2 >> $out 2>&1 \
      || echo "TIMEOUT/FAIL chunk $lo" >> $out
  done
done
echo "BATCH DONE $(date)" >> $D/orbi_2222_d8_dim2.txt
