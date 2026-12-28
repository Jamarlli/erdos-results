#!/bin/bash
# Full pipeline for one k:  run_k.sh k xmax [chunks]
# j-side (solve.py) + its independent checker (check.py) + sieve over x in [1,xmax] + independent sieve.
set -e
k=$1; xmax=$2; ch=${3:-1}
cd "$(dirname "$0")"; D=../data
PY=${PY:-python3}
$PY solve.py $k $xmax 2>&1 | grep -v Warn | tee $D/k${k}_solve.log
$PY check.py $k | tee $D/k${k}_check.log
: > $D/k${k}_sieve.log; : > $D/k${k}_checksieve.log
step=$(( (xmax + ch - 1) / ch )); lo=1
while [ $lo -le $xmax ]; do hi=$(( lo + step - 1 )); [ $hi -gt $xmax ] && hi=$xmax
  ./sieve $k $lo $hi >> $D/k${k}_sieve.log
  ./check_sieve $k $lo $hi >> $D/k${k}_checksieve.log
  lo=$(( hi + 1 )); done
grep -h DONE $D/k${k}_sieve.log $D/k${k}_checksieve.log
$PY verify_surv.py $k $D/k${k}_sieve.log $D/k${k}_checksieve.log | tee $D/k${k}_surv.log
