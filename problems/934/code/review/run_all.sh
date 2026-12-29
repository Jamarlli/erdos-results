#!/usr/bin/env bash
# Reviewer run: compile and run rv_check on the two claimed certificates (t=5 and t=4 control)
# and rebuild both Cayley graphs.
set -u
P=$(cd "$(dirname "$0")/../.." && pwd)
PY=${PY:-python3}
B=${TMPDIR:-/tmp}/rv_check_934
gcc -O2 -o $B $P/code/review/rv_check.c || exit 2
for spec in "h5_d6_2160.txt 6" "h5_d7_4389.txt 7"; do
  set -- $spec
  echo "== $1 t=5"; $B $P/data/$1 $2 5; echo "exit $?"
  echo "== $1 t=4 (control)"; $B $P/data/$1 $2 4 | tail -2; echo "exit $?"
done
$PY -I $P/code/review/rv_rebuild.py $P/data/h5_d6_2160.txt 90 8 17 19,6 89,2 14,0 76,0 25,3 25,5
$PY -I $P/code/review/rv_rebuild.py $P/data/h5_d7_4389.txt 209 6 12 176,3 177,1 142,5 143,5 165,1 59,4 73,2
