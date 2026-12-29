#!/usr/bin/env bash
# Compile linediam.c and run it on every certificate, plus negative controls at t-1.
# Usage (from problemas/934): bash code/run_linediam.sh
set -u
B=$(mktemp -d)
gcc -O2 -o "$B/linediam" code/linediam.c || exit 2
run() { echo "== $1 d=$2 t=$3"; "$B/linediam" "$1" "$2" "$3"; echo "exit $?"; }
run data/h5_d5_945.txt 5 5
run data/h5_d6_2160.txt 6 5
run data/h5_d7_4389.txt 7 5
run data/h5_d7_4095.txt 7 5
run data/h4_d7_1274.txt 7 4
run data/h3_d16_3885.txt 16 3
echo "--- negative controls (must FAIL) ---"
run data/h5_d5_945.txt 5 4
run data/h5_d6_2160.txt 6 4
run data/h5_d7_4389.txt 7 4
run data/h4_d7_1274.txt 7 3
run data/h3_d16_3885.txt 16 2
run data/h5_d5_945.txt 4 5
run data/h3_d16_3885.txt 15 3
rm -r "$B"
