#!/bin/bash
# Reviewer batch: everything in one calc.sh slot.
set -e
cd "$(dirname "$0")"
# Usage: [PY=python3] code/review/run_review.sh [DIR with the ten Rosin mols_*.txt.gz]
PY=${PY:-<data>/venv/bin/python}
D=../../data/review
gcc -O2 -o mols_check mols_check.c
echo "== MOLS check"; bash ./run_mols.sh "${1:-}"
echo "== review_check"; $PY -I review_check.py > $D/review_check.tsv; tail -n +2 $D/review_check.tsv | awk -F'\t' '$8!=""' | head -20
echo "== tables"; $PY -I make_tables.py
gcc -O2 -o closure closure.c
for e in 2007 2019 2024 2026; do ./closure $D/in_$e.txt > $D/closure_$e.txt; done
echo "== compare"; $PY -I compare.py > $D/compare.txt; grep -v "^[0-9]* [0-9]* [0-9]* | [0-9]* [0-9]* [0-9]* *$" $D/compare.txt | head -60
echo "== V(m,t)"; $PY -I vmt_threats.py
