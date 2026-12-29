#!/bin/bash
# run_leaves_parts.sh LEAVES OUT PARTS -- m5_leaves_any.py on PARTS slices of the LEAF lines of
# LEAVES, one process at a time, each under nice -n 19 timeout 900; output concatenated in OUT.
set -u
LEAVES=$1; OUT=$2; PARTS=${3:-4}
DIR=$(cd "$(dirname "$0")" && pwd)
PY=$HOME/datos-descargables/math-mining/venv/bin/python
TMP=$(mktemp -d)
grep '^LEAF' "$LEAVES" > "$TMP/all"
total=$(wc -l < "$TMP/all")
per=$(( (total + PARTS - 1) / PARTS ))
split -l "$per" -d "$TMP/all" "$TMP/part"
: > "$OUT"
for f in "$TMP"/part*; do
  nice -n 19 timeout 900 "$PY" "$DIR/m5_leaves_any.py" "$f" >> "$OUT"
  echo "### $(basename "$f") rc=$?" >> "$OUT"
done
rm -r "$TMP"
