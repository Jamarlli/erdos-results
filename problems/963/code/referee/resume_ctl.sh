#!/bin/bash
# resume_ctl.sh N K MODE STOP -- chunked (STOPNODES=STOP per chunk) vs unchunked leaf lists of rsearch
H=$(cd "$(dirname "$0")" && pwd)
T=$(mktemp -d)
QUIET=1 "$H/rsearch" "$1" "$2" "$3" | grep LEAF | sort > "$T/full"
s=""; i=0
while :; do
  i=$((i+1))
  out=$(QUIET=1 STOPNODES=$4 RESUME="$s" "$H/rsearch" "$1" "$2" "$3" 2>/dev/null)
  echo "$out" | grep LEAF >> "$T/ch"
  if echo "$out" | grep -q '^RESUME'; then s=$(echo "$out" | grep '^RESUME' | awk '{print $2}'); else break; fi
  [ $i -gt 5000 ] && { echo "no progress"; break; }
done
touch "$T/ch"; sort "$T/ch" > "$T/ch2"
if cmp -s "$T/full" "$T/ch2"; then echo "$1 $2 $3 STOP=$4: chunks=$i, chunked == unchunked ($(wc -l < "$T/full") leaves)"; else echo "$1 $2 $3 STOP=$4: MISMATCH"; fi
rm -r "$T"
