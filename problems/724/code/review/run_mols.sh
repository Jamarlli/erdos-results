#!/bin/bash
D=${1:-$HOME/datos-descargables/math-mining/problemas/724/rosin_mols}
H=$(dirname "$0")
for f in "$D"/mols_*.txt.gz; do echo -n "$(basename $f): "; zcat "$f" | "$H/mols_check"; done
