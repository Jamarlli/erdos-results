#!/usr/bin/env bash
# Runs the propagation for the input eras, both construction sets, without and with the Dukes-Ling
# triple product (suffix T). Run from problemas/724.
set -e
for era in 2007 2019 2024 pub; do
  for mode in 0 1; do
    code/propagate data/inputs_$era.txt 10000 $mode 0 > data/prop_${era}_mode$mode.txt
    code/propagate data/inputs_$era.txt 10000 $mode 1 > data/prop_${era}_mode${mode}T.txt
    echo "$era mode$mode: $(wc -l < data/prop_${era}_mode$mode.txt) improvements; with T: $(wc -l < data/prop_${era}_mode${mode}T.txt)"
  done
done
