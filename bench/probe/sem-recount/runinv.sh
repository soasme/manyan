#!/bin/bash
# usage: runinv.sh exprs-file : each line of the file becomes the invariant I of a one-invariant module
# over VARIABLE n (1..3); prints the model verdict and the proof verdict.
S=/home/user/manyan/.lake/build/bin/manyan-sem
N=$(grep -c . "$1")
d=$(mktemp -d /tmp/ri.XXXXXX)
for i in $(seq 1 $N); do
  l=$(sed -n ${i}p "$1")
  printf -- '---- MODULE P ----\nEXTENDS Integers, Sequences, FiniteSets\nVARIABLE n\nInit == n = 1\nNext == n < 3 /\\ n'"'"' = n + 1\nI == %s\n====\n' "$l" > $d/P.tla
  printf 'INIT Init\nNEXT Next\nINVARIANT I\nCHECK_DEADLOCK FALSE\n' > $d/P.cfg
  m=$($S model $d/P.tla $d/P.cfg 2>&1 | grep -v "^states\|^init\|^depth" | head -1 | cut -c1-80)
  p=$($S proof $d/P.tla $d/P.cfg 2>&1 | grep -v "^$" | head -1 | cut -c1-110)
  echo "$i | $l | model: ${m:-holds} | $p"
done
rm -rf $d
