#!/bin/bash
# usage: runall.sh TREE OUTDIR
# Each line of probes.txt E is run through manyan-sem model and manyan-sem proof as
#  (I) an invariant  I == E            (module over VARIABLE n, n in 1..3)
#  (A) an ASSUME E                      (only if E does not mention n)
#  (T) an action     Next == n < 3 /\ n' = n + 1 /\ (E), CHECK_DEADLOCK TRUE
# Output per line: "no | E | model: first line | proof: first line".
T=$(cd "$1" && pwd); O=$2; mkdir -p "$O"; D=$(cd "$(dirname "$0")" && pwd)
S=$T/.lake/build/bin/manyan-sem
cd "$T"
N=$(grep -c . $D/probes.txt)
w=$(mktemp -d /tmp/r46.XXXXXX)
: > $O/inv.out; : > $O/assume.out; : > $O/action.out
first(){ grep -v "^states\|^init\|^depth\|^$" | head -1 | cut -c1-140; }
for i in $(seq 1 $N); do
  l=$(sed -n ${i}p $D/probes.txt)
  # invariant
  printf -- '---- MODULE P ----\nEXTENDS Integers, Sequences, FiniteSets\nVARIABLE n\nInit == n = 1\nNext == n < 3 /\\ n'"'"' = n + 1\nI == %s\n====\n' "$l" > $w/P.tla
  printf 'INIT Init\nNEXT Next\nINVARIANT I\nCHECK_DEADLOCK FALSE\n' > $w/P.cfg
  m=$($S model $w/P.tla $w/P.cfg 2>&1 | first); p=$($S proof $w/P.tla $w/P.cfg 2>&1 | first)
  echo "$i | $l | model: ${m:-holds} | proof: $p" >> $O/inv.out
  # assume
  if ! echo "$l" | grep -qE '(^|[^A-Za-z_])n([^A-Za-z_]|$)'; then
    printf -- '---- MODULE R ----\nEXTENDS Naturals, Integers, Sequences, FiniteSets\nASSUME %s\n====\n' "$l" > $w/R.tla; : > $w/R.cfg
    m=$($S model $w/R.tla $w/R.cfg 2>&1 | first); p=$($S proof $w/R.tla $w/R.cfg 2>&1 | first)
    echo "$i | $l | model: $m | proof: $p" >> $O/assume.out
  fi
  # action
  printf -- '---- MODULE A ----\nEXTENDS Integers, Sequences, FiniteSets\nVARIABLE n\nInit == n = 1\nNext == n < 3 /\\ n'"'"' = n + 1 /\\ (%s)\n====\n' "$l" > $w/A.tla
  printf 'INIT Init\nNEXT Next\nCHECK_DEADLOCK TRUE\n' > $w/A.cfg
  m=$($S model $w/A.tla $w/A.cfg 2>&1 | first); p=$($S proof $w/A.tla $w/A.cfg 2>&1 | first)
  echo "$i | $l | model: ${m:-holds} | proof: $p" >> $O/action.out
done
# bare value mode (expression, no module) for lines without n
grep -vE '(^|[^A-Za-z_])n([^A-Za-z_]|$)' $D/probes.txt > $w/val.txt
$S < $w/val.txt > $O/value.out 2>&1
$S proof -values < $w/val.txt > $O/proofvalues.out 2>&1
cp $w/val.txt $O/value.in
$S --version > $O/version.txt 2>&1 || true
