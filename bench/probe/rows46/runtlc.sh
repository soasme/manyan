#!/bin/bash
# usage: runtlc.sh MANYAN OUTFILE : each probe of probes.txt as invariant (over n in 1..3) and as ASSUME through `manyan -backend tlc`.
M=$(readlink -f "$1"); O=$2; D=$(cd "$(dirname "$0")" && pwd); : > $O
w=$(mktemp -d /tmp/rt.XXXXXX); cd $w
N=$(grep -c . $D/probes.txt)
for i in $(seq 1 $N); do
  l=$(sed -n ${i}p $D/probes.txt)
  printf -- '---- MODULE P ----\nEXTENDS Integers, Sequences, FiniteSets\nVARIABLE n\nInit == n = 1\nNext == n < 3 /\\ n'"'"' = n + 1\nI == %s\n====\n' "$l" > P.tla
  printf 'INIT Init\nNEXT Next\nINVARIANT I\nCHECK_DEADLOCK FALSE\n' > P.cfg
  r=$(timeout 120 $M -backend tlc -config P.cfg P.tla 2>&1 | grep -E "^Error|Invariant .* is violated|No error|Model checking completed|Cannot|Attempted|unbounded|enumerat|not defined|Unknown" | head -2 | tr '\n' ' ' | cut -c1-200)
  echo "$i | INV | $l | tlc: ${r:-(no recognised line)}" >> $O
  if ! echo "$l" | grep -qE '(^|[^A-Za-z_])n([^A-Za-z_]|$)'; then
    printf -- '---- MODULE R ----\nEXTENDS Naturals, Integers, Sequences, FiniteSets\nVARIABLE n\nInit == n = 1\nNext == n < 3 /\\ n'"'"' = n + 1\nASSUME %s\n====\n' "$l" > R.tla
    printf 'INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n' > R.cfg
    r=$(timeout 120 $M -backend tlc -config R.cfg R.tla 2>&1 | grep -E "^Error|Assumption|No error|Model checking completed|Cannot|Attempted|unbounded|enumerat|not defined|Unknown" | head -2 | tr '\n' ' ' | cut -c1-200)
    echo "$i | ASSUME | $l | tlc: ${r:-(no recognised line)}" >> $O
  fi
done
