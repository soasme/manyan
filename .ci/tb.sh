#!/bin/sh
# Generate and build the lean file of each TLAPS-Bench module in .ci/modules.
# Usage: .ci/tb.sh TLAPS-Bench-source-dir tlapm-library-dir
SRC=$1; LIB=$2; SEM=.lake/build/bin/manyan-sem; OUT=${OUT:-/tmp/tbout}; mkdir -p $OUT
for m in $(cat .ci/modules); do
  n=$(basename $m); f=$SRC/$m.tla
  d=$(dirname $f)
  if timeout 1500 $SEM -DTLA-Library=$LIB:$d prove $f > $OUT/$n.lean 2> $OUT/$n.gen; then
    s=$(date +%s)
    timeout 3000 lake env lean $OUT/$n.lean > $OUT/$n.log 2>&1; rc=$?
    e=$(grep -c ': error' $OUT/$n.log); o=$(grep -c 'declaration uses .sorry.' $OUT/$n.log)
    echo "$n generated rc=$rc errors=$e sorries=$o secs=$(( $(date +%s) - s ))"
  else echo "$n NOT generated: $(head -c 200 $OUT/$n.gen)"; fi
done
