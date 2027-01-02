#!/bin/sh
# warm.sh stock|slean DIR comment|decl FILE : append to lean/Manyanlib/Ref/Spec/FILE.lean, rebuild on a full .lake, undo the edit
. "$(dirname "$0")/env.sh" "$1"; cd "$2"
F=lean/Manyanlib/Ref/Spec/$4.lean; cp $F /tmp/orig.$1
case $3 in
  comment) echo "-- probe" >> $F ;;
  decl) echo "theorem probe_warm : True := trivial" >> $F ;;
esac
python3 "$(dirname "$0")/measure.py" "$1 warm-$3-$4" lake build Manyanlib.Ref.Audit Manyanlib manyan-sem > /tmp/warm.$1.$3.$4.log 2>&1
tail -1 /tmp/warm.$1.$3.$4.log
echo "  jobs built: $(grep -ac '^✔.*Built' /tmp/warm.$1.$3.$4.log) of $(grep -ac '^✔' /tmp/warm.$1.$3.$4.log)"
cp /tmp/orig.$1 $F
