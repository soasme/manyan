#!/bin/bash
# plants.sh stock|slean DIR OUTDIR : each bad2/*.lean appended to DIR's Ref/Audit.lean and built (plant.sh); OUTDIR/<toolchain>-NAME.{log,rc}
B=$(dirname "$0")
mkdir -p "$3"
for f in $B/[A-Z]*.lean; do n=$(basename $f .lean)
  env -u GH_TOKEN -u GITHUB_TOKEN bash $B/../plant.sh $1 "$2" $f "$3/$1-$n"
done
