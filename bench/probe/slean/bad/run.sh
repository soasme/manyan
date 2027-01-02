#!/bin/sh
# run.sh stock|slean OUTDIR : each bad/*.lean with that toolchain's `lean -o`; OUTDIR/NAME.{log,rc,olean}
. "$(dirname "$0")/../env.sh" "$1"; mkdir -p "$2"; cd "$(dirname "$0")"
for f in *.lean; do n=${f%.lean}
  lean -o "$2/$n.olean" "$f" > "$2/$n.log" 2>&1; echo $? > "$2/$n.rc"
done
