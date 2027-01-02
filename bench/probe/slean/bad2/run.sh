#!/bin/bash
# run.sh stock|slean OUTDIR : header.lean (import Lean and #assert_axioms, as Ref/Check has it) then each *.lean here, with that toolchain's `lean`; OUTDIR/NAME.{log,rc}
set -- "$1" "$2"; . "$(dirname "$0")/../env.sh"; mkdir -p "$2"; cd "$(dirname "$0")"
for f in [A-Z]*.lean; do n=${f%.lean}
  cat header.lean $f > "$2/$n.lean"
  env -u GH_TOKEN -u GITHUB_TOKEN lean "$2/$n.lean" > "$2/$n.log" 2>&1; echo $? > "$2/$n.rc"
done
