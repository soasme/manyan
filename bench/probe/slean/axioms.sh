#!/bin/sh
# axioms.sh stock|slean DIR : `#print axioms` of each name Audit.lean asserts, with that toolchain
. "$(dirname "$0")/env.sh" "$1"; cd "$2"
{ echo 'import Manyanlib.Ref.Audit'; echo 'open Manyanlib.Ref'
  grep '^#assert_axioms' lean/Manyanlib/Ref/Audit.lean | sed 's/^#assert_axioms //' | tr ' ' '\n' | grep . | sed 's/^/#print axioms /'; } > /tmp/ax_$1.lean
lake env lean /tmp/ax_$1.lean
