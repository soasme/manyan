#!/bin/sh
# semout.sh DIR OUT : run DIR's manyan-sem on every line of tests/ref/models, as Makefile's sem-ref does
# (`proof` on lines with no universe, `model` on all); OUT.proofs.out and OUT.model.out
cd "$1/tests/ref" || exit 1
S=../../.lake/build/bin/manyan-sem
while read -r m u; do [ -z "$u" ] && { echo "$m"; $S proof $m.tla $m.cfg; }; done < models > "$2.proofs.out" 2>&1
while read -r m u; do echo "== $m $u"; $S model $m.tla $m.cfg $u; done < models > "$2.model.out" 2>&1
