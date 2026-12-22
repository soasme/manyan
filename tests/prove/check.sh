#!/bin/sh
# Each module here: `manyan-sem prove` writes its .lean as committed, the
# file builds, the steps it leaves open (a `sorry`) are those its
# `\* open:` line names, and each theorem of the specification
# (`<Thm>_spec`) rests on Lean's three axioms alone just when none is.
# Usage, from the repository root: tests/prove/check.sh SEM
SEM=$1; fail=0
for t in tests/prove/*.tla; do
  m=$(basename "$t" .tla); l=tests/prove/$m.lean
  [ -f "$l" ] || continue
  "$SEM" prove "$t" | diff -u "$l" - || fail=1
  out=$({ cat "$l"; grep -o '^theorem [A-Za-z0-9_]*_spec' "$l" | sed "s/^theorem /#print axioms $m./"; } |
    lake env lean --stdin 2>&1)
  echo "$out" | grep -q 'error' && { echo "$m: $out" | grep -A5 error; fail=1; }
  open=$(echo "$out" | sed -n 's/^<stdin>:\([0-9]*\):.*declaration uses .sorry.*/\1/p' |
    while read -r n; do sed -n "${n}p" "$l" | awk '{print $2}'; done | tr '\n' ' ' | sed 's/ $//')
  # each theorem read (a claim of its own or of its steps) is assembled: of its steps, and as written
  for b in $(sed -n 's/^def claim_\([A-Za-z0-9]*\).*/\1/p' "$l" | sort -u); do
    grep -q "^theorem ${b}_steps " "$l" && grep -q "^theorem ${b}_holds " "$l" ||
      { echo "$m: $b has no ${b}_steps or ${b}_holds"; fail=1; }
  done
  want=$(sed -n 's/^\\\* open: *//p' "$t")
  [ "$open" = "$want" ] || { echo "$m: open '$open', expected '$want'"; fail=1; }
  closed=$(echo "$out" | grep -c "_spec' depends on axioms: \[propext, Classical.choice, Quot.sound\]")
  specs=$(grep -c '^theorem [A-Za-z0-9_]*_spec' "$l")
  if [ -z "$want" ]; then [ "$closed" = "$specs" ]; else [ "$closed" = 0 ]; fi ||
    { echo "$m: $closed of $specs theorems proved, open: '$want'"; fail=1; }
done
exit $fail
