#!/bin/sh
# plant.sh stock|slean DIR sorry|decide|axiom|FILE OUT : append a wrong proof (or the text of FILE) to Ref/Audit.lean, build it, undo; OUT.log, OUT.rc
. "$(dirname "$0")/env.sh" "$1"; cd "$2"; F=lean/Manyanlib/Ref/Audit.lean; cp $F /tmp/audit.$1
case $3 in
  sorry) printf 'theorem plant : 1 = 2 := sorry\n#assert_axioms plant\n' >> $F ;;
  decide) printf 'theorem plant : (2 : Nat) ^ 10 = 1000 := by decide\n#assert_axioms plant\n' >> $F ;;
  axiom) printf 'axiom plantAx : False\ntheorem plant : 1 = 2 := plantAx.elim\n#assert_axioms plant\n' >> $F ;;
  *) cat "$3" >> $F ;;
esac
lake build Manyanlib.Ref.Audit Manyanlib > "$4.log" 2>&1; echo $? > "$4.rc"
cp /tmp/audit.$1 $F
