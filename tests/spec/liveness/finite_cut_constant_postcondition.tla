---- MODULE finite_cut_constant_postcondition ----
\* options: -continue
\* After a finite counterexample TLC ends without a word on a constant
\* POSTCONDITION, which it cannot resolve: exit 12, not 255 (#1073).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Prop == [](~<>(x = 0))
Post == FALSE
====
SPECIFICATION Spec
PROPERTY Prop
POSTCONDITION Post
