---- MODULE postcondition_after_error_and_cut ----
\* An invariant that fails to evaluate, then a finite counterexample of a
\* property: TLC goes on to check the POSTCONDITION (#1057).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Prop == [](~<>(x = 0))
Inv == IF x = 1 THEN <<1>>[2] = 1 ELSE TRUE
====
SPECIFICATION Spec
INVARIANT Inv
PROPERTY Prop
POSTCONDITION Prop
