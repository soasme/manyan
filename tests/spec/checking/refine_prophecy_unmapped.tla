---- MODULE refine_prophecy_unmapped ----
\* The high spec chooses before it shows; the low spec only when it shows, so
\* what out will be is not yet known, and a guess of 1 fails.
EXTENDS Naturals, Sequences
VARIABLES out
vars == <<out>>
Init == out = 0
Next == out = 0 /\ out' \in {1, 2}
Spec == Init /\ [][Next]_vars
High == INSTANCE PickFirst WITH chosen <- IF out = 0 THEN 1 ELSE out
Refines == High!Spec
====
SPECIFICATION Spec
PROPERTY Refines
CHECK_DEADLOCK FALSE
