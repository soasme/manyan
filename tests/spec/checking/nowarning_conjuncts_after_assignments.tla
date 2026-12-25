\* The same of a formula that follows the last of two assignments, an IF, a
\* \A and an implication among them.
---- MODULE nowarning_conjuncts_after_assignments ----
\* options: -nowarning
EXTENDS Naturals
VARIABLES x, y
Begin == x = 0 /\ y = 0
Move == /\ x' = (x + 1) % 3
        /\ y' \in {0, 1}
        /\ IF x = 0 THEN y = 0 \/ x = 0 ELSE TRUE
        /\ \A i \in {1, 2} : i > 0 \/ i < 3
        /\ x = 0 \/ y = 0 \/ x < 3
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
