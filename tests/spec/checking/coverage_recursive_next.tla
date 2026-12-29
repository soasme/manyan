---- MODULE coverage_recursive_next ----
\* options: -coverage 1
\* TLC marks nothing primed inside a recursive operator, so prints no zero
\* count there but of what is elsewhere too, and counts each recursive call
EXTENDS Naturals
VARIABLES x, y
RECURSIVE Down(_), A(_), B(_)
Set == y' = y
Down(n) == IF n = 0 THEN /\ x < 3
                         /\ x' = x + 1
                         /\ y' = y
           ELSE Down(n - 1)
A(n) == IF n = 0 THEN x' = x ELSE B(n - 1)
B(n) == IF n = 9 THEN UNCHANGED x ELSE A(n)
Init == x = 0 /\ y = 0
Next == \/ \E i \in {3} : Down(i)
        \/ A(2) /\ Set
        \/ x = 7 /\ x' = 0 /\ Set
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
