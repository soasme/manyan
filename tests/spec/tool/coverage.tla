---- MODULE coverage ----
\* options: -tool -coverage 1 -fp 0
\* With -tool each line of the coverage statistics is a message of its own.
EXTENDS Naturals
VARIABLES x, y
Init == x \in 0..2 /\ y = 0
Inc == x < 3 /\ x' = x + 1 /\ UNCHANGED y
Flip == LET d == 1 IN y' = d - y /\ x' = x
Next == Inc \/ Flip
Inv == x <= 3
====
INIT Init
NEXT Next
INVARIANT Inv
