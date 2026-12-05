---- MODULE coverage ----
\* options: -simulate num=4 -depth 3 -seed 2 -coverage 1 -fp 0
\* Simulating, an action's counts are of the states it generated; the
\* variables' are not counted.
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
