---- MODULE operator_argument_primed ----
\* An operator's argument with a prime is charged once however often the body
\* reads it, as TLC's LazyValue, and is evaluated anew for another successor.
\* (#1851)
\* options: -coverage 60
EXTENDS Integers, TLC
VARIABLES y, m
Max(a, b) == IF a > b THEN a ELSE b
Two(a) == a + a
Init == y = 0 /\ m = 0
Next == \/ /\ y < 3
           /\ y' = y + 1
           /\ m' = Max(m, y')
        \/ /\ y < 3
           /\ \E z \in {1, 2} : y' = y + z /\ m' = Two(y') /\ PrintT(<<y', m'>>)
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
