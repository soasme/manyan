---- MODULE coverage_applied_substitute ----
\* An operator applied as an INSTANCE's substitute is counted once a state in an
\* invariant, however often it is read, as TLC counts it (#1579).
\* options: -coverage 1
EXTENDS Naturals
VARIABLES x
f(v) == v % 2
I == INSTANCE L WITH lock <- f(x)
B == I!Both
Init == x = 0
Next == x < 3 /\ x' = x + 1
====
INIT Init
NEXT Next
INVARIANT B
CHECK_DEADLOCK FALSE
