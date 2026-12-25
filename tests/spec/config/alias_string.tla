---- MODULE alias_string ----
\* An ALIAS that is a string is not a constant to TLC: the states print as they are.
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == x < 2
Show == "a"
====
INIT Init
NEXT Next
INVARIANT Inv
ALIAS Show
