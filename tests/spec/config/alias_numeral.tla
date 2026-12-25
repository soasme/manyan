---- MODULE alias_numeral ----
\* An ALIAS that is a numeral is not a constant to TLC: the states print as they are.
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == x < 2
Show == 3
====
INIT Init
NEXT Next
INVARIANT Inv
ALIAS Show
