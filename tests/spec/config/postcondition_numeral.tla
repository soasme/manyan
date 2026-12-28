---- MODULE postcondition_numeral ----
\* A POSTCONDITION that is a numeral is not a constant to TLC: it is not a boolean.
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == x < 2
Post == 3
====
INIT Init
NEXT Next
POSTCONDITION Post
