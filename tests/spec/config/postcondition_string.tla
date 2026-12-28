---- MODULE postcondition_string ----
\* A POSTCONDITION that is a string is not a constant to TLC: it is not a boolean.
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == x < 2
Post == "a"
====
INIT Init
NEXT Next
POSTCONDITION Post
