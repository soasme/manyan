---- MODULE exists_range_emptied ----
\* (apalache-bmc-023) \E c \in a..b and x' \in a..b over a range a state
\* empties: that state disables the action, not the behaviors through it.
\* The violation is reached only through x = 2, where 1..(2 - x) is empty.
\* Apalache 0.63 misses it, so it is no symbolic test; -symbolic finds it.
EXTENDS Integers
VARIABLES x, pc
Init == x = 0 /\ pc = "a"
Write == x = 0 /\ \/ \E c \in 1..(2 - x) : x' = c
                  \/ x' \in 1..(2 - x)
         /\ UNCHANGED pc
Start == pc = "a" /\ pc' = (IF x >= 1 THEN "b" ELSE "c") /\ UNCHANGED x
Next == Write \/ Start
Inv == ~(x = 2 /\ pc = "b")
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
