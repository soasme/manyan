---- MODULE unchanged_after_primed_equality ----
\* A variable set to itself and then UNCHANGED, in one action.
EXTENDS Naturals
VARIABLES lid, count
Init == lid = "shut" /\ count = 0
Next == count < 3 /\ lid' = lid /\ count' = count + 1 /\ UNCHANGED <<lid>>
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
