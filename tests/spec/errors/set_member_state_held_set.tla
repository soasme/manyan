---- MODULE set_member_state_held_set ----
\* A state's value is sorted: a written set it holds is compared with (#1459).
VARIABLE x
Init == x = {}
Next == x' = [bag : {{}}]
Typed == x = {} \/ [bag |-> 7] \in x
====
INIT Init
NEXT Next
INVARIANT Typed
CHECK_DEADLOCK FALSE
