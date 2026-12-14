---- MODULE forall_rebinds ----
\* A \A's later binding runs its body again, inside the \E of the first:
\* the first's q is still its own when its second disjunct is tried.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == /\ x < 2
        /\ \A v \in {1, 2} : \E q \in {1, 2, 3} : \/ q >= v
                                                   \/ q = 3
        /\ x' = x + 1
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
