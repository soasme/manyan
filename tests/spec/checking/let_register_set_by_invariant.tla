---- MODULE let_register_set_by_invariant ----
\* #1697: the invariant sets a register between two successors of a state,
\* each of which reads it again through a LET's name in the action.
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 0)
Next == LET n == TLCGet(1) IN
        \E i \in 1..3 : x = 0 /\ PrintT(<<i, n>>) /\ x' = i
Inv == TLCSet(1, x)
====
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
