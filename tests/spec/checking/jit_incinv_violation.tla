---- MODULE jit_incinv_violation ----
\* -jit checks an invariant of a successor only where a variable it reads
\* changed (specs/jit-incinv): the first false one is the same, on the same
\* state, as when every one is checked. Each invariant reads one variable;
\* each step changes one.
\* lowered: none given up
EXTENDS Naturals
VARIABLES a, b
Init == a = 0 /\ b = 0
Next == \/ a < 2 /\ a' = a + 1 /\ UNCHANGED b
        \/ b < 2 /\ b' = b + 1 /\ UNCHANGED a
InvA == a < 2
InvB == b < 2
TypeOK == a \in 0 .. 2 /\ b \in 0 .. 2
====

INIT Init
NEXT Next
INVARIANT InvB InvA TypeOK
CHECK_DEADLOCK FALSE
