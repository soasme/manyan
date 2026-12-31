---- MODULE jit_incinv_error ----
\* An invariant that fails to evaluate where only its own variable
\* changed is reported, as the first one that is not true, though an
\* invariant before it reads another variable, which is skipped.
\* lowered: none given up
EXTENDS Naturals
VARIABLES a, c
Init == a = 0 /\ c = 0
Next == \/ a < 3 /\ a' = a + 1 /\ UNCHANGED c
        \/ c < 3 /\ c' = c + 1 /\ UNCHANGED a
InvA == a # 3
TypeOK == a \in 0 .. 3 /\ c \in 0 .. 3
InvDiv == c # 2 \/ 1 \div (c - 2) # 99
====

INIT Init
NEXT Next
INVARIANT InvA InvDiv TypeOK
CHECK_DEADLOCK FALSE
