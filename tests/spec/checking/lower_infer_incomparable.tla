---- MODULE lower_infer_incomparable ----
\* x holds integers and strings, which TLC does not compare, in 2000 initial states: the
\* layouts inferred from them do not sort the values they see, and x has none.
EXTENDS Naturals
VARIABLES x, n
Init == /\ n \in 0 .. 1999
        /\ x = IF n % 2 = 0 THEN n ELSE "s"
Next == UNCHANGED <<x, n>>
====

INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
