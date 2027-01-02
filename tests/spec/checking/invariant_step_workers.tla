---- MODULE invariant_step_workers ----
\* An invariant's conjunct that reads only variables a step leaves as they were
\* is not checked again: levels of many states, which the workers expand, have
\* the steps of c to f, which leave a + b, and of a and b, which reach a + b = 8.
EXTENDS Naturals
VARIABLES a, b, c, d, e, f
Init == a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ e = 0 /\ f = 0
Next == \/ a < 4 /\ a' = a + 1 /\ UNCHANGED <<b, c, d, e, f>>
        \/ b < 4 /\ b' = b + 1 /\ UNCHANGED <<a, c, d, e, f>>
        \/ c < 4 /\ c' = c + 1 /\ UNCHANGED <<a, b, d, e, f>>
        \/ d < 4 /\ d' = d + 1 /\ UNCHANGED <<a, b, c, e, f>>
        \/ e < 4 /\ e' = e + 1 /\ UNCHANGED <<a, b, c, d, f>>
        \/ f < 4 /\ f' = f + 1 /\ UNCHANGED <<a, b, c, d, e>>
Inv == /\ a + b # 8
       /\ c <= 4
       /\ d <= 4
       /\ e <= 4
       /\ f <= 4
====
INIT Init
NEXT Next
INVARIANT Inv
