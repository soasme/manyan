---- MODULE coverage_split_let ----
\* A LET around an action keeps its definitions' counts under each reference,
\* and an operator passed in counts its arguments as a named one does (#1579).
\* options: -coverage 1
EXTENDS Naturals
VARIABLES f
S == 1..3
C(P(_)) == \A i \in S : P(i)
Init == f = [s \in S |-> s = 3]
Next == LET r == C(LAMBDA z : z > 0)
        IN f' = f /\ r
====
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
