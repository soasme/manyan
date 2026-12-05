---- MODULE trace_spec_continue ----
\* With -continue TLC writes a trace spec only with -generateSpecTE, of
\* every behavior it prints in turn, as one: its last state the error's.
\* options: -continue -generateSpecTE
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == x # 1 /\ x # 2
====
INIT Init
NEXT Next
INVARIANT Inv
