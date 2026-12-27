---- MODULE violation_before_invariant ----
\* A liveness property and an invariant are both violated: the behaviour
\* that breaks the property is among the first 1024 states, the invariant's
\* state is 3000 steps on. Manyan checks the property during the search and
\* reports it, as TLC does where a progress report comes first. (#1307)
\* semantics: TLC checks liveness by the clock, and ends this small search before its first check: it reports the invariant
EXTENDS Naturals
VARIABLE x, y, z
Init == x = 0 /\ y = 0 /\ z = 0
Up == x < 3000 /\ x' = x + 1 /\ UNCHANGED <<y, z>>
Stay == y < 2 /\ y' = y + 1 /\ UNCHANGED <<x, z>>
\* a fair cycle in the first states
Spin == x = 0 /\ z' = 1 - z /\ UNCHANGED <<x, y>>
Spec == Init /\ [][Up \/ Stay \/ Spin]_<<x, y, z>> /\ WF_<<x, y, z>>(Up \/ Stay \/ Spin)
Never == <>(y = 3)
Small == x < 2999
====
SPECIFICATION Spec
INVARIANT Small
PROPERTY Never
CHECK_DEADLOCK FALSE
