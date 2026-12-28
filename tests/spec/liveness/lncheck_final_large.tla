---- MODULE lncheck_final_large ----
\* options: -lncheck final
\* Past 2^20 states Manyan checks liveness during the search; with -lncheck
\* final, as TLC, only once it ends.
EXTENDS Naturals
VARIABLE x
Init == x \in 1..1048576
Next == x = 1 /\ x' = 0
Spec == Init /\ [][Next]_x
P == <>(x = 0)
====
SPECIFICATION Spec
PROPERTY P
CHECK_DEADLOCK FALSE
