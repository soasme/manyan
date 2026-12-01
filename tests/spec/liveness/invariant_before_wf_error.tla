---- MODULE invariant_before_wf_error ----
\* When an invariant is violated at depth >= 3, WF_(Head(<<>>))(FALSE) and
\* folded box predicates must not raise a spurious property error (manyan-016).
\* options: -deadlock
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == x < 10 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_(Head(<<>>))(FALSE)
Inv == x < 2
P1 == WF_(Head(<<>>))(FALSE)
P2 == <>(FALSE /\ [](Head(<<>>) = x))
P3 == <>(FALSE => <>[]<>(Head(<<>>) = x))
====
SPECIFICATION Spec
INVARIANT Inv
PROPERTY P1
PROPERTY P2
PROPERTY P3
