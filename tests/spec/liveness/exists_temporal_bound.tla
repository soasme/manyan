---- MODULE exists_temporal_bound ----
\* (apalache-temporal-003) A quantifier whose bound variable occurs under a
\* temporal operator: the first holds, as x = 0 initially; the second is
\* violated by the behavior that reaches 2.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == (x < 2 /\ x' = x + 1) \/ UNCHANGED x
Spec == Init /\ [][Next]_x
Holds == (\E q \in 0..1 : <>(x = q)) /\ (\A r \in 0..1 : [](x >= r - 1))
Violated == \E q \in 1..2 : [](x # q)
====
SPECIFICATION Spec
PROPERTY Holds Violated
